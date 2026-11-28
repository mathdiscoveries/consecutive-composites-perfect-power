module

public import ConsecutiveComposites.Phase5SizeBoundCerts
public import ConsecutiveComposites.Phase5CubeGeomDischarge
public import ConsecutiveComposites.Phase5ExactCertB

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Phase-5 Pure-Kernel `exact.c` Discharge & Zero-Compute-Cert Headline Theorem
(`Phase5CubeExactAndZeroCert.lean`)

100% pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only):
1. Proves complete soundness of the zero-Mathlib witness verifiers `exactRefutVerify` (`(E1)+(E2)+(E3)`)
   and `exactGeomVerifyK` (`Phase5ExactCertA.lean`, `Phase5ExactCertB.lean`), discharging ALL
   cube rough-deleted power windows on `6 ≤ k ≤ 23` (`cube_impossible_6_to_23`).
2. Assembles **ZERO-COMPUTE-CERT** proofs of `(H2)`, `(H3)`, `(H4)`, `Phase45BaseHyp`, and the
   headline Theorem 1:
   `theorem1_unique_composite_power_from_literature (hLit : AtomicLiteratureHyp)`
   — eliminating ALL FIVE Phase-5 compute certificates (`exact.c`, `geom.c`, `count_bound.py`,
   `size_bound.py` `l = 4`, `size_bound.py` `q ≥ 5`) completely inside Lean 4's pure kernel!
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Arithmetic & Pattern-Generation Soundness for `Phase5ExactCertA` -/

private theorem nat_blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt]

private theorem nat_ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by
  simp

private theorem exactExpPowGeAux_spec (k p : ℕ) :
    ∀ (fuel T P : ℕ), 2 ≤ p → 1 ≤ T → P = p ^ T → k ≤ p ^ (T + fuel) →
      let res := exactExpPowGeAux k p fuel T P
      res.2 = p ^ res.1 ∧ k ≤ res.2 ∧ 1 ≤ res.1
  | 0, T, P, _, hT, hP, hk => by
    unfold exactExpPowGeAux; dsimp only; rw [hP]; exact ⟨rfl, by simpa using hk, hT⟩
  | fuel + 1, T, P, hp, hT, hP, hk => by
    unfold exactExpPowGeAux; dsimp only
    by_cases hle : k ≤ P
    · rw [ite_eq_left (nat_ble_iff.mpr hle)]; exact ⟨hP, hle, hT⟩
    · have hf : Nat.ble k P = false := by
        cases hb : Nat.ble k P
        · rfl
        · exact absurd (nat_ble_iff.mp hb) hle
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact exactExpPowGeAux_spec k p fuel (T + 1) (P * p) hp (by omega)
        (by rw [hP, pow_succ]) (by rwa [show T + 1 + fuel = T + (fuel + 1) by omega])

private theorem exactExpPowGe_spec {k p : ℕ} (hk : k ≤ 23) (hp : 2 ≤ p) :
    let res := exactExpPowGe k p
    res.2 = p ^ res.1 ∧ k ≤ res.2 ∧ 1 ≤ res.1 := by
  refine exactExpPowGeAux_spec k p 6 1 p hp le_rfl (by simp) ?_
  have h1 : 2 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp 7
  have h2 : 23 ≤ 2 ^ 7 := by decide
  have h3 : p ^ (1 + 6) = p ^ 7 := rfl
  omega

private theorem exactVpShallowAux_spec (p P ap i : ℕ) (hp : 2 ≤ p) :
    ∀ (rem t pt : ℕ), pt = p ^ t → p ^ t ∣ (i + P - ap) →
      let w := exactVpShallowAux p P ap i rem t pt
      t ≤ w ∧ w ≤ t + rem ∧ p ^ w ∣ (i + P - ap) ∧
      (w < t + rem → ¬ p ^ (w + 1) ∣ (i + P - ap))
  | 0, t, pt, _, hdvd => by
    unfold exactVpShallowAux; dsimp only; exact ⟨le_rfl, le_rfl, hdvd, fun h => by omega⟩
  | rem + 1, t, pt, hpt, hdvd => by
    unfold exactVpShallowAux; dsimp only
    by_cases hmod : (i + P - ap) % (pt * p) = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hmod)]
      have hdvd' : p ^ (t + 1) ∣ (i + P - ap) := by
        rw [pow_succ, ← hpt]; exact Nat.dvd_of_mod_eq_zero hmod
      have ih := exactVpShallowAux_spec p P ap i hp rem (t + 1) (pt * p) (by rw [hpt, pow_succ]) hdvd'
      dsimp only at ih
      exact ⟨by omega, by omega, ih.2.2.1, fun hlt => ih.2.2.2 (by omega)⟩
    · have hf : ((i + P - ap) % (pt * p) == 0) = false := beq_false_of_ne hmod
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨le_rfl, by omega, hdvd, fun _ hd => ?_⟩
      rw [pow_succ, ← hpt] at hd
      exact hmod (Nat.mod_eq_zero_of_dvd hd)

private theorem mem_exactDedupPats {x : List ℕ} : ∀ {xs : List (List ℕ)}, x ∈ xs → x ∈ exactDedupPats xs
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    unfold exactDedupPats; dsimp only
    rcases List.mem_cons.mp h with rfl | hm
    · by_cases hc : (exactDedupPats ys).contains x = true
      · rw [ite_eq_left hc]; exact List.contains_iff_mem.mp hc
      · rw [ite_eq_right hc]; exact List.mem_cons_self ..
    · have ih := mem_exactDedupPats hm
      split_ifs
      · exact ih
      · exact List.mem_cons_of_mem _ ih

private theorem exactCubesMod_mem {q : ℕ} (hq : q = 7 ∨ q = 13 ∨ q = 19 ∨ q = 31) (x : ℕ) :
    (x * x * x) % q ∈ exactCubesMod q := by
  rcases hq with rfl | rfl | rfl | rfl
  · have hmod : (x * x * x) % 7 = ((x % 7) * (x % 7) * (x % 7)) % 7 := by simp [Nat.mul_mod]
    have hlt : x % 7 < 7 := Nat.mod_lt x (by decide)
    rw [hmod]; generalize x % 7 = r at hlt ⊢; interval_cases r <;> decide
  · have hmod : (x * x * x) % 13 = ((x % 13) * (x % 13) * (x % 13)) % 13 := by simp [Nat.mul_mod]
    have hlt : x % 13 < 13 := Nat.mod_lt x (by decide)
    rw [hmod]; generalize x % 13 = r at hlt ⊢; interval_cases r <;> decide
  · have hmod : (x * x * x) % 19 = ((x % 19) * (x % 19) * (x % 19)) % 19 := by simp [Nat.mul_mod]
    have hlt : x % 19 < 19 := Nat.mod_lt x (by decide)
    rw [hmod]; generalize x % 19 = r at hlt ⊢; interval_cases r <;> decide
  · have hmod : (x * x * x) % 31 = ((x % 31) * (x % 31) * (x % 31)) % 31 := by simp [Nat.mul_mod]
    have hlt : x % 31 < 31 := Nat.mod_lt x (by decide)
    rw [hmod]; generalize x % 31 = r at hlt ⊢; interval_cases r <;> decide

private theorem exactProdModPats_eq (q i x : ℕ) :
    ∀ (pPats : List (ℕ × List ℕ)) (acc : ℕ),
      (∀ pp ∈ pPats, pp.2.getD i 0 = x.factorization pp.1 % 3) →
      exactProdModPats q i pPats (acc % q) =
        (acc * (pPats.map (fun pp => pp.1 ^ (x.factorization pp.1 % 3))).prod) % q
  | [], acc, _ => by simp [exactProdModPats]
  | (p, pat) :: rest, acc, hall => by
    unfold exactProdModPats; dsimp only
    have he : pat.getD i 0 = x.factorization p % 3 := hall (p, pat) (List.mem_cons_self ..)
    rw [he]
    have hlt3 : x.factorization p % 3 < 3 := Nat.mod_lt _ (by decide)
    have hpe : (if (x.factorization p % 3 == 0) = true then 1
        else if (x.factorization p % 3 == 1) = true then p % q else (p * p) % q) % q =
        (p ^ (x.factorization p % 3)) % q := by
      interval_cases (x.factorization p % 3)
      · simp
      · simp
      · simp [pow_two]
    have hstep : (acc % q * (if (x.factorization p % 3 == 0) = true then 1
        else if (x.factorization p % 3 == 1) = true then p % q else (p * p) % q)) % q =
        (acc * p ^ (x.factorization p % 3)) % q := by
      rw [Nat.mul_mod, Nat.mod_mod, hpe, ← Nat.mul_mod]
    rw [hstep, exactProdModPats_eq q i x rest (acc * p ^ (x.factorization p % 3))
      (fun pp hpp => hall pp (List.mem_cons_of_mem _ hpp))]
    simp [List.map_cons, List.prod_cons, mul_assoc]

private theorem exactCheckE3Aux_getElem (k q : ℕ) (posFlags : List Bool) (pPats : List (ℕ × List ℕ))
    (cubes : List ℕ) :
    ∀ (M0 : ℕ) (wits : List ℕ) (idx : ℕ) (hidx : idx < wits.length),
      exactCheckE3Aux k q posFlags pPats cubes M0 wits = true →
      let i := wits[idx]'hidx
      let mi := (M0 + idx + i) % q
      i < k ∧ posFlags.getD i false = true ∧ mi ≠ 0 ∧
      ∀ c ∈ cubes, (exactProdModPats q i pPats (1 % q) * c) % q ≠ mi
  | _, [], _, hidx, _ => absurd hidx (Nat.not_lt_zero _)
  | M0, i :: rest, 0, _, hchk => by
    unfold exactCheckE3Aux at hchk; dsimp only at hchk
    by_cases h1 : (Nat.blt i k && posFlags.getD i false && ((M0 + i) % q != 0)) = true
    · rw [ite_eq_left h1] at hchk
      by_cases h2 : cubes.all (fun c => (exactProdModPats q i pPats (1 % q) * c) % q != (M0 + i) % q) = true
      · simp only [Bool.and_eq_true, nat_blt_iff, bne_iff_ne, ne_eq] at h1
        simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h2
        simpa using ⟨h1.1.1, h1.1.2, h1.2, h2⟩
      · have hf : cubes.all (fun c => (exactProdModPats q i pPats (1 % q) * c) % q != (M0 + i) % q) = false :=
          Bool.eq_false_iff.mpr h2
        rw [hf] at hchk; simp at hchk
    · have hf : (Nat.blt i k && posFlags.getD i false && ((M0 + i) % q != 0)) = false :=
        Bool.eq_false_iff.mpr h1
      rw [hf] at hchk; simp at hchk
  | M0, i :: rest, idx + 1, hidx, hchk => by
    unfold exactCheckE3Aux at hchk; dsimp only at hchk
    by_cases h1 : (Nat.blt i k && posFlags.getD i false && ((M0 + i) % q != 0)) = true
    · rw [ite_eq_left h1] at hchk
      by_cases h2 : cubes.all (fun c => (exactProdModPats q i pPats (1 % q) * c) % q != (M0 + i) % q) = true
      · rw [ite_eq_left h2] at hchk
        have ih := exactCheckE3Aux_getElem k q posFlags pPats cubes (M0 + 1) rest idx (by simp at hidx; omega) hchk
        simpa [show M0 + 1 + idx = M0 + (idx + 1) by omega] using ih
      · have hf : cubes.all (fun c => (exactProdModPats q i pPats (1 % q) * c) % q != (M0 + i) % q) = false :=
          Bool.eq_false_iff.mpr h2
        rw [hf] at hchk; simp at hchk
    · have hf : (Nat.blt i k && posFlags.getD i false && ((M0 + i) % q != 0)) = false :=
        Bool.eq_false_iff.mpr h1
      rw [hf] at hchk; simp at hchk

private theorem exactCheckKids_mem (fn : List ℕ → ExactRefutCert → Bool) :
    ∀ (pats : List (List ℕ)) (kids : List ExactRefutCert) (pat : List ℕ),
      exactCheckKids fn pats kids = true → pat ∈ pats → ∃ c ∈ kids, fn pat c = true
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | _ :: _, [], _, hchk, _ => by simp [exactCheckKids] at hchk
  | p0 :: ps, c0 :: cs, pat, hchk, hm => by
    unfold exactCheckKids at hchk
    cases h0 : fn p0 c0 with
    | false => rw [h0] at hchk; simp at hchk
    | true =>
      rw [h0] at hchk; simp only [↓reduceIte] at hchk
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact ⟨c0, List.mem_cons_self .., h0⟩
      · rcases exactCheckKids_mem fn ps cs pat hchk hrest with ⟨c, hc, hok⟩
        exact ⟨c, List.mem_cons_of_mem _ hc, hok⟩

private theorem cube_part_decomp_asc {a k x : ℕ} {T : Finset ℕ}
    (hk : 2 ≤ k) (ha : k ^ 3 < a) (hw : IsRoughDeletedPowerWindow 3 a k T)
    (hxM : x ∈ Finset.Icc a (a + k - 1) \ T) :
    ∃ z : ℕ, x = (((List.range k).filter geomIsPrimeSmall).map (fun p => p ^ (x.factorization p % 3))).prod * z ^ 3 := by
  have hm1 : 1 ≤ a := by have := pow_pos (by omega : 0 < k) 3; omega
  have hx_pos : 0 < x := by have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxM).1).1; omega
  have hrough := roughDeleted_rough_dvd hm1 hw x hxM
  let z := ∏ p ∈ x.primeFactors, p ^ (x.factorization p / 3)
  refine ⟨z, ?_⟩
  have hfac : x.factorization.prod (· ^ ·) = x := Nat.prod_factorization_pow_eq_self hx_pos.ne'
  have hasc_nd : ((List.range k).filter geomIsPrimeSmall).Nodup := (List.nodup_range (n := k)).filter _
  have hasc_prod : (((List.range k).filter geomIsPrimeSmall).map (fun p => p ^ (x.factorization p % 3))).prod =
      ∏ p ∈ primesBelowFinset k, p ^ (x.factorization p % 3) := by
    rw [← List.prod_toFinset _ hasc_nd]
    congr 1; ext p
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, geomIsPrimeSmall_iff, mem_primesBelowFinset]
  rw [hasc_prod]
  have h1 : ∏ p ∈ primesBelowFinset k, p ^ (x.factorization p % 3) =
      ∏ p ∈ x.primeFactors, p ^ (x.factorization p % 3) := by
    have hsub1 : (primesBelowFinset k).filter (fun p => p ∣ x) ⊆ x.primeFactors := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpk, hpx⟩
      exact Nat.mem_primeFactors.mpr ⟨(mem_primesBelowFinset.mp hpk).2, hpx, hx_pos.ne'⟩
    have h1a : ∏ p ∈ primesBelowFinset k, p ^ (x.factorization p % 3) =
        ∏ p ∈ (primesBelowFinset k).filter (fun p => p ∣ x), p ^ (x.factorization p % 3) := by
      symm; refine Finset.prod_subset (Finset.filter_subset _ _) (fun p hp hnot => ?_)
      have hnd : ¬ p ∣ x := fun hd => hnot (Finset.mem_filter.mpr ⟨hp, hd⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]; simp
    have h1b : ∏ p ∈ x.primeFactors, p ^ (x.factorization p % 3) =
        ∏ p ∈ (primesBelowFinset k).filter (fun p => p ∣ x), p ^ (x.factorization p % 3) := by
      symm; refine Finset.prod_subset hsub1 (fun p hp hnot => ?_)
      have hpm := Nat.mem_primeFactors.mp hp
      have hge : k ≤ p := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨mem_primesBelowFinset.mpr ⟨by omega, hpm.1⟩, hpm.2.1⟩)
      have h3 : 3 ∣ x.factorization p := hrough p hpm.1 hge
      rw [Nat.mod_eq_zero_of_dvd h3]; simp
    rw [h1a, h1b]
  rw [h1]
  have hz3 : z ^ 3 = ∏ p ∈ x.primeFactors, p ^ (3 * (x.factorization p / 3)) := by
    dsimp only [z]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← pow_mul, mul_comm]
  rw [hz3, ← Finset.prod_mul_distrib]
  conv_lhs => rw [← hfac]
  rw [Finsupp.prod]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [← pow_add, show x.factorization p % 3 + 3 * (x.factorization p / 3) = x.factorization p by omega]

/-! ## 2. Soundness of `exactRefutVerify` (`(E1) + (E2) + (E3)`) -/

set_option maxHeartbeats 800000 in
/-- **Soundness of `exactRefutVerify` (`exactRefutVerify_sound`)**:
If `a` and `T` form a cube rough-deleted power window of span `k` (`6 ≤ k ≤ 23`, `a > k ^ 3`)
with residue vector `rs`, then NO `ExactRefutCert` can verify as `true`! -/
theorem exactRefutVerify_sound {a k : ℕ} {T : Finset ℕ}
    (hk6 : 6 ≤ k) (hk23 : k ≤ 23) (ha : k ^ 3 < a)
    (hw : IsRoughDeletedPowerWindow 3 a k T) {cert : ExactRefutCert} :
    let ascPs := (List.range k).filter geomIsPrimeSmall
    let rs := ascPs.map (fun p => (p - a % p) % p)
    exactRefutVerify k ascPs rs cert = true → False := by
  intro ascPs rs hchk
  let M := Finset.Icc a (a + k - 1) \ T
  have hm1 : 1 ≤ a := by have := pow_pos (by omega : 0 < k) 3; omega
  have hM_win : ∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1 := fun x hx => Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  have hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → 3 ∣ x.factorization p := roughDeleted_rough_dvd hm1 hw
  have hps_nd : ascPs.Nodup := (List.nodup_range (n := k)).filter _
  have hps_mem : ∀ p, p ∈ ascPs ↔ p ∈ primesBelowFinset k := fun p => by
    simp only [ascPs, List.mem_filter, List.mem_range, geomIsPrimeSmall_iff, mem_primesBelowFinset]
  have hps_len : rs.length = ascPs.length := List.length_map _
  have hzip_eq : ascPs.zip rs = ascPs.map (fun p => (p, (p - a % p) % p)) := by
    dsimp only [rs]; clear * -
    induction ascPs with
    | nil => rfl
    | cons p qs ih => simp [ih]
  have hdvd_iff : ∀ p ∈ ascPs, ∀ i : ℕ, p ∣ a + i ↔ i % p = (p - a % p) % p := by
    intro p hp i
    have hpr := (mem_primesBelowFinset.mp ((hps_mem p).mp hp)).2
    have hp_pos := hpr.pos
    rw [Nat.dvd_iff_mod_eq_zero]
    have ha_lt : a % p < p := Nat.mod_lt a hp_pos
    have hi_lt : i % p < p := Nat.mod_lt i hp_pos
    constructor
    · intro hmod
      by_cases ha0 : a % p = 0
      · rw [ha0, Nat.sub_zero, Nat.mod_self]
        rw [Nat.add_mod, ha0, zero_add, Nat.mod_mod] at hmod; exact hmod
      · have hlt : p - a % p < p := by omega
        rw [Nat.mod_eq_of_lt hlt]
        rw [Nat.add_mod] at hmod
        have hsum_pos : 0 < a % p + i % p := by omega
        have hsum_lt : a % p + i % p < 2 * p := by omega
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
        have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one] at hq; omega
    · intro hmod
      rw [Nat.add_mod, hmod]
      by_cases ha0 : a % p = 0
      · rw [ha0, Nat.sub_zero, Nat.mod_self]; simp
      · have hlt : p - a % p < p := by omega
        rw [Nat.mod_eq_of_lt hlt, show a % p + (p - a % p) = p by omega, Nat.mod_self]
  let prs := ascPs.zip rs
  have hcov_iff : ∀ i : ℕ, exactIsCov prs i = true ↔ ∃ p ∈ ascPs, p ∣ a + i := by
    intro i
    unfold exactIsCov
    dsimp only [prs]; rw [hzip_eq, List.any_eq_true]
    simp only [List.mem_map, Prod.exists, beq_iff_eq]
    constructor
    · rintro ⟨p, r0, ⟨p', hp', hpr⟩, hmod⟩
      rcases Prod.mk.inj hpr with ⟨rfl, rfl⟩
      exact ⟨p', hp', (hdvd_iff p' hp' i).mpr hmod⟩
    · rintro ⟨p, hp, hdvd⟩
      exact ⟨p, (p - a % p) % p, ⟨p, hp, rfl⟩, (hdvd_iff p hp i).mp hdvd⟩
  have hmem_M_of_cov : ∀ i < k, exactIsCov prs i = true → a + i ∈ M := by
    intro i hik hc
    rcases (hcov_iff i).mp hc with ⟨p, hp, hpd⟩
    have hp_m := mem_primesBelowFinset.mp ((hps_mem p).mp hp)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hT =>
      hw.2.1 (a + i) hT p hp_m.2 hp_m.1 hpd⟩
  have hmem_M_end : a + 0 ∈ M ∧ a + (k - 1) ∈ M := by
    constructor <;>
      (refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hT => ?_⟩
       have := Finset.mem_Icc.mp (hw.1 hT); omega)
  -- (E1): at least one endpoint is covered!
  have hE1 : exactIsCov prs 0 = true ∨ exactIsCov prs (k - 1) = true := by
    by_contra hboth
    push Not at hboth
    have h0f : exactIsCov prs 0 = false := Bool.eq_false_iff.mpr hboth.1
    have h1f : exactIsCov prs (k - 1) = false := Bool.eq_false_iff.mpr hboth.2
    have hcl_eq : classMod 3 (primesBelow k) (a + 0) = classMod 3 (primesBelow k) (a + (k - 1)) := by
      ext ⟨idx, hidx⟩
      let p := (primesBelow k)[idx]
      have hp_mem : p ∈ ascPs := (hps_mem p).mpr (mem_primesBelowFinset.mpr (mem_primesBelow.mp (List.getElem_mem hidx)))
      have hnd0 : ¬ p ∣ a + 0 := fun hd => by have := (hcov_iff 0).mpr ⟨p, hp_mem, hd⟩; rw [h0f] at this; cases this
      have hnd1 : ¬ p ∣ a + (k - 1) := fun hd => by have := (hcov_iff (k - 1)).mpr ⟨p, hp_mem, hd⟩; rw [h1f] at this; cases this
      simp only [classMod]
      change ((a + 0).factorization p : ZMod 3) = ((a + (k - 1)).factorization p : ZMod 3)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd0, Nat.factorization_eq_zero_of_not_dvd hnd1]
    have hms := lemmaS_distinct_class_sums (l := 3) (M := M) (by decide) (by omega) ha hM_win hM_rough
      (h := 1) (by decide) (by decide)
      (A := {a + 0}) (B := {a + (k - 1)})
      (fun x hx => by simp at hx; subst hx; exact hmem_M_end.1)
      (fun x hx => by simp at hx; subst hx; exact hmem_M_end.2)
      (by simp) (by simp) (by simpa using hcl_eq)
    have heq := Multiset.singleton_inj.mp hms
    omega
  have hnot_both : (!exactIsCov prs 0 && !exactIsCov prs (k - 1)) = false := by
    rcases hE1 with h0 | h1
    · simp [h0]
    · simp [h1]
  let zeroEnd : Option ℕ := if !exactIsCov prs 0 then some 0 else if !exactIsCov prs (k - 1) then some (k - 1) else none
  let posFlags := (List.range k).map (fun i => exactIsCov prs i || (zeroEnd == some i))
  let lastIdx := exactComputeLastIdx k ascPs rs
  let patEntries := prs.map (fun (p, r) => (p, exactPatternsK k p r))
  have hchk_aux : exactRefutCheckAux k posFlags lastIdx patEntries 0 [] cert = true := by
    unfold exactRefutVerify at hchk
    cases cert with
    | e1 =>
      dsimp only at hchk
      change (!exactIsCov prs 0 && !exactIsCov prs (k - 1)) = true at hchk
      rw [hnot_both] at hchk; cases hchk
    | eq1 _ _ | eq2 _ _ _ _ | e3 _ _ | br _ =>
      dsimp only at hchk
      change (if !exactIsCov prs 0 && !exactIsCov prs (k - 1) then true
        else exactRefutCheckAux k posFlags lastIdx patEntries 0 [] _) = true at hchk
      rw [hnot_both] at hchk; simpa using hchk
  clear hchk
  suffices False from this
  ·
    have hpos_M : ∀ i < k, posFlags.getD i false = true → a + i ∈ M := by
      intro i hik hpf
      have hget : posFlags.getD i false = (exactIsCov prs i || (zeroEnd == some i)) := by
        dsimp only [posFlags]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hik]; rfl
      rw [hget, Bool.or_eq_true, beq_iff_eq] at hpf
      rcases hpf with hc | hze
      · exact hmem_M_of_cov i hik hc
      · dsimp only [zeroEnd] at hze
        split_ifs at hze <;> simp at hze
        · subst hze; exact hmem_M_end.1
        · subst hze; exact hmem_M_end.2
    -- Characterize exactLastIdxAux & exactIsFinAt!
    have hlastAux_spec : ∀ (xs : List (ℕ × ℕ)) (i j : ℕ) (acc : Option ℕ),
        (match exactLastIdxAux i j xs acc with
         | none => acc = none ∧ ∀ (t' : ℕ) (ht' : t' < xs.length), i % xs[t'].1 ≠ xs[t'].2
         | some res =>
           (∃ (t : ℕ) (ht : t < xs.length), res = j + t ∧ i % xs[t].1 = xs[t].2 ∧
             ∀ (t' : ℕ) (ht' : t' < xs.length), t < t' → i % xs[t'].1 ≠ xs[t'].2) ∨
           (acc = some res ∧ ∀ (t' : ℕ) (ht' : t' < xs.length), i % xs[t'].1 ≠ xs[t'].2)) := by
      intro xs
      induction xs with
      | nil =>
        intro i j acc; unfold exactLastIdxAux
        cases acc with
        | none => exact ⟨rfl, fun _ ht' => absurd ht' (Nat.not_lt_zero _)⟩
        | some res => exact Or.inr ⟨rfl, fun _ ht' => absurd ht' (Nat.not_lt_zero _)⟩
      | cons hd tl ih =>
        rcases hd with ⟨p0, r0⟩
        intro i j acc; unfold exactLastIdxAux
        have hih := ih i (j + 1) (if i % p0 == r0 then some j else acc)
        cases hres : exactLastIdxAux i (j + 1) tl (if i % p0 == r0 then some j else acc) with
        | none =>
          rw [hres] at hih; rcases hih with ⟨hacc', hall⟩
          by_cases hm0 : i % p0 = r0
          · rw [ite_eq_left (beq_iff_eq.mpr hm0)] at hacc'; cases hacc'
          · have hf : (i % p0 == r0) = false := beq_false_of_ne hm0
            rw [hf] at hacc'; simp only [Bool.false_eq_true, ↓reduceIte] at hacc'
            refine ⟨hacc', fun t' ht' => ?_⟩
            cases t' with
            | zero => exact hm0
            | succ t'' => exact hall t'' (by simp at ht'; omega)
        | some res =>
          rw [hres] at hih
          rcases hih with ⟨t, ht, hreq, hm, hall⟩ | ⟨hacc', hall⟩
          · left
            refine ⟨t + 1, by simp [ht], by omega, hm, fun t' ht' hgt => ?_⟩
            cases t' with
            | zero => omega
            | succ t'' => exact hall t'' (by simp at ht'; omega) (by omega)
          · by_cases hm0 : i % p0 = r0
            · rw [ite_eq_left (beq_iff_eq.mpr hm0), Option.some.injEq] at hacc'
              left
              refine ⟨0, by simp, by omega, hm0, fun t' ht' hgt => ?_⟩
              cases t' with
              | zero => omega
              | succ t'' => exact hall t'' (by simp at ht'; omega)
            · have hf : (i % p0 == r0) = false := beq_false_of_ne hm0
              rw [hf] at hacc'; simp only [Bool.false_eq_true, ↓reduceIte] at hacc'
              right
              refine ⟨hacc', fun t' ht' => ?_⟩
              cases t' with
              | zero => exact hm0
              | succ t'' => exact hall t'' (by simp at ht'; omega)
    have hfin_spec : ∀ (d i : ℕ), i < k → exactIsFinAt lastIdx d i = true →
        ∀ (j' : ℕ) (hj' : j' < ascPs.length), d ≤ j' → (a + i).factorization ascPs[j'] = 0 := by
      intro d i hik hfin j' hj' hdle
      have hget : lastIdx.getD i none = exactLastIdxAux i 0 prs none := by
        dsimp only [lastIdx, exactComputeLastIdx, prs]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hik]; rfl
      unfold exactIsFinAt at hfin; rw [hget] at hfin
      have hlen_prs : prs.length = ascPs.length := by dsimp [prs]; rw [List.length_zip, hps_len, min_self]
      have hj'_prs : j' < prs.length := by omega
      have hprs_get : prs[j']'hj'_prs = (ascPs[j']'hj', (ascPs[j']'hj' - a % ascPs[j']'hj') % ascPs[j']'hj') := by
        dsimp [prs]; simp [List.getElem_zip, rs]
      have hsp := hlastAux_spec prs i 0 none
      cases hl : exactLastIdxAux i 0 prs none with
      | none =>
        rw [hl] at hsp
        have hne := hsp.2 j' hj'_prs
        rw [hprs_get] at hne
        exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hne ((hdvd_iff ascPs[j'] (List.getElem_mem hj') i).mp hd))
      | some j =>
        rw [hl] at hsp hfin
        have hjlt : j < d := nat_blt_iff.mp hfin
        rcases hsp with ⟨t, ht, hjt, _, hall⟩ | ⟨hnone, _⟩
        · have hne := hall j' hj'_prs (by omega)
          rw [hprs_get] at hne
          exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hne ((hdvd_iff ascPs[j'] (List.getElem_mem hj') i).mp hd))
        · cases hnone
    -- Real mod-3 valuation vector of prime `ascPs[j]` is in `exactPatternsK k ascPs[j] rs[j]`!
    have hpat_mem : ∀ (j : ℕ) (hj : j < ascPs.length),
        (List.range k).map (fun i => (a + i).factorization ascPs[j] % 3) ∈ exactPatternsK k ascPs[j] rs[j] := by
      intro j hj
      let p := ascPs[j]
      have hp_mem : p ∈ ascPs := List.getElem_mem hj
      have hpr : Nat.Prime p := (mem_primesBelowFinset.mp ((hps_mem p).mp hp_mem)).2
      have hpk : p < k := (mem_primesBelowFinset.mp ((hps_mem p).mp hp_mem)).1
      have hrs_j : rs[j] = (p - a % p) % p := by simp [rs, p]
      rw [hrs_j]
      unfold exactPatternsK
      rcases hT : exactExpPowGe k p with ⟨T_e, P⟩
      have hsp := exactExpPowGe_spec hk23 hpr.two_le
      rw [hT] at hsp; dsimp only at hsp
      rcases hsp with ⟨hP_eq, hk_le_P, hT1⟩
      let ap := (P - a % P) % P
      have hP_pos : 0 < P := by rw [hP_eq]; exact pow_pos hpr.pos T_e
      have hap_lt : ap < P := Nat.mod_lt _ hP_pos
      have hp_dvd_P : p ∣ P := by rw [hP_eq]; exact dvd_pow_self p (by omega)
      have hP_dvd_aap : P ∣ a + ap := by
        rw [Nat.dvd_iff_mod_eq_zero]
        by_cases ha0 : a % P = 0
        · simp [ap, ha0]
        · have hmod_lt : a % P < P := Nat.mod_lt a hP_pos
          have hlt : P - a % P < P := by omega
          dsimp [ap]; rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_eq_of_lt hlt,
            show a % P + (P - a % P) = P by omega, Nat.mod_self]
      have hap_mod_p : ap % p = (p - a % p) % p :=
        (hdvd_iff p hp_mem ap).mp (dvd_trans hp_dvd_P hP_dvd_aap)
      have hm_lt : ap / p < P / p := by
        rw [Nat.div_lt_iff_lt_mul hpr.pos, Nat.div_mul_cancel hp_dvd_P]; exact hap_lt
      have hap_eq_rm : (p - a % p) % p + (ap / p) * p = ap := by
        rw [← hap_mod_p, mul_comm]; exact Nat.mod_add_div ap p
      have hpt_iff : ∀ (i t : ℕ), t ≤ T_e → (p ^ t ∣ a + i ↔ p ^ t ∣ i + P - ap) := by
        intro i t ht
        have hpt_P : p ^ t ∣ P := by rw [hP_eq]; exact Nat.pow_dvd_pow p ht
        rcases hP_dvd_aap with ⟨q, hq⟩
        have hid : (a + i) + P = P * q + (i + P - ap) := by omega
        constructor
        · intro hd
          have h1 : p ^ t ∣ (a + i) + P := dvd_add hd hpt_P
          rw [hid] at h1
          exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpt_P q)).mp h1
        · intro hd
          have h1 : p ^ t ∣ (a + i) + P := by rw [hid]; exact dvd_add (dvd_mul_of_dvd_left hpt_P q) hd
          exact (Nat.dvd_add_left hpt_P).mp h1
      have hfac_ne_ap : ∀ i < k, i ≠ ap → (a + i).factorization p = exactVpShallow p T_e P ap i := by
        intro i hik hne
        have hvs := exactVpShallowAux_spec p P ap i hpr.two_le T_e 0 1 rfl (by simp)
        change 0 ≤ exactVpShallow p T_e P ap i ∧ exactVpShallow p T_e P ap i ≤ 0 + T_e ∧
          p ^ exactVpShallow p T_e P ap i ∣ (i + P - ap) ∧
          (exactVpShallow p T_e P ap i < 0 + T_e → ¬ p ^ (exactVpShallow p T_e P ap i + 1) ∣ (i + P - ap)) at hvs
        have hw_lt : exactVpShallow p T_e P ap i < T_e := by
          by_contra hge
          have hw_eq : exactVpShallow p T_e P ap i = T_e := by omega
          have hP_dvd : P ∣ i + P - ap := by
            have hd := hvs.2.2.1; rw [hw_eq, ← hP_eq] at hd; exact hd
          rcases hP_dvd with ⟨c, hc⟩
          have hc_eq : c = 1 := by
            have : 0 < i + P - ap := by omega
            have : i + P - ap < 2 * P := by omega
            nlinarith
          rw [hc_eq, mul_one] at hc; omega
        have hd1 : p ^ exactVpShallow p T_e P ap i ∣ a + i := (hpt_iff i _ (by omega)).mpr hvs.2.2.1
        have hd2 : ¬ p ^ (exactVpShallow p T_e P ap i + 1) ∣ a + i := fun hd =>
          hvs.2.2.2 (by omega) ((hpt_iff i _ (by omega)).mp hd)
        have hne0 : a + i ≠ 0 := by omega
        have hle := (hpr.pow_dvd_iff_le_factorization hne0).mp hd1
        have hlt : (a + i).factorization p < exactVpShallow p T_e P ap i + 1 := by
          by_contra hge2
          exact hd2 ((hpr.pow_dvd_iff_le_factorization hne0).mpr (by omega))
        omega
      have hsum_3dvd : 3 ∣ ∑ i ∈ Finset.range k, (a + i).factorization p := by
        rcases hw.2.2 with ⟨y, hy⟩
        have hM_ne0 : ∀ x ∈ M, x ≠ 0 := fun x hx => by have := (hM_win x hx).1; omega
        have hfac_y := congr_arg (fun n => n.factorization p) hy
        rw [Nat.factorization_prod hM_ne0, Finsupp.finsetSum_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac_y
        have hsum_eq : ∑ x ∈ M, x.factorization p = ∑ i ∈ Finset.range k, (a + i).factorization p := by
          have h1 : ∑ x ∈ M, x.factorization p = ∑ x ∈ Finset.Icc a (a + k - 1), x.factorization p := by
            refine Finset.sum_subset Finset.sdiff_subset (fun x hxI hxnot => ?_)
            have hxT : x ∈ T := by by_contra hnt; exact hxnot (Finset.mem_sdiff.mpr ⟨hxI, hnt⟩)
            exact Nat.factorization_eq_zero_of_not_dvd (hw.2.1 x hxT p hpr hpk)
          rw [h1]; symm
          refine Finset.sum_bij (fun i _ => a + i)
            (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
            (fun _ _ _ _ h => Nat.add_left_cancel h)
            (fun x hx => ⟨x - a, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hx; omega), by
              have := Finset.mem_Icc.mp hx; omega⟩)
            (fun _ _ => rfl)
        rw [← hsum_eq]; exact ⟨y.factorization p, hfac_y.symm⟩
      have hpat_eq : exactPatternForA k p T_e P ap = some ((List.range k).map (fun i => (a + i).factorization p % 3)) := by
        have hfold_eq : ∀ (xs : List ℕ) (f : ℕ → ℕ) (acc : ℕ),
            xs.foldl (fun s i => s + f i) acc = acc + (xs.map f).sum := by
          intro xs f; induction xs with
          | nil => intro acc; simp
          | cons x xs ih => intro acc; simp [ih, add_assoc]
        unfold exactPatternForA; dsimp only
        by_cases hap_k : ap < k
        · rw [ite_eq_left (nat_blt_iff.mpr hap_k)]; congr 1
          have hsum_other : (((List.range k).filter (fun i => i != ap)).foldl (fun acc i => acc + exactVpShallow p T_e P ap i) 0) =
              ∑ i ∈ (Finset.range k).erase ap, (a + i).factorization p := by
            rw [hfold_eq, zero_add]
            have hnd : ((List.range k).filter (fun i => i != ap)).Nodup := (List.nodup_range).filter _
            rw [← List.sum_toFinset _ hnd]
            have hfs : ((List.range k).filter (fun i => i != ap)).toFinset = (Finset.range k).erase ap := by
              ext i; simp [Finset.mem_erase, and_comm]
            rw [hfs]
            refine Finset.sum_congr rfl (fun i hi => ?_)
            rcases Finset.mem_erase.mp hi with ⟨hne, hir⟩
            exact (hfac_ne_ap i (Finset.mem_range.mp hir) hne).symm
          have hsplit := Finset.add_sum_erase (Finset.range k) (fun i => (a + i).factorization p)
            (Finset.mem_range.mpr hap_k)
          have hdeep_eq : (a + ap).factorization p % 3 =
              (3 - (((List.range k).filter (fun i => i != ap)).foldl (fun acc i => acc + exactVpShallow p T_e P ap i) 0) % 3) % 3 := by
            rw [hsum_other]; rcases hsum_3dvd with ⟨q, hq⟩; omega
          refine List.map_congr_left (fun i hi => ?_)
          have hik := List.mem_range.mp hi
          by_cases hia : i = ap
          · subst hia; simp [hdeep_eq]
          · have hf : (i == ap) = false := beq_false_of_ne hia
            rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, hfac_ne_ap i hik hia]
        · have hf : Nat.blt ap k = false := by
            cases hb : Nat.blt ap k
            · rfl
            · exact absurd (nat_blt_iff.mp hb) hap_k
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hsum_all : (((List.range k).map (fun i => exactVpShallow p T_e P ap i)).foldl (· + ·) 0) =
              ∑ i ∈ Finset.range k, (a + i).factorization p := by
            have hfl : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· + ·) acc = acc + xs.sum := by
              intro xs; induction xs with
              | nil => intro acc; simp
              | cons x xs ih => intro acc; simp [ih, add_assoc]
            rw [hfl, zero_add, ← List.sum_toFinset _ List.nodup_range]
            have hfs : (List.range k).toFinset = Finset.range k := by ext i; simp
            rw [hfs]
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hik := Finset.mem_range.mp hi
            exact (hfac_ne_ap i hik (by omega)).symm
          have hmod0 : (((List.range k).map (fun i => exactVpShallow p T_e P ap i)).foldl (· + ·) 0) % 3 = 0 := by
            rw [hsum_all]; exact Nat.mod_eq_zero_of_dvd hsum_3dvd
          rw [ite_eq_left (beq_iff_eq.mpr hmod0)]
          congr 1; rw [List.map_map]
          refine List.map_congr_left (fun i hi => ?_)
          have hik := List.mem_range.mp hi
          simp only [Function.comp_apply, hfac_ne_ap i hik (by omega)]
      refine mem_exactDedupPats (List.mem_filterMap.mpr ⟨ap / p, List.mem_range.mpr hm_lt, ?_⟩)
      rw [hap_eq_rm]; exact hpat_eq
    -- Factor the three leaf refutation lemmas (`eq1`, `eq2`, `e3`) and induct on `rem`!
    have heq1_false : ∀ (rem : List (ℕ × List (List ℕ))) (d : ℕ) (pPats : List (ℕ × List ℕ)) (i1 i2 : ℕ),
        pPats.map (·.1) = (ascPs.take d).reverse →
        (∀ pp ∈ pPats, ∀ i < k, pp.2.getD i 0 = (a + i).factorization pp.1 % 3) →
        exactRefutCheckAux k posFlags lastIdx rem d pPats (.eq1 i1 i2) = true → False := by
      intro rem d pPats i1 i2 hmap hpats hc
      unfold exactRefutCheckAux at hc
      simp only [Bool.and_eq_true, nat_blt_iff, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨hi1, hi2⟩, hne⟩, hp1⟩, hp2⟩, hf1⟩, hf2⟩, hall⟩
      have hcl_eq : classMod 3 (primesBelow k) (a + i1) = classMod 3 (primesBelow k) (a + i2) := by
        ext ⟨idx, hidx⟩
        let p := (primesBelow k)[idx]
        have hp_mem : p ∈ ascPs := (hps_mem p).mpr (mem_primesBelowFinset.mpr (mem_primesBelow.mp (List.getElem_mem hidx)))
        obtain ⟨t, ht, hpt⟩ := List.getElem_of_mem hp_mem
        by_cases htd : t < d
        · have hp_in : p ∈ pPats.map (·.1) := by
            rw [hmap, List.mem_reverse, ← hpt]
            have ht' : ascPs[t]'ht = (ascPs.take d)[t]'(by rw [List.length_take]; omega) := by rw [List.getElem_take]
            rw [ht']; exact List.getElem_mem _
          rcases List.mem_map.mp hp_in with ⟨⟨p', pat⟩, hmem_pp, hp'_eq⟩
          dsimp only at hp'_eq
          have heq := hall (p', pat) hmem_pp
          rw [hpats (p', pat) hmem_pp i1 hi1, hpats (p', pat) hmem_pp i2 hi2, hp'_eq] at heq
          simp only [classMod]
          change ((a + i1).factorization p : ZMod 3) = ((a + i2).factorization p : ZMod 3)
          rwa [ZMod.natCast_eq_natCast_iff']
        · have hz1 := hfin_spec d i1 hi1 hf1 t ht (by omega)
          have hz2 := hfin_spec d i2 hi2 hf2 t ht (by omega)
          simp only [classMod]
          change ((a + i1).factorization p : ZMod 3) = ((a + i2).factorization p : ZMod 3)
          rw [← hpt, hz1, hz2]
      have hms := lemmaS_distinct_class_sums (l := 3) (M := M) (by decide) (by omega) ha hM_win hM_rough
        (h := 1) (by decide) (by decide)
        (A := {a + i1}) (B := {a + i2})
        (fun x hx => by simp at hx; subst hx; exact hpos_M i1 hi1 hp1)
        (fun x hx => by simp at hx; subst hx; exact hpos_M i2 hi2 hp2)
        (by simp) (by simp) (by simp [hcl_eq])
      have heq := Multiset.singleton_inj.mp hms
      omega
    have heq2_false : ∀ (rem : List (ℕ × List (List ℕ))) (d : ℕ) (pPats : List (ℕ × List ℕ)) (i1 j1 i2 j2 : ℕ),
        pPats.map (·.1) = (ascPs.take d).reverse →
        (∀ pp ∈ pPats, ∀ i < k, pp.2.getD i 0 = (a + i).factorization pp.1 % 3) →
        exactRefutCheckAux k posFlags lastIdx rem d pPats (.eq2 i1 j1 i2 j2) = true → False := by
      intro rem d pPats i1 j1 i2 j2 hmap hpats hc
      unfold exactRefutCheckAux at hc
      simp only [Bool.and_eq_true, nat_blt_iff, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi1, hj1⟩, hi2⟩, hj2⟩, hne1⟩, hne2⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hall⟩
      have hcl_eq : classMod 3 (primesBelow k) (a + i1) + classMod 3 (primesBelow k) (a + j1) =
          classMod 3 (primesBelow k) (a + i2) + classMod 3 (primesBelow k) (a + j2) := by
        ext ⟨idx, hidx⟩
        let p := (primesBelow k)[idx]
        have hp_mem : p ∈ ascPs := (hps_mem p).mpr (mem_primesBelowFinset.mpr (mem_primesBelow.mp (List.getElem_mem hidx)))
        obtain ⟨t, ht, hpt⟩ := List.getElem_of_mem hp_mem
        by_cases htd : t < d
        · have hp_in : p ∈ pPats.map (·.1) := by
            rw [hmap, List.mem_reverse, ← hpt]
            have ht' : ascPs[t]'ht = (ascPs.take d)[t]'(by rw [List.length_take]; omega) := by rw [List.getElem_take]
            rw [ht']; exact List.getElem_mem _
          rcases List.mem_map.mp hp_in with ⟨⟨p', pat⟩, hmem_pp, hp'_eq⟩
          dsimp only at hp'_eq
          have heq := hall (p', pat) hmem_pp
          rw [hpats (p', pat) hmem_pp i1 hi1, hpats (p', pat) hmem_pp j1 hj1,
            hpats (p', pat) hmem_pp i2 hi2, hpats (p', pat) hmem_pp j2 hj2] at heq
          dsimp only at heq; rw [hp'_eq] at heq
          simp only [Pi.add_apply, classMod]
          change ((a + i1).factorization p : ZMod 3) + ((a + j1).factorization p : ZMod 3) =
            ((a + i2).factorization p : ZMod 3) + ((a + j2).factorization p : ZMod 3)
          rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
          omega
        · have hz1 := hfin_spec d i1 hi1 hf1 t ht (by omega)
          have hz2 := hfin_spec d j1 hj1 hf2 t ht (by omega)
          have hz3 := hfin_spec d i2 hi2 hf3 t ht (by omega)
          have hz4 := hfin_spec d j2 hj2 hf4 t ht (by omega)
          simp only [Pi.add_apply, classMod]
          change ((a + i1).factorization p : ZMod 3) + ((a + j1).factorization p : ZMod 3) =
            ((a + i2).factorization p : ZMod 3) + ((a + j2).factorization p : ZMod 3)
          rw [← hpt, hz1, hz2, hz3, hz4]
      have hms := lemmaS_distinct_class_sums (l := 3) (M := M) (by decide) (by omega) ha hM_win hM_rough
        (h := 2) (by decide) (by decide)
        (A := {a + i1, a + j1}) (B := {a + i2, a + j2})
        (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hpos_M i1 hi1 hp1; exact hpos_M j1 hj1 hp2)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hpos_M i2 hi2 hp3; exact hpos_M j2 hj2 hp4)
        (by simp) (by simp) (by simp [hcl_eq])
      have hmem : a + i1 ∈ ({a + i2, a + j2} : Multiset ℕ) := hms ▸ (by simp)
      simp at hmem
      omega
    have hmain : ∀ (rem : List (ℕ × List (List ℕ))) (d : ℕ) (pPats : List (ℕ × List ℕ)) (c : ExactRefutCert),
        rem = patEntries.drop d → d ≤ ascPs.length →
        pPats.map (·.1) = (ascPs.take d).reverse →
        (∀ pp ∈ pPats, ∀ i < k, pp.2.getD i 0 = (a + i).factorization pp.1 % 3) →
        exactRefutCheckAux k posFlags lastIdx rem d pPats c = true → False := by
      intro rem
      induction rem with
      | nil =>
        intro d pPats c hrem hd hmap hpats hc
        cases c with
        | e1 => simp [exactRefutCheckAux] at hc
        | eq1 i1 i2 => exact heq1_false [] d pPats i1 i2 hmap hpats hc
        | eq2 i1 j1 i2 j2 => exact heq2_false [] d pPats i1 j1 i2 j2 hmap hpats hc
        | br _ => simp [exactRefutCheckAux] at hc
        | e3 q wits =>
          unfold exactRefutCheckAux at hc; dsimp only at hc
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, nat_ble_iff] at hc
          rcases hc with ⟨⟨⟨hq_or, _⟩, hwlen⟩, he3⟩
          have hq : q = 7 ∨ q = 13 ∨ q = 19 ∨ q = 31 := by tauto
          have hq_pos : 0 < q := by rcases hq with rfl | rfl | rfl | rfl <;> decide
          have hlen_pe : patEntries.length = ascPs.length := by
            dsimp [patEntries, prs]; rw [List.length_map, List.length_zip, hps_len, min_self]
          have hd_eq : d = ascPs.length := by
            have h0 : (patEntries.drop d).length = 0 := by rw [← hrem]; rfl
            rw [List.length_drop, hlen_pe] at h0; omega
          subst hd_eq
          rw [List.take_length] at hmap
          have hM_lt : a % q < wits.length := by rw [hwlen]; exact Nat.mod_lt a hq_pos
          have hget := exactCheckE3Aux_getElem k q posFlags pPats (exactCubesMod q) 0 wits (a % q) hM_lt he3
          dsimp only at hget
          set i := wits[a % q]'hM_lt
          rcases hget with ⟨hik, hpi, _, hallc⟩
          have hiM : a + i ∈ M := hpos_M i hik hpi
          obtain ⟨z, hz⟩ := cube_part_decomp_asc (by omega) ha hw hiM
          have hc_mem := exactCubesMod_mem hq z
          have hbad := hallc ((z * z * z) % q) hc_mem
          apply hbad
          have hprod_eq : exactProdModPats q i pPats (1 % q) =
              (ascPs.map (fun p => p ^ ((a + i).factorization p % 3))).prod % q := by
            rw [exactProdModPats_eq q i (a + i) pPats 1 (fun pp hpp => hpats pp hpp i hik), one_mul]
            have hmap2 : pPats.map (fun pp => pp.1 ^ ((a + i).factorization pp.1 % 3)) =
                (pPats.map (·.1)).map (fun p => p ^ ((a + i).factorization p % 3)) := by rw [List.map_map]; rfl
            rw [hmap2, hmap, List.map_reverse, List.prod_reverse]
          rw [hprod_eq]
          have hL : ((ascPs.map (fun p => p ^ ((a + i).factorization p % 3))).prod % q * ((z * z * z) % q)) % q =
              ((ascPs.map (fun p => p ^ ((a + i).factorization p % 3))).prod * z ^ 3) % q := by
            rw [show z ^ 3 = z * z * z by ring, ← Nat.mul_mod]
          rw [hL, ← hz, zero_add, Nat.mod_add_mod]
      | cons ent rest ih =>
        intro d pPats c hrem hd hmap hpats hc
        cases c with
        | e1 => simp [exactRefutCheckAux] at hc
        | eq1 i1 i2 => exact heq1_false (ent :: rest) d pPats i1 i2 hmap hpats hc
        | eq2 i1 j1 i2 j2 => exact heq2_false (ent :: rest) d pPats i1 j1 i2 j2 hmap hpats hc
        | e3 _ _ => simp [exactRefutCheckAux] at hc
        | br kids =>
          rcases ent with ⟨p0, pats⟩
          unfold exactRefutCheckAux at hc; dsimp only at hc
          have hlen_pe : patEntries.length = ascPs.length := by
            dsimp [patEntries, prs]; rw [List.length_map, List.length_zip, hps_len, min_self]
          have hd_lt : d < ascPs.length := by
            by_contra hge
            have : patEntries.drop d = [] := List.drop_eq_nil_of_le (by omega)
            rw [this] at hrem; cases hrem
          have hdrop := List.drop_eq_getElem_cons (show d < patEntries.length by omega)
          rw [hdrop] at hrem
          have hent_eq : (p0, pats) = patEntries[d]'(by omega) := (List.cons.inj hrem).1
          have hrest_eq : rest = patEntries.drop (d + 1) := (List.cons.inj hrem).2
          have hget_pe : patEntries[d]'(by omega) = (ascPs[d]'hd_lt, exactPatternsK k (ascPs[d]'hd_lt) (rs[d]'(by omega))) := by
            dsimp [patEntries, prs]; simp [List.getElem_zip]
          rw [hget_pe] at hent_eq
          rcases Prod.mk.inj hent_eq with ⟨rfl, rfl⟩
          let pat := (List.range k).map (fun i => (a + i).factorization ascPs[d] % 3)
          obtain ⟨ck, _, hck⟩ := exactCheckKids_mem _ _ kids pat hc (hpat_mem d hd_lt)
          refine ih (d + 1) ((ascPs[d], pat) :: pPats) ck hrest_eq (by omega) ?_ ?_ hck
          · simp only [List.map_cons, hmap, List.take_succ_eq_append_getElem hd_lt, List.reverse_append, List.reverse_singleton]
            rfl
          · intro pp hpp i hik
            rcases List.mem_cons.mp hpp with rfl | hrest_pp
            · dsimp only [pat]
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hik]; rfl
            · exact hpats pp hrest_pp i hik
    exact hmain patEntries 0 [] cert (by simp) (Nat.zero_le _) (by simp) (fun _ h => absurd h List.not_mem_nil) hchk_aux

/-! ## 3. Soundness of `exactGeomVerifyK` & Complete Pure-Kernel Discharge of `6 ≤ k ≤ 23` -/

private def lexLe' : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then lexLe' xs ys else fastLt x y

private theorem lexLe'_total :
    ∀ (xs ys : List ℕ), xs.length = ys.length → lexLe' xs ys = true ∨ lexLe' ys xs = true
  | [], [], _ => Or.inl rfl
  | x :: xs, y :: ys, hlen => by
    unfold lexLe'
    by_cases hxy : x = y
    · subst hxy; simp only [beq_self_eq_true, ↓reduceIte]
      exact lexLe'_total xs ys (by simp at hlen; omega)
    · have hf1 : (x == y) = false := beq_false_of_ne hxy
      have hf2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
      rw [hf1, hf2]; simp only [Bool.false_eq_true, ↓reduceIte, fastLt_iff]
      omega

private theorem exactGeomCheckKids_mem (k p : ℕ) (symTied : Bool) (fn : ℕ → Bool → ExactGeomCert → Bool) :
    ∀ (steps r0 : ℕ) (kids : List ExactGeomCert) (r : ℕ),
      exactGeomCheckKids k p symTied fn steps r0 kids = true →
      r0 ≤ r → r < r0 + steps →
      (symTied = true → r ≤ geomRevRes k p r) →
      ∃ c, fn r (symTied && (r == geomRevRes k p r)) c = true
  | 0, _, _, _, _, h1, h2, _ => by omega
  | steps + 1, r0, kids, r, hchk, h1, h2, hsym => by
    unfold exactGeomCheckKids at hchk; dsimp only at hchk
    by_cases hskip : (symTied && Nat.blt (geomRevRes k p r0) r0) = true
    · rw [ite_eq_left hskip] at hchk
      have hne : r ≠ r0 := by
        rintro rfl
        simp only [Bool.and_eq_true, nat_blt_iff] at hskip
        have := hsym hskip.1; omega
      exact exactGeomCheckKids_mem k p symTied fn steps (r0 + 1) kids r hchk (by omega) (by omega) hsym
    · have hf : (symTied && Nat.blt (geomRevRes k p r0) r0) = false := Bool.eq_false_iff.mpr hskip
      rw [hf] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases kids with
      | nil => simp at hchk
      | cons c cs =>
        dsimp only at hchk
        cases hfn : fn r0 (symTied && (r0 == geomRevRes k p r0)) c with
        | false => rw [hfn] at hchk; simp at hchk
        | true =>
          rw [hfn] at hchk; simp only [↓reduceIte] at hchk
          by_cases heq : r = r0
          · subst heq; exact ⟨c, hfn⟩
          · exact exactGeomCheckKids_mem k p symTied fn steps (r0 + 1) cs r hchk (by omega) (by omega) hsym

private theorem exactLookupAss_eq {p r0 : ℕ} :
    ∀ {ass : List GeomAss}, (∃ a ∈ ass, a.p = p) → (∀ a ∈ ass, a.p = p → a.r = r0) →
      exactLookupAss p ass = r0
  | [], ⟨_, h, _⟩, _ => absurd h List.not_mem_nil
  | a :: rest, hex, hall => by
    unfold exactLookupAss
    by_cases h : a.p = p
    · rw [ite_eq_left (beq_iff_eq.mpr h)]; exact hall a (List.mem_cons_self ..) h
    · rw [ite_eq_right (by simp [h])]
      rcases hex with ⟨a', ha', hap'⟩
      rcases List.mem_cons.mp ha' with rfl | hrest
      · exact absurd hap' h
      · exact exactLookupAss_eq ⟨a', hrest, hap'⟩ (fun b hb => hall b (List.mem_cons_of_mem _ hb))

/-- Master soundness of `exactGeomVerifyK` on `6 ≤ k ≤ 23`:
if `exactGeomVerifyK k cert = true`, then NO cube rough-deleted power window `(a, k, T)` with
`a > k ^ 3` can exist! -/
theorem exactGeomVerifyK_infeasible {a k : ℕ} {T : Finset ℕ}
    (hk6 : 6 ≤ k) (hk23 : k ≤ 23) (ha : k ^ 3 < a)
    (hw : IsRoughDeletedPowerWindow 3 a k T) {cert : ExactGeomCert}
    (hc : exactGeomVerifyK k cert = true) : False := by
  classical
  let ps := geomMrvPrimes k
  let ascPs := (List.range k).filter geomIsPrimeSmall
  have hps_nd : ps.Nodup := geomMrvPrimes_nodup k
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ primesBelowFinset k := fun _ => mem_geomMrvPrimes_iff
  have hasc_mem : ∀ p, p ∈ ascPs ↔ p ∈ primesBelowFinset k := fun p => by
    simp only [ascPs, List.mem_filter, List.mem_range, geomIsPrimeSmall_iff, mem_primesBelowFinset]
  let rOrig : primesBelowFinset k → ℕ := fun p => (p.1 - a % p.1) % p.1
  have hrOrig : CubeGeomVecFeasible k rOrig := cubeGeomVec_sound (by omega) ha hw
  let rRev : primesBelowFinset k → ℕ := fun p => revRes k p.1 (rOrig p)
  have hrRev : CubeGeomVecFeasible k rRev := cubeGeomVec_rev (by omega) hrOrig
  -- Pick whichever of `rOrig` or `rRev` is lexicographically ≤ its reverse on `ps`!
  let rList := ps.map (fun p => if hp : p ∈ primesBelowFinset k then rOrig ⟨p, hp⟩ % p else 0)
  let revList := ps.map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (rOrig ⟨p, hp⟩ % p) else 0)
  have hpick : ∃ (r : primesBelowFinset k → ℕ), CubeGeomVecFeasible k r ∧
      (r = rOrig ∨ r = rRev) ∧
      lexLe' (ps.map (fun p => if hp : p ∈ primesBelowFinset k then r ⟨p, hp⟩ % p else 0))
            (ps.map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (r ⟨p, hp⟩ % p) else 0)) = true := by
    rcases lexLe'_total rList revList (by simp [rList, revList]) with h1 | h2
    · exact ⟨rOrig, hrOrig, Or.inl rfl, h1⟩
    · refine ⟨rRev, hrRev, Or.inr rfl, ?_⟩
      have hrev_eq : ps.map (fun p => if hp : p ∈ primesBelowFinset k then rRev ⟨p, hp⟩ % p else 0) = revList := by
        refine List.map_congr_left (fun p hp => ?_)
        have hpm := (hps_mem p).mp hp; simp only [dite_eq_left hpm, rRev]
        have hp0 := (mem_primesBelowFinset.mp hpm).2.pos
        have h1 : revRes k p (rOrig ⟨p, hpm⟩) = revRes k p (rOrig ⟨p, hpm⟩ % p) := by unfold revRes; simp [rOrig]
        rw [h1, Nat.mod_eq_of_lt (revRes_lt hp0)]
      have hrev_rev_eq : ps.map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (rRev ⟨p, hp⟩ % p) else 0) = rList := by
        refine List.map_congr_left (fun p hp => ?_)
        have hpm := (hps_mem p).mp hp; simp only [dite_eq_left hpm, rRev]
        have hp0 := (mem_primesBelowFinset.mp hpm).2.pos
        have h1 : revRes k p (rOrig ⟨p, hpm⟩) = revRes k p (rOrig ⟨p, hpm⟩ % p) := by unfold revRes; simp [rOrig]
        rw [h1, Nat.mod_eq_of_lt (revRes_lt hp0), revRes_invol hp0 (Nat.mod_lt _ hp0)]
      rw [hrev_eq, hrev_rev_eq]; exact h2
  rcases hpick with ⟨r, hr, hr_cases, hlex⟩
  let rfn : ℕ → ℕ := fun p => if hp : p ∈ primesBelowFinset k then r ⟨p, hp⟩ % p else 0
  have hrfn_prop : ∀ p ∈ ps, 0 < p ∧ rfn p < p := by
    intro p hp; have hpm := (hps_mem p).mp hp
    have hp0 := (mem_primesBelowFinset.mp hpm).2.pos
    exact ⟨hp0, by dsimp [rfn]; rw [dite_eq_left hpm]; exact Nat.mod_lt _ hp0⟩
  unfold exactGeomVerifyK at hc; dsimp only at hc
  rcases hbe : geomBuildPEntries k ps with ⟨entries, totG, totN, totP⟩
  change match geomBuildPEntries k ps with
    | (es, totG, totN, totP) => exactGeomCheckCert k ps.length ascPs es totG es 0 totG totN totP [] 0 true cert = true at hc
  rw [hbe] at hc; dsimp only at hc
  have hspec := geomBuildPEntries_spec k ps
  rw [hbe] at hspec; dsimp only at hspec
  rcases hspec with ⟨hlen_e, hmap_e, hsum_e, hsuf_e⟩
  have hleaf_false : ∀ (d sufGd sufNd sufPd : ℕ) (ass : List GeomAss) (wildN m1 rule : ℕ),
      d ≤ ps.length →
      (sufGd, sufNd, sufPd) = (geomBuildPEntries k (ps.drop d)).2 →
      GeomAssValid k r d ass wildN →
      (Nat.ble m1 ps.length && geomCheckLeaf k entries totG d sufGd sufNd sufPd ass wildN m1 rule) = true → False := by
    intro d sufGd sufNd sufPd ass wildN m1 rule hd hsuf_d hval hchk
    simp only [Bool.and_eq_true, nat_ble_iff] at hchk
    refine geomCheckLeaf_infeasible hk6 (by omega) hr (m1 := m1) (rule := rule) hchk.1 hd hsuf_d hval ?_
    change geomCheckLeaf k (geomBuildPEntries k ps).1 (geomBuildPEntries k ps).2.1 d sufGd sufNd sufPd ass wildN m1 rule = true
    rw [hbe]; exact hchk.2
  have hsurv_false : ∀ (ass : List GeomAss) (wildN : ℕ) (c1 c2 : ExactRefutCert),
      GeomAssValid k r ps.length ass wildN →
      ((wildN == 0) && exactSurvKills k ascPs ass c1 c2) = true → False := by
    intro ass wildN c1 c2 hval hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨rfl, hkills⟩
    rcases hval with ⟨_, hass_spec, _, hwc⟩
    have hall_idx : ∀ j < ps.length, j ∈ ass.map (·.idx) := by
      intro j hj
      by_contra hnot
      have hpos : 0 < ((Finset.range ps.length).filter (fun i => i ∉ ass.map (·.idx))).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hnot⟩⟩
      omega
    have hlookup : ∀ p ∈ ascPs, exactLookupAss p ass = rfn p := by
      intro p hp
      have hp_ps : p ∈ ps := (hps_mem p).mpr ((hasc_mem p).mp hp)
      obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp_ps
      rcases List.mem_map.mp (hall_idx j hj) with ⟨a0, ha0, ha0_idx⟩
      rcases hass_spec a0 ha0 with ⟨_, _, ha0_p, _⟩
      have ha0_eq : a0.p = p := by
        rw [ha0_p]; change ps[a0.idx] = p; simp only [ha0_idx, hpj]
      refine exactLookupAss_eq ⟨a0, ha0, ha0_eq⟩ (fun b hb hbp => ?_)
      rcases hass_spec b hb with ⟨_, _, hbp', hbr'⟩
      rw [hbr', ← hbp', hbp]
    have hrs_eq : ascPs.map (fun p => exactLookupAss p ass) = ascPs.map rfn :=
      List.map_congr_left hlookup
    unfold exactSurvKills at hkills
    simp only [Bool.and_eq_true, hrs_eq] at hkills
    rcases hr_cases with rfl | rfl
    · have h1 : ascPs.map rfn = ascPs.map (fun p => (p - a % p) % p) := by
        refine List.map_congr_left (fun p hp => ?_)
        have hpm := (hasc_mem p).mp hp
        simp only [rfn, dite_eq_left hpm, rOrig, Nat.mod_mod]
      rw [h1] at hkills
      exact exactRefutVerify_sound hk6 hk23 ha hw hkills.1
    · have h2 : List.zipWith (fun p r0 => geomRevRes k p r0) ascPs (ascPs.map rfn) =
          ascPs.map (fun p => (p - a % p) % p) := by
        have haux : ∀ (qs : List ℕ), (∀ p ∈ qs, p ∈ primesBelowFinset k) →
            List.zipWith (fun p r0 => geomRevRes k p r0) qs (qs.map rfn) =
            qs.map (fun p => (p - a % p) % p) := by
          intro qs; induction qs with
          | nil => intro _; rfl
          | cons p qs ih =>
            intro hqm
            have hpm := hqm p (List.mem_cons_self ..)
            have hp0 := (mem_primesBelowFinset.mp hpm).2.pos
            simp only [List.map_cons, List.zipWith_cons_cons, rfn, dite_eq_left hpm, rRev]
            congr 1
            · change revRes k p (revRes k p (rOrig ⟨p, hpm⟩) % p) = (p - a % p) % p
              rw [Nat.mod_eq_of_lt (revRes_lt hp0), revRes_invol hp0 (Nat.mod_lt _ hp0)]
            · exact ih (fun q hq => hqm q (List.mem_cons_of_mem _ hq))
        exact haux ascPs (fun p hp => (hasc_mem p).mp hp)
      rw [h2] at hkills
      exact exactRefutVerify_sound hk6 hk23 ha hw hkills.2
  -- Main structural induction on `rem = entries.drop d`:
  have hmain : ∀ (rem : List GeomPEntry) (d sufGd sufNd sufPd : ℕ) (ass : List GeomAss) (wildN : ℕ)
      (symTied : Bool) (c : ExactGeomCert),
      rem = entries.drop d → d ≤ ps.length →
      (sufGd, sufNd, sufPd) = (geomBuildPEntries k (ps.drop d)).2 →
      GeomAssValid k r d ass wildN →
      (symTied = true → lexLe' ((ps.drop d).map rfn) ((ps.drop d).map (fun p => revRes k p (rfn p))) = true) →
      exactGeomCheckCert k ps.length ascPs entries totG rem d sufGd sufNd sufPd ass wildN symTied c = true → False := by
    intro rem
    induction rem with
    | nil =>
      intro d sufGd sufNd sufPd ass wildN symTied c hrem hd hsuf hval _ hchk
      have hd_eq : d = ps.length := by
        have h0 : (entries.drop d).length = 0 := by rw [← hrem]; rfl
        rw [List.length_drop, hlen_e] at h0; omega
      subst hd_eq
      cases c with
      | d m1 rule => exact hleaf_false ps.length sufGd sufNd sufPd ass wildN m1 rule le_rfl hsuf hval hchk
      | s c1 c2 => exact hsurv_false ass wildN c1 c2 hval hchk
      | b _ => simp [exactGeomCheckCert] at hchk
      | w _ _ => simp [exactGeomCheckCert] at hchk
    | cons ent rest ih =>
      intro d sufGd sufNd sufPd ass wildN symTied c hrem hd hsuf hval hsym hchk
      have hd_lt : d < ps.length := by
        by_contra hge
        have : entries.drop d = [] := List.drop_eq_nil_of_le (by omega)
        rw [this] at hrem; cases hrem
      have hent_eq : ent = entries[d]'(by omega) := by
        have hdrop := List.drop_eq_getElem_cons (show d < entries.length by omega)
        rw [hdrop] at hrem; exact (List.cons.inj hrem).1
      have hrest_eq : rest = entries.drop (d + 1) := by
        have hdrop := List.drop_eq_getElem_cons (show d < entries.length by omega)
        rw [hdrop] at hrem; exact (List.cons.inj hrem).2
      have hp_eq : ent.p = ps[d] := by
        rw [hent_eq]
        have := congr_arg (fun l => l[d]?) hmap_e
        simp [List.getElem?_eq_getElem (show d < entries.length by omega),
          List.getElem?_eq_getElem hd_lt] at this
        exact this
      have hsuf_next : (ent.sufG, ent.sufN, ent.sufPlus) = (geomBuildPEntries k (ps.drop (d + 1))).2 := by
        rw [hent_eq]; exact hsuf_e d (by omega)
      have hr0_lt : rfn ps[d] < ps[d] := (hrfn_prop ps[d] (List.getElem_mem hd_lt)).2
      have hsym_r0 : symTied = true → rfn ps[d] ≤ geomRevRes k ps[d] (rfn ps[d]) := by
        intro hst; have hl := hsym hst
        have hdrop_p : ps.drop d = ps[d] :: ps.drop (d + 1) := List.drop_eq_getElem_cons hd_lt
        rw [hdrop_p] at hl; simp only [List.map_cons, lexLe'] at hl
        by_cases heq : rfn ps[d] = revRes k ps[d] (rfn ps[d])
        · change rfn ps[d] ≤ revRes k ps[d] (rfn ps[d]); omega
        · have hf : (rfn ps[d] == revRes k ps[d] (rfn ps[d])) = false := beq_false_of_ne heq
          rw [hf] at hl; simp only [Bool.false_eq_true, ↓reduceIte, fastLt_iff] at hl
          change rfn ps[d] ≤ revRes k ps[d] (rfn ps[d]); omega
      have hsym_next : ∀ hnt : (symTied && (rfn ps[d] == geomRevRes k ps[d] (rfn ps[d]))) = true,
          lexLe' ((ps.drop (d + 1)).map rfn) ((ps.drop (d + 1)).map (fun p => revRes k p (rfn p))) = true := by
        intro hnt
        simp only [Bool.and_eq_true, beq_iff_eq] at hnt
        have hl := hsym hnt.1
        have hdrop_p : ps.drop d = ps[d] :: ps.drop (d + 1) := List.drop_eq_getElem_cons hd_lt
        rw [hdrop_p] at hl; simp only [List.map_cons, lexLe'] at hl
        have heq : rfn ps[d] = revRes k ps[d] (rfn ps[d]) := hnt.2
        rw [beq_iff_eq.mpr heq] at hl; simpa using hl
      have hass_step : GeomAssValid k r (d + 1) (⟨d, ps[d], rfn ps[d]⟩ :: ass) wildN := by
        rcases hval with ⟨hnd, hsp, hwsp, hwc⟩
        have hd_not : d ∉ ass.map (·.idx) := by
          intro hm; rcases List.mem_map.mp hm with ⟨a', ha', hae⟩
          rcases hsp a' ha' with ⟨_, hlt, _, _⟩; omega
        refine ⟨List.nodup_cons.mpr ⟨hd_not, hnd⟩, ?_, ?_, ?_⟩
        · intro a' ha'; rcases List.mem_cons.mp ha' with rfl | hm
          · exact ⟨hd_lt, by dsimp only; omega, rfl, rfl⟩
          · rcases hsp a' hm with ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, h4⟩
        · intro j hj hnot
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          exact hwsp j (by omega) hnot.2
        · rw [hwc, Finset.range_add_one, Finset.filter_insert]
          have hmem_d : d ∈ (⟨d, ps[d], rfn ps[d]⟩ :: ass).map (·.idx) := List.mem_cons_self ..
          rw [ite_eq_right (not_not.mpr hmem_d)]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range, List.map_cons, List.mem_cons, not_or]
          constructor
          · rintro ⟨hjr, hnj⟩; exact ⟨hjr, by omega, hnj⟩
          · rintro ⟨hjr, _, hnj⟩; exact ⟨hjr, hnj⟩
      cases c with
      | d m1 rule => exact hleaf_false d sufGd sufNd sufPd ass wildN m1 rule hd hsuf hval hchk
      | s _ _ => simp [exactGeomCheckCert] at hchk
      | b kids =>
        unfold exactGeomCheckCert at hchk; dsimp only at hchk
        rw [hp_eq] at hchk
        obtain ⟨ck, hck⟩ := exactGeomCheckKids_mem k ps[d] symTied _ ps[d] 0 kids (rfn ps[d]) hchk
          (Nat.zero_le _) (by omega) hsym_r0
        exact ih (d + 1) ent.sufG ent.sufN ent.sufPlus (⟨d, ps[d], rfn ps[d]⟩ :: ass) wildN
          (symTied && (rfn ps[d] == geomRevRes k ps[d] (rfn ps[d]))) ck
          hrest_eq (by omega) hsuf_next hass_step hsym_next hck
      | w kids wild =>
        unfold exactGeomCheckCert at hchk; dsimp only at hchk
        rw [hp_eq] at hchk
        by_cases hcond : (Nat.ble k (ps[d] * ps[d]) && Nat.blt k (2 * ps[d]) && Nat.ble 5 d) = true
        · rw [ite_eq_left hcond] at hchk
          simp only [Bool.and_eq_true, nat_ble_iff, nat_blt_iff] at hcond
          rcases hcond with ⟨⟨hpsq, h2p⟩, hd5⟩
          cases hkids_ok : exactGeomCheckKids k ps[d] symTied
              (fun r0 nextTied ck => exactGeomCheckCert k ps.length ascPs entries totG rest (d + 1)
                ent.sufG ent.sufN ent.sufPlus (⟨d, ps[d], r0⟩ :: ass) wildN nextTied ck)
              (k - ps[d]) 0 kids with
          | false => rw [hkids_ok] at hchk; simp at hchk
          | true =>
            rw [hkids_ok] at hchk; simp only [↓reduceIte] at hchk
            by_cases hr_lt : rfn ps[d] < k - ps[d]
            · obtain ⟨ck, hck⟩ := exactGeomCheckKids_mem k ps[d] symTied _ (k - ps[d]) 0 kids (rfn ps[d])
                hkids_ok (Nat.zero_le _) (by omega) hsym_r0
              exact ih (d + 1) ent.sufG ent.sufN ent.sufPlus (⟨d, ps[d], rfn ps[d]⟩ :: ass) wildN
                (symTied && (rfn ps[d] == geomRevRes k ps[d] (rfn ps[d]))) ck
                hrest_eq (by omega) hsuf_next hass_step hsym_next hck
            · have hpk : ps[d] < k := (mem_primesBelowFinset.mp ((hps_mem ps[d]).mp (List.getElem_mem hd_lt))).1
              have hN1 : geomNVal k ps[d] (rfn ps[d]) = 1 := by
                unfold geomNVal
                rw [ite_eq_left (nat_blt_iff.mpr (by omega))]
                have hdiv0 : (k - 1 - rfn ps[d]) / ps[d] = 0 := Nat.div_eq_of_lt (by omega)
                rw [hdiv0]
              have hNp0 : geomNpVal k ps[d] (rfn ps[d]) = 0 := by
                unfold geomNpVal; rw [hN1]
                have hb : (Nat.ble k (ps[d] * ps[d]) && (1 % 3 == 1)) = true := by simp [hpsq]
                rw [ite_eq_left hb]
              have hass_wild : GeomAssValid k r (d + 1) ass (wildN + 1) := by
                rcases hval with ⟨hnd, hsp, hwsp, hwc⟩
                have hd_not : d ∉ ass.map (·.idx) := by
                  intro hm; rcases List.mem_map.mp hm with ⟨a', ha', hae⟩
                  rcases hsp a' ha' with ⟨_, hlt, _, _⟩; omega
                refine ⟨hnd, ?_, ?_, ?_⟩
                · intro a' ha'; rcases hsp a' ha' with ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, h4⟩
                · intro j hj hnot
                  by_cases hjd : j = d
                  · subst hjd; exact ⟨hd5, fun _ => ⟨hNp0, le_of_eq hN1⟩⟩
                  · exact hwsp j (by omega) hnot
                · rw [hwc, Finset.range_add_one, Finset.filter_insert, ite_eq_left hd_not,
                    Finset.card_insert_of_notMem (by simp)]
              exact ih (d + 1) ent.sufG ent.sufN ent.sufPlus ass (wildN + 1) false wild
                hrest_eq (by omega) hsuf_next hass_wild (fun h => by cases h) hchk
        · have hf : (Nat.ble k (ps[d] * ps[d]) && Nat.blt k (2 * ps[d]) && Nat.ble 5 d) = false :=
            Bool.eq_false_iff.mpr hcond
          rw [hf] at hchk; simp at hchk
  have hlex_rfn : lexLe' (ps.map rfn) (ps.map (fun p => revRes k p (rfn p))) = true := by
    have hmap_rev : ps.map (fun p => revRes k p (rfn p)) =
        ps.map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (r ⟨p, hp⟩ % p) else 0) :=
      List.map_congr_left (fun p hp => by have hpm := (hps_mem p).mp hp; simp only [rfn, hpm, ↓reduceDIte])
    rw [hmap_rev]; exact hlex
  exact hmain entries 0 totG totN totP [] 0 true cert (by simp) (Nat.zero_le _) (by simp [hbe])
    ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => by omega, by simp⟩
    (fun _ => by simpa using hlex_rfn) hc

/-- **Complete Pure-Kernel Discharge of `exact.c` (`cube_impossible_6_to_23`)**:
ZERO external compute certificates! Eliminates ALL cube rough-deleted power windows on
`6 ≤ k ≤ 23` with `a > k ^ 3` directly inside Lean 4's pure kernel! -/
theorem cube_impossible_6_to_23 {a k : ℕ} {T : Finset ℕ}
    (hk6 : 6 ≤ k) (hk23 : k ≤ 23) (ha : k ^ 3 < a)
    (hw : IsRoughDeletedPowerWindow 3 a k T) : False := by
  interval_cases k
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_6_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_7_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_8_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_9_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_10_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_11_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_12_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_13_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_14_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_15_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_16_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_17_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_18_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_19_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_20_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_21_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_22_ok
  · exact exactGeomVerifyK_infeasible (by decide) (by decide) ha hw exactCert_23_ok

/-! ## 4. ZERO-COMPUTE-CERT Assembly: `Phase45BaseHyp` & Headline Theorem 1! -/

/-- **ZERO-COMPUTE-CERT `(H2)` (Cubes, `h2_cubes_from_literature`)**:
Depends ONLY on `AtomicLiteratureHyp` (7 published textbook theorems) — ZERO compute certificates! -/
theorem h2_cubes_from_literature (hLit : AtomicLiteratureHyp)
    {a b : ℕ} (hblk : IsCompositeBlock a b) (hpow : IsPerfectPower 3 (compositeProd a b)) :
    a = 4 ∧ b = 9 := by
  by_contra hne49
  let k := b - a + 1
  have ha_gt : k ^ 3 < a := h1_large_start_from_atomic hLit (by decide) hblk hne49 hpow
  have hk6 : 6 ≤ k := by
    by_contra hlt; exact no_composite_power_span_le_5 hLit (by decide) hblk (by omega) hpow
  by_cases hk23 : k ≤ 23
  · have hw := compositeBlock_to_roughDeletedWindow hblk rfl
      (by have : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k; omega) hpow
    exact cube_impossible_6_to_23 hk6 hk23 ha_gt hw
  · by_cases hk54 : k ≤ 54
    · have hw := compositeBlock_to_roughDeletedWindow hblk rfl
        (by have : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k; omega) hpow
      exact cubeGeom_infeasible_24_to_54 k (by omega) hk54 (cubeGeom_sound (by omega) ha_gt hw)
    · exact cube_excluded_ge_55 hLit hblk rfl (by omega) ha_gt hpow

/-- **ZERO-COMPUTE-CERT `(H3)` (Fourth Powers, `h3_fourth_powers_from_literature`)**:
Depends ONLY on `AtomicLiteratureHyp` — ZERO compute certificates! -/
theorem h3_fourth_powers_from_literature (hLit : AtomicLiteratureHyp)
    {a b : ℕ} (hblk : IsCompositeBlock a b) (hpow : IsPerfectPower 4 (compositeProd a b)) :
    b - a + 1 ≤ 2184 := by
  by_contra hgt
  push Not at hgt
  let k := b - a + 1
  have hne49 : ¬ (a = 4 ∧ b = 9) := by rintro ⟨rfl, rfl⟩; omega
  have ha_gt : k ^ 4 < a := h1_large_start_from_atomic hLit (by decide) hblk hne49 hpow
  exact fourth_excluded_ge_2185 hLit hblk rfl (by omega) ha_gt hpow

/-- **ZERO-COMPUTE-CERT `(H4)` (Prime Exponents `q ≥ 5`, `h4_primes_from_literature`)**:
Depends ONLY on `AtomicLiteratureHyp` — ZERO compute certificates! -/
theorem h4_primes_from_literature (hLit : AtomicLiteratureHyp)
    {a b q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hblk : IsCompositeBlock a b)
    (hpow : IsPerfectPower q (compositeProd a b)) :
    9 ≤ b - a + 1 ∧ b - a + 1 ≤ 318 ∧ q ≤ 109 := by
  let k := b - a + 1
  have hne49 : ¬ (a = 4 ∧ b = 9) := by
    rintro ⟨rfl, rfl⟩
    rw [compositeProd_4_9] at hpow
    exact not_isPerfectPower_1728_ge_4 (by omega) hpow
  have ha_gt : k ^ q < a := h1_large_start_from_atomic hLit (by omega) hblk hne49 hpow
  have hk6 : 6 ≤ k := by
    by_contra hlt; exact no_composite_power_span_le_5 hLit (by omega) hblk (by omega) hpow
  have hk318 : k ≤ 318 := by
    by_contra hgt; push Not at hgt
    exact odd_ge5_excluded_ge_319 hLit hq5 (hq.odd_of_ne_two (by omega)) hblk rfl (by omega) ha_gt hpow
  have hk9 : 9 ≤ k := by
    by_contra hk8
    push Not at hk8
    by_cases hk7 : 7 ≤ k
    · have hq109 : q ≤ 109 := h4_exponent_le_109_of_span_7_to_318 hblk rfl hk7 hk318 (by omega) ha_gt hpow
      exact theorem4_unconditional hblk rfl (Or.inr ⟨hq, hq5, hq109, by omega, hk318⟩) ha_gt hpow
    · have hk_eq6 : k = 6 := by omega
      by_cases hq109 : q ≤ 109
      · exact theorem4_unconditional hblk rfl (Or.inr ⟨hq, hq5, hq109, by omega, hk318⟩) ha_gt hpow
      · have hab : a < b := hblk.2.2
        have ha4 : 4 ≤ a := hblk.1.four_le
        let T := (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime
        have hT_le2 : T.card ≤ 2 := by
          have hodd : ∀ x ∈ T, x % 2 = 1 := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxI, hxp⟩
            have hx5 : 5 ≤ x := by have := (Finset.mem_Icc.mp hxI).1; omega
            have hne2 : x ≠ 2 := by omega
            have h2 := hxp.eq_two_or_odd.resolve_left hne2
            exact h2
          by_cases ha_even : a % 2 = 0
          · have hsub : T ⊆ {a + 1, a + 3} := by
              intro x hx
              have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
              have hxo := hodd x hx
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            exact le_trans (Finset.card_le_card hsub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
          · have hsub : T ⊆ {a + 2, a + 4} := by
              intro x hx
              have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
              have hxo := hodd x hx
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            exact le_trans (Finset.card_le_card hsub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
        have hprod_eq : compositeProd a b = ∏ x ∈ Finset.Icc a b \ T, x := by
          unfold compositeProd; congr 1; ext x
          simp only [T, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, IsComposite]
          constructor
          · rintro ⟨⟨h1, h2⟩, _, hnp⟩; exact ⟨⟨h1, h2⟩, fun h => hnp h.2⟩
          · rintro ⟨⟨h1, h2⟩, hnot⟩
            refine ⟨⟨h1, h2⟩, by omega, fun hp => ?_⟩
            by_cases hxa : x = a
            · exact hblk.1.2 (hxa ▸ hp)
            · by_cases hxb : x = b
              · exact hblk.2.1.2 (hxb ▸ hp)
              · exact hnot ⟨⟨by omega, by omega⟩, hp⟩
        rw [hprod_eq] at hpow
        interval_cases hTc : T.card
        · rw [Finset.card_eq_zero.mp hTc, Finset.sdiff_empty, show b = a + 6 - 1 by omega] at hpow
          exact hLit.erdos_selfridge_1975 a 6 q (by omega) (by decide) (by omega) hpow
        · rcases Finset.card_eq_one.mp hTc with ⟨d, hd_eq⟩
          have hd_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hd_eq ▸ Finset.mem_singleton_self d)).1
          rw [hd_eq, Finset.sdiff_singleton_eq_erase, show b = a + 6 - 1 by omega] at hpow
          have hss := hLit.saradha_shorey_one_omitted a 6 d q (by omega) (by decide)
            (by omega) (by omega) (by omega) hpow
          rcases hss with h144 | h518400 | h8
          · rw [h144] at hpow
            exact not_isPerfectPower_of_prime_pow_not_dvd (p := 3) Nat.prime_three (by decide)
              (fun h => (by decide : ¬ (27 : ℕ) ∣ 144) (dvd_trans (Nat.pow_dvd_pow 3 (by omega : 3 ≤ q)) h)) hpow
          · rw [h518400] at hpow
            exact not_isPerfectPower_of_prime_pow_not_dvd (p := 5) (by decide) (by decide)
              (fun h => (by decide : ¬ (125 : ℕ) ∣ 518400) (dvd_trans (Nat.pow_dvd_pow 5 (by omega : 3 ≤ q)) h)) hpow
          · rw [h8] at hpow
            exact not_isPerfectPower_of_prime_pow_not_dvd (p := 2) Nat.prime_two (by decide)
              (fun h => (by decide : ¬ (16 : ℕ) ∣ 8) (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 4 ≤ q)) h)) hpow
        · rcases Finset.card_eq_two.mp hTc with ⟨d1, d2, hne, hd_eq⟩
          have hd1_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hd_eq ▸ Finset.mem_insert_self d1 {d2})).1
          have hd2_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hd_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d2))).1
          have hsdiff_eq : Finset.Icc a b \ T = ((Finset.Icc a (a + 6 - 1)).erase (min d1 d2)).erase (max d1 d2) := by
            rw [hd_eq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_erase, Finset.mem_Icc]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [min_eq_left hlt.le, max_eq_right hlt.le]; omega
            · rw [min_eq_right hgt.le, max_eq_left hgt.le]; omega
          rw [hsdiff_eq] at hpow
          have hq3 := hLit.saradha_shorey_2008_cor2 a 6 (min d1 d2) (max d1 d2) q
            (by omega) (by decide) (by omega) (by omega) (by omega) hq (by omega) hpow
          omega
  have hq109 : q ≤ 109 := h4_exponent_le_109_of_span_7_to_318 hblk rfl (by omega) hk318 (by omega) ha_gt hpow
  exact ⟨hk9, hk318, hq109⟩

/-- **ZERO-COMPUTE-CERT `Phase45BaseHyp` (`phase45BaseHyp_of_literature`)**:
Derives ALL FIVE fields of `Phase45BaseHyp` inside Lean 4's pure kernel from **ONLY**
`AtomicLiteratureHyp` (the 7 atomic published textbook theorems) — **ZERO external compute
certificates, ZERO unformalized original proof glue!** -/
theorem phase45BaseHyp_of_literature (hLit : AtomicLiteratureHyp) : Phase45BaseHyp where
  phase4_lower_bound_R := fun _ _ _ hl hblk hne hpow =>
    h1_large_start_from_atomic hLit hl hblk hne hpow
  phase5_thm1_cubes := fun _ _ hblk hpow =>
    h2_cubes_from_literature hLit hblk hpow
  phase5_thm2_span_four := fun _ _ hblk hpow =>
    h3_fourth_powers_from_literature hLit hblk hpow
  phase5_thm2_3_primes := fun _ _ _ hq hq5 hblk hpow =>
    h4_primes_from_literature hLit hq hq5 hblk hpow
  span4_no_fourth_power := fun a hblk =>
    h5_span4_no_fourth_power hLit a hblk

/-- **ZERO-COMPUTE-CERT Headline Theorem 1 (`theorem1_unique_composite_power_from_literature`)**:
For EVERY `l ≥ 3` and EVERY composite block `(a, b)`, `compositeProd a b` is a perfect `l`-th power
if and only if `a = 4 ∧ b = 9 ∧ l = 3` — depending **SOLELY** on the 7 published textbook theorems
in `AtomicLiteratureHyp`, with **ZERO external compute certificates** and **ZERO unformalized
original proof glue** (`0 sorry`, `0 native_decide`, standard 3 axioms only)! -/
theorem theorem1_unique_composite_power_from_literature (hLit : AtomicLiteratureHyp)
    {a b l : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 :=
  theorem5_unique_composite_power_from_phase45 (phase45BaseHyp_of_literature hLit) hl hblk

/-- **ZERO-COMPUTE-CERT Interval Form of Theorem 1 (`theorem1_interval_endpoints_from_literature`)**:
Interval endpoint form (combining Corollary 4 and Proposition 7) for `2 ≤ u ≤ v` with at least two
composites in `[u, v]` — depending **SOLELY** on `AtomicLiteratureHyp` (ZERO external compute
certificates, ZERO unformalized original proof glue)! -/
theorem theorem1_interval_endpoints_from_literature (hLit : AtomicLiteratureHyp)
    {u v l : ℕ} (hu2 : 2 ≤ u) (huv : u ≤ v) (hcard : 2 ≤ (compositesFinset u v).card) :
    IsPerfectPower l (compositeProd u v) ∧ 3 ≤ l ↔
      (u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 9 ∧ l = 3 :=
  theorem5_interval_endpoints_from_phase45 (phase45BaseHyp_of_literature hLit) hu2 huv hcard

end ConsecutiveComposites
