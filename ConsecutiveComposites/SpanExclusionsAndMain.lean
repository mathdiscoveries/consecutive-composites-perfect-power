module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ConsecutiveComposites.LemmaP

/-!
# Corollary P1, Lemma C4, Short Spans, Lemma X, Theorem G, `Track6ACertHyp` version of Corollary 6, & Main classification reduction

Formalizes in Lean 4 + Mathlib (`namespace ConsecutiveComposites`, zero `sorry`, zero `native_decide`):
1. **Rough-Deleted Power Windows (`IsRoughDeletedPowerWindow`)** & unconditional bridge from
   `IsCompositeBlock` (`compositeBlock_to_roughDeletedWindow`), covering both consecutive composites
   and **Theorem G** (companion paper, Theorem 5).
2. **Unconditional Periodic `Dmax` Hierarchy (`dmax210Ub`, `dmax210_le_dmax210Ub`)** and exact small
   `dmax210` bounds via fast stack-shallow kernel evaluation.
3. **Corollary P1 (`corP1_part_a_le_nu`, `corP1_part_b_d2_le_nu`, `corP1_excludes_span_prime`,
   100% UNCONDITIONAL)** (companion paper, Section 3), concrete hand witnesses `(5, 30)` and `(4, 124)`,
   AND full pure-kernel discharge of:
   - ALL `27` primes `5 ≤ q ≤ 109` on ALL spans `26 ≤ k ≤ 318` (`corP1_excludes_all_primes_26_to_318`);
   - Exponent `l = 4` on ALL spans `86 ≤ k ≤ 1307` (`corP1_excludes_four_86_to_1307`).
4. **Lemma C4 (`lemmaC4_seven_cases`, `lemmaC4_n0_quadratic_le_one`, `lemmaC4_cap4_bound`,
   `lemmaC4_inequality_sound`, 100% UNCONDITIONAL)** (companion paper, Section 3), concrete sharp margin-1
   witness `k = 124` (`V_4(124) = 55`), AND full pure-kernel discharge of:
   - Exponent `l = 4` on ALL spans `1308 ≤ k ≤ 2184` (`corC4_excludes_four_1308_to_2184`).
5. **Unconditional Short-Span Exclusions (`no_composite_power_span_2`,
   `no_composite_even_power_span_3`, `no_rough_deleted_power_span_5`)**, **Lemma X Soundness**
   (`LemmaXLocallyFeasible`, `lemmaX_sound_for_rough_deleted`), **Theorem G**
   (`theoremG_deleted_coprime_transfer`), **`Track6ACertHyp` version of Corollary 6** (`theorem4_no_q_power_block`), and
   **Main classification reduction (companion paper, Theorem 3)** (`theorem5_unique_composite_power_all_l_ge_3`,
   `theorem5_biconditional_all_blocks`, `theorem5_interval_form`, `theorem5_interval_endpoints`).
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Rough-Deleted Power Windows & Bridge from `IsCompositeBlock` -/

/-- A window `[m, m + k - 1]` with interior deleted subset `T ⊆ [m + 1, m + k - 2]` none of whose
elements has a prime factor `< k`, whose remaining members multiply to a perfect `l`-th power
(companion paper, Theorem 5; when `T` is the set of primes inside `[m, m + k - 1]`, this is an
`l`-th power composite block). -/
def IsRoughDeletedPowerWindow (l m k : ℕ) (T : Finset ℕ) : Prop :=
  T ⊆ Finset.Icc (m + 1) (m + k - 2) ∧
  (∀ t ∈ T, ∀ p, Nat.Prime p → p < k → ¬ (p ∣ t)) ∧
  IsPerfectPower l (∏ x ∈ Finset.Icc m (m + k - 1) \ T, x)

/-- Whenever `a < b` is a composite block of span `k = b - a + 1` with `k ≤ a + 1` (in particular
whenever `a > k ^ l`), its interior primes `T = (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime`
form a `< k`-rough deleted window with identical product `compositeProd a b`. -/
theorem compositeBlock_to_roughDeletedWindow {l a b k : ℕ}
    (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1)
    (hk_le : k ≤ a + 1)
    (hpow : IsPerfectPower l (compositeProd a b)) :
    IsRoughDeletedPowerWindow l a k ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime) := by
  have ha4 : 4 ≤ a := hblk.1.four_le
  have hab : a < b := hblk.2.2
  have hak1 : a + k - 1 = b := by omega
  have hak2 : a + k - 2 = b - 1 := by omega
  let T := (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [hak2]
    exact (Finset.mem_filter.mp ht).1
  · intro t ht p hp hpk hpt
    rcases Finset.mem_filter.mp ht with ⟨ht_icc, ht_prime⟩
    rw [Finset.mem_Icc] at ht_icc
    rcases ht_prime.eq_one_or_self_of_dvd p hpt with rfl | rfl
    · exact absurd hp.two_le (by omega)
    · omega
  · have hset_eq : (Finset.Icc a b).filter IsComposite = Finset.Icc a (a + k - 1) \ T := by
      rw [hak1]
      ext x
      simp only [T, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, IsComposite]
      constructor
      · rintro ⟨⟨hxa, hxb⟩, _, hnp⟩
        exact ⟨⟨hxa, hxb⟩, fun h => hnp h.2⟩
      · rintro ⟨⟨hxa, hxb⟩, hnotT⟩
        refine ⟨⟨hxa, hxb⟩, by omega, ?_⟩
        intro hpx
        by_cases hx_end : x = a ∨ x = b
        · rcases hx_end with rfl | rfl
          · exact hblk.1.2 hpx
          · exact hblk.2.1.2 hpx
        · exact hnotT ⟨⟨by omega, by omega⟩, hpx⟩
    unfold compositeProd at hpow
    rwa [← hset_eq]

theorem roughDeleted_rough_dvd {l m k : ℕ} {T : Finset ℕ}
    (hm1 : 1 ≤ m) (hw : IsRoughDeletedPowerWindow l m k T) :
    ∀ x ∈ Finset.Icc m (m + k - 1) \ T, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p := by
  apply rough_prime_dvd_factorization_of_prod_power
  · intro x hx
    exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  · intro x hx
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1
    omega
  · exact hw.2.2

theorem roughDeleted_card_members {m k : ℕ} {T : Finset ℕ}
    (hk2 : 2 ≤ k) (hT : T ⊆ Finset.Icc (m + 1) (m + k - 2)) :
    (Finset.Icc m (m + k - 1) \ T).card = k - T.card := by
  have hsub : T ⊆ Finset.Icc m (m + k - 1) := by
    intro t ht
    have h := Finset.mem_Icc.mp (hT ht)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc]
  have : m + k - 1 + 1 - m = k := by omega
  rw [this]

theorem roughDeleted_le_dmax210 {l m k : ℕ} {T : Finset ℕ}
    (hk8 : 8 ≤ k) (hw : IsRoughDeletedPowerWindow l m k T) :
    T.card ≤ dmax210 k := by
  apply lemmaD_rough_deleted_le_dmaxMod (by decide : 0 < 210)
  · intro t ht; exact Finset.mem_Icc.mp (hw.1 ht)
  · intro t ht
    have hcop_p : ∀ q : ℕ, q < 8 → Nat.Prime q → Nat.Coprime t q := by
      intro q hq8 hqp
      exact (hqp.coprime_iff_not_dvd.mpr (hw.2.1 t ht q hqp (by omega))).symm
    have h210 : (210 : ℕ) = 2 * 3 * 5 * 7 := by decide
    rw [h210]
    exact (((hcop_p 2 (by omega) Nat.prime_two).mul_right
      (hcop_p 3 (by omega) Nat.prime_three)).mul_right
      (hcop_p 5 (by omega) (by decide))).mul_right
      (hcop_p 7 (by omega) (by decide))

theorem roughDeleted_le_dmax30030 {l m k : ℕ} {T : Finset ℕ}
    (hk14 : 14 ≤ k) (hw : IsRoughDeletedPowerWindow l m k T) :
    T.card ≤ dmax30030 k := by
  apply lemmaD_rough_deleted_le_dmaxMod (by decide : 0 < 30030)
  · intro t ht; exact Finset.mem_Icc.mp (hw.1 ht)
  · intro t ht
    have hcop_p : ∀ q : ℕ, q < 14 → Nat.Prime q → Nat.Coprime t q := by
      intro q hq14 hqp
      exact (hqp.coprime_iff_not_dvd.mpr (hw.2.1 t ht q hqp (by omega))).symm
    have h30030 : (30030 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 := by decide
    rw [h30030]
    exact (((((hcop_p 2 (by omega) Nat.prime_two).mul_right
      (hcop_p 3 (by omega) Nat.prime_three)).mul_right
      (hcop_p 5 (by omega) (by decide))).mul_right
      (hcop_p 7 (by omega) (by decide))).mul_right
      (hcop_p 11 (by omega) (by decide))).mul_right
      (hcop_p 13 (by omega) (by decide))

/-! ## 2. Periodic `Dmax` Hierarchy (`210 → 30 → 2`) & Exact Small `dmax210` Bounds -/

def isCop210 (n : ℕ) : Bool :=
  !fastZero (n % 2) && !fastZero (n % 3) && !fastZero (n % 5) && !fastZero (n % 7)

def isCop30 (n : ℕ) : Bool :=
  !fastZero (n % 2) && !fastZero (n % 3) && !fastZero (n % 5)

theorem isCop210_iff {n : ℕ} : isCop210 n = true ↔ Nat.Coprime n 210 := by
  unfold isCop210
  simp only [Bool.and_eq_true, Bool.not_eq_true', fastZero_eq_false_iff, ne_eq]
  have h210 : (210 : ℕ) = 2 * 3 * 5 * 7 := by decide
  rw [h210]
  simp only [Nat.coprime_mul_iff_right]
  have hp : ∀ p : ℕ, Nat.Prime p → (Nat.Coprime n p ↔ n % p ≠ 0) := by
    intro p hp
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [hp 2 Nat.prime_two, hp 3 Nat.prime_three, hp 5 (by decide), hp 7 (by decide)]

theorem isCop30_iff {n : ℕ} : isCop30 n = true ↔ Nat.Coprime n 30 := by
  unfold isCop30
  simp only [Bool.and_eq_true, Bool.not_eq_true', fastZero_eq_false_iff, ne_eq]
  have h30 : (30 : ℕ) = 2 * 3 * 5 := by decide
  rw [h30]
  simp only [Nat.coprime_mul_iff_right]
  have hp : ∀ p : ℕ, Nat.Prime p → (Nat.Coprime n p ↔ n % p ≠ 0) := by
    intro p hp
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [hp 2 Nat.prime_two, hp 3 Nat.prime_three, hp 5 (by decide)]

/-- Any window of length `per` has the same count of elements satisfying a `per`-periodic predicate
as `[0, per)`. -/
private theorem card_periodic_shift {per : ℕ} (hper : 0 < per) (P : ℕ → Prop) [DecidablePred P]
    (hperiodic : ∀ x, P (x + per) ↔ P x) (s : ℕ) :
    ((Finset.range per).filter (fun i => P (s + i))).card = ((Finset.range per).filter P).card := by
  have hmod : ∀ x, P x ↔ P (x % per) := by
    intro x
    have hdiv := Nat.div_add_mod x per
    rw [mul_comm] at hdiv
    conv_lhs => rw [← hdiv]
    generalize x / per = q
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep_add : (q + 1) * per + x % per = (q * per + x % per) + per := by ring
      rw [hstep_add, hperiodic]
      exact ih
  refine Finset.card_bij (fun i _ => (s + i) % per) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨Nat.mod_lt _ hper, (hmod (s + i)).mp hi.2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    have h1 := Nat.div_add_mod (s + i₁) per
    have h2 := Nat.div_add_mod (s + i₂) per
    by_cases hq : (s + i₁) / per = (s + i₂) / per
    · rw [hq, heq] at h1
      omega
    · rcases lt_or_gt_of_ne hq with hlt | hgt
      · have : per * ((s + i₁) / per + 1) ≤ per * ((s + i₂) / per) :=
          Nat.mul_le_mul_left per hlt
        rw [mul_add, mul_one] at this
        omega
      · have : per * ((s + i₂) / per + 1) ≤ per * ((s + i₁) / per) :=
          Nat.mul_le_mul_left per hgt
        rw [mul_add, mul_one] at this
        omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    let i := (r + per - s % per) % per
    have hi_lt : i < per := Nat.mod_lt _ hper
    have hs_mod : (s + i) % per = r := by
      have hs_lt : s % per < per := Nat.mod_lt s hper
      have hadd : (s % per + (r + per - s % per)) % per = r := by
        have heq : s % per + (r + per - s % per) = r + per := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]
      calc
        (s + i) % per = (s % per + i % per) % per := Nat.add_mod s i per
        _ = (s % per + (r + per - s % per) % per) % per := by simp [i]
        _ = (s % per + (r + per - s % per)) % per := by simp [Nat.add_mod]
        _ = r := hadd
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt,
      (hmod (s + i)).mpr (hs_mod.symm ▸ hr.2)⟩, hs_mod⟩

/-- Quotient-and-remainder splitting of a `per`-periodic window count. -/
private theorem card_periodic_div_mod {per : ℕ} (hper : 0 < per) (P : ℕ → Prop) [DecidablePred P]
    (hperiodic : ∀ x, P (x + per) ↔ P x) (s w : ℕ) :
    ((Finset.range w).filter (fun i => P (s + i))).card =
      (w / per) * ((Finset.range per).filter P).card +
      ((Finset.range (w % per)).filter (fun i => P (s + per * (w / per) + i))).card := by
  have hw_eq : w = per * (w / per) + w % per := (Nat.div_add_mod w per).symm
  conv_lhs => rw [hw_eq]
  generalize w / per = q
  generalize w % per = rem
  induction q generalizing s with
  | zero => simp
  | succ q ih =>
    have hsplit : per * (q + 1) + rem = per + (per * q + rem) := by ring
    have hrange_split : Finset.range (per + (per * q + rem)) =
        Finset.range per ∪ (Finset.range (per * q + rem)).image (per + ·) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        by_cases hlt : x < per
        · exact Or.inl hlt
        · exact Or.inr ⟨x - per, by omega, by omega⟩
      · rintro (hlt | ⟨j, hj, rfl⟩) <;> omega
    have hdisj_r : Disjoint (Finset.range per)
        ((Finset.range (per * q + rem)).image (per + ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
      omega
    rw [hsplit, hrange_split, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_r)]
    have hfirst : ((Finset.range per).filter (fun i => P (s + i))).card =
        ((Finset.range per).filter P).card := card_periodic_shift hper P hperiodic s
    have hsecond :
        (((Finset.range (per * q + rem)).image (per + ·)).filter (fun i => P (s + i))).card =
        ((Finset.range (per * q + rem)).filter (fun j => P ((s + per) + j))).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (add_right_injective per)]
      congr 1
      ext j
      simp [add_assoc]
    rw [hfirst, hsecond, ih (s + per)]
    have haddr : s + per + per * q = s + per * (q + 1) := by ring
    rw [haddr]
    ring

private theorem phi210_fast :
    sumRangeFuel 8 0 210 (fun x => if isCop210 x then 1 else 0) = 48 := by decide

private theorem phi30_fast :
    sumRangeFuel 5 0 30 (fun x => if isCop30 x then 1 else 0) = 8 := by decide

private theorem card_cop210_period :
    ((Finset.range 210).filter (Nat.Coprime · 210)).card = 48 := by
  have h := phi210_fast
  rw [sumRangeFuel_eq_sum_range _ 8 0 210 (by decide)] at h
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← h]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [zero_add]
  by_cases hc : Nat.Coprime x 210
  · rw [isCop210_iff.mpr hc]; simp [hc]
  · have hf : isCop210 x = false := Bool.eq_false_iff.mpr (fun ht => hc (isCop210_iff.mp ht))
    rw [hf]; simp [hc]

private theorem card_cop30_period :
    ((Finset.range 30).filter (Nat.Coprime · 30)).card = 8 := by
  have h := phi30_fast
  rw [sumRangeFuel_eq_sum_range _ 5 0 30 (by decide)] at h
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← h]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [zero_add]
  by_cases hc : Nat.Coprime x 30
  · rw [isCop30_iff.mpr hc]; simp [hc]
  · have hf : isCop30 x = false := Bool.eq_false_iff.mpr (fun ht => hc (isCop30_iff.mp ht))
    rw [hf]; simp [hc]

/-- Fast `O(1)` 3-level (`210 → 30 → 2`) closed-form upper bound on `dmax210 k`. -/
def dmax210Ub (k : ℕ) : ℕ :=
  let w := k - 2
  (w / 210) * 48 + ((w % 210) / 30) * 8 + ((w % 30) + 1) / 2

/-- **100% Unconditional Closed-Form Bound `dmax210 k ≤ dmax210Ub k`** for all `k : ℕ`. -/
theorem dmax210_le_dmax210Ub (k : ℕ) : dmax210 k ≤ dmax210Ub k := by
  unfold dmax210 dmaxMod dmax210Ub
  dsimp only
  apply Finset.sup_le
  intro r _
  let w := k - 2
  have hper210 : ∀ x, Nat.Coprime (x + 210) 210 ↔ Nat.Coprime x 210 := by
    intro x
    rw [Nat.coprime_comm, Nat.coprime_add_self_right, Nat.coprime_comm]
  rw [card_periodic_div_mod (by decide : 0 < 210) (Nat.Coprime · 210) hper210 r w,
      card_cop210_period]
  have hsub30 :
      ((Finset.range (w % 210)).filter (fun i => Nat.Coprime (r + 210 * (w / 210) + i) 210)).card ≤
      ((Finset.range (w % 210)).filter (fun i => Nat.Coprime (r + 210 * (w / 210) + i) 30)).card := by
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have h210 : (210 : ℕ) = 30 * 7 := by decide
    rw [h210] at hi
    exact (Nat.coprime_mul_iff_right.mp hi.2).1
  have hper30 : ∀ x, Nat.Coprime (x + 30) 30 ↔ Nat.Coprime x 30 := by
    intro x
    rw [Nat.coprime_comm, Nat.coprime_add_self_right, Nat.coprime_comm]
  rw [card_periodic_div_mod (by decide : 0 < 30) (Nat.Coprime · 30) hper30
        (r + 210 * (w / 210)) (w % 210),
      card_cop30_period] at hsub30
  have hmod30 : w % 210 % 30 = w % 30 := by
    have : 210 = 30 * 7 := by decide
    omega
  rw [hmod30] at hsub30
  let s₂ := r + 210 * (w / 210) + 30 * (w % 210 / 30)
  have hsub2 :
      ((Finset.range (w % 30)).filter (fun i => Nat.Coprime (s₂ + i) 30)).card ≤
      ((w % 30) + 1) / 2 := by
    have hodd :
        ((Finset.range (w % 30)).filter (fun i => Nat.Coprime (s₂ + i) 30)).card ≤
        ((Finset.range (w % 30)).filter (fun i => (s₂ + i) % 2 = 1)).card := by
      apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have h30 : (30 : ℕ) = 2 * 15 := by decide
      rw [h30] at hi
      have hc2 := (Nat.coprime_mul_iff_right.mp hi.2).1
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero] at hc2
      omega
    have hper2 : ∀ x, (x + 2) % 2 = 1 ↔ x % 2 = 1 := fun x => by omega
    have hphi2 : ((Finset.range 2).filter (fun x => x % 2 = 1)).card = 1 := by decide
    rw [card_periodic_div_mod (by decide : 0 < 2) (fun x => x % 2 = 1) hper2 s₂ (w % 30),
        hphi2] at hodd
    have hrem2 :
        ((Finset.range (w % 30 % 2)).filter (fun i => (s₂ + 2 * (w % 30 / 2) + i) % 2 = 1)).card ≤
        w % 30 % 2 := by
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    omega
  dsimp only [w, s₂] at hsub30 hsub2 ⊢
  omega

/-- Fast exact `dmax210 k ≤ bound` verifier for small `k ≤ 66`. -/
def checkDmax210Le (k bound : ℕ) : Bool :=
  allRangeFuel 8 0 210 (fun r =>
    fastLe (sumRangeFuel 6 r (k - 2) (fun x => if isCop210 x then 1 else 0)) bound)

theorem dmax210_le_of_check {k bound : ℕ} (hk : k ≤ 66) (h : checkDmax210Le k bound = true) :
    dmax210 k ≤ bound := by
  unfold dmax210 dmaxMod
  apply Finset.sup_le
  intro r hr
  rw [Finset.mem_range] at hr
  have hr_ok := allRangeFuel_sound _ 8 0 210 h r hr
  simp only [zero_add, fastLe_iff] at hr_ok
  rw [sumRangeFuel_eq_sum_range _ 6 r (k - 2) (by omega)] at hr_ok
  refine le_trans ?_ hr_ok
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_le_sum (fun i _ => ?_)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (isCop210_iff.mpr h1) h2
  · exact Nat.zero_le 1
  · exact le_rfl

private theorem checkDmax210_small_true :
    (checkDmax210Le 30 8 && checkDmax210Le 31 8 && checkDmax210Le 32 8 &&
     checkDmax210Le 33 9 && checkDmax210Le 48 12 && checkDmax210Le 49 12) = true := by
  decide

/-! ## 3. Verified Prime Chunks `< 2184` (Stack Depth `≤ 122`) -/

def pChunk0 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113]

def pChunk1 : List ℕ :=
  [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241]

def pChunk2 : List ℕ :=
  [251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
   367]

def pChunk3 : List ℕ :=
  [373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
   487]

def pChunk4 : List ℕ :=
  [491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607]

def pChunk5 : List ℕ :=
  [613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733]

def pChunk6 : List ℕ :=
  [739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853]

def pChunk7 : List ℕ :=
  [857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977]

def pChunk8 : List ℕ :=
  [983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
   1091, 1093, 1097]

def pChunk9 : List ℕ :=
  [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217]

def pChunk10 : List ℕ :=
  [1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319,
   1321, 1327]

def pChunk11 : List ℕ :=
  [1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459]

def pChunk12 : List ℕ :=
  [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571,
   1579, 1583]

def pChunk13 : List ℕ :=
  [1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
   1709]

def pChunk14 : List ℕ :=
  [1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831]

def pChunk15 : List ℕ :=
  [1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951]

def pChunk16 : List ℕ :=
  [1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069]

def pChunk17 : List ℕ :=
  [2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179]

def primeChunks2184 : List (ℕ × List ℕ) :=
  [(2, pChunk0), (124, pChunk1), (246, pChunk2), (368, pChunk3), (490, pChunk4), (612, pChunk5),
   (734, pChunk6), (856, pChunk7), (978, pChunk8), (1100, pChunk9), (1222, pChunk10),
   (1344, pChunk11), (1466, pChunk12), (1588, pChunk13), (1710, pChunk14), (1832, pChunk15),
   (1954, pChunk16), (2076, pChunk17)]

/-- Structural-fuel verifier that `ps` is the exact sorted list of primes in `[lo, lo + rem)`. -/
def verifyPrimeRange (lo : ℕ) : ℕ → List ℕ → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | rem + 1, ps =>
    if isPrimeFast2200 lo then
      match ps with
      | [] => false
      | p :: ps' => fastEq p lo && verifyPrimeRange (lo + 1) rem ps'
    else
      verifyPrimeRange (lo + 1) rem ps

private theorem verifyPrimeRange_eq_filter :
    ∀ (rem lo : ℕ) (ps : List ℕ),
      verifyPrimeRange lo rem ps = true →
      ps = ((List.range rem).map (lo + ·)).filter isPrimeFast2200
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp [verifyPrimeRange] at h
  | rem + 1, lo, ps, h => by
    unfold verifyPrimeRange at h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [add_zero]
    have hmap : ((lo + ·) ∘ Nat.succ) = (lo + 1 + ·) := by
      ext i; dsimp [Function.comp]; omega
    rw [hmap]
    by_cases hp : isPrimeFast2200 lo
    · rw [hp] at h
      simp only [↓reduceIte] at h
      cases ps with
      | nil => simp at h
      | cons p ps' =>
        rw [Bool.and_eq_true, fastEq_iff] at h
        rw [List.filter_cons_of_pos hp, h.1, verifyPrimeRange_eq_filter rem (lo + 1) ps' h.2]
    · rw [Bool.eq_false_iff.mpr hp] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [List.filter_cons_of_neg hp]
      exact verifyPrimeRange_eq_filter rem (lo + 1) ps h

private theorem verifyAllChunks_a :
    (verifyPrimeRange 2    122 pChunk0 &&
     verifyPrimeRange 124  122 pChunk1 &&
     verifyPrimeRange 246  122 pChunk2 &&
     verifyPrimeRange 368  122 pChunk3 &&
     verifyPrimeRange 490  122 pChunk4 &&
     verifyPrimeRange 612  122 pChunk5 &&
     verifyPrimeRange 734  122 pChunk6 &&
     verifyPrimeRange 856  122 pChunk7 &&
     verifyPrimeRange 978  122 pChunk8) = true := by
  decide

private theorem verifyAllChunks_b :
    (verifyPrimeRange 1100 122 pChunk9 &&
     verifyPrimeRange 1222 122 pChunk10 &&
     verifyPrimeRange 1344 122 pChunk11 &&
     verifyPrimeRange 1466 122 pChunk12 &&
     verifyPrimeRange 1588 122 pChunk13 &&
     verifyPrimeRange 1710 122 pChunk14 &&
     verifyPrimeRange 1832 122 pChunk15 &&
     verifyPrimeRange 1954 122 pChunk16 &&
     verifyPrimeRange 2076 108 pChunk17) = true := by
  decide

/-- Sums `f p` over primes `p ∈ ps` with `cut ≤ p < k`, short-circuiting as soon as `p ≥ k`. -/
def sumChunkRange (cut k : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps =>
    if fastLe k p then 0
    else if fastLe cut p then f p + sumChunkRange cut k f ps
    else sumChunkRange cut k f ps

/-- Sums `f p` over all primes `cut ≤ p < k` (`k ≤ 2184`), skipping entire chunks `≥ k` in `O(1)`. -/
def sumPrimesCut (cut k : ℕ) (f : ℕ → ℕ) : List (ℕ × List ℕ) → ℕ
  | [] => 0
  | (cLo, ps) :: cs =>
    if fastLe k cLo then 0
    else sumChunkRange cut k f ps + sumPrimesCut cut k f cs

private theorem sumChunkRange_eq_finset_sum {lo rem cut k : ℕ} (f : ℕ → ℕ)
    (hi2200 : lo + rem ≤ 2200) {ps : List ℕ}
    (hv : verifyPrimeRange lo rem ps = true) :
    sumChunkRange cut k f ps =
      ∑ p ∈ (Finset.Ico lo (lo + rem)).filter (fun p => Nat.Prime p ∧ cut ≤ p ∧ p < k), f p := by
  induction rem generalizing lo ps with
  | zero =>
    have hps := verifyPrimeRange_eq_filter 0 lo ps hv
    subst hps
    simp [sumChunkRange]
  | succ rem ih =>
    unfold verifyPrimeRange at hv
    have hsplit_ico : Finset.Ico lo (lo + (rem + 1)) = insert lo (Finset.Ico (lo + 1) (lo + 1 + rem)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit_ico, Finset.filter_insert]
    have hnotmem : lo ∉ (Finset.Ico (lo + 1) (lo + 1 + rem)).filter
        (fun p => Nat.Prime p ∧ cut ≤ p ∧ p < k) := by
      simp [Finset.mem_Ico]
    by_cases hp : isPrimeFast2200 lo
    · rw [hp] at hv; simp only [↓reduceIte] at hv
      cases ps with
      | nil => simp at hv
      | cons p ps' =>
        rw [Bool.and_eq_true, fastEq_iff] at hv
        rcases hv with ⟨rfl, hv'⟩
        have hp_prime : Nat.Prime p := (isPrimeFast2200_iff (by omega)).mp hp
        unfold sumChunkRange
        by_cases hkp : fastLe k p
        · rw [hkp]; simp only [↓reduceIte]
          have hkle : k ≤ p := fastLe_iff.mp hkp
          have hfalse : ¬ (Nat.Prime p ∧ cut ≤ p ∧ p < k) := by omega
          simp only [hfalse, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_Ico] at hq
          omega
        · rw [Bool.eq_false_iff.mpr hkp]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hp_lt_k : p < k := by have : ¬ k ≤ p := fun h => hkp (fastLe_iff.mpr h); omega
          rw [ih (by omega) hv']
          by_cases hcut : fastLe cut p
          · rw [hcut]; simp only [↓reduceIte]
            have _hcond : Nat.Prime p ∧ cut ≤ p ∧ p < k := ⟨hp_prime, fastLe_iff.mp hcut, hp_lt_k⟩
            split_ifs
            rw [Finset.sum_insert hnotmem]
          · rw [Bool.eq_false_iff.mpr hcut]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hncut : ¬ cut ≤ p := fun h => hcut (fastLe_iff.mpr h)
            have _hcond : ¬ (Nat.Prime p ∧ cut ≤ p ∧ p < k) := fun h => hncut h.2.1
            split_ifs
            rfl
    · rw [Bool.eq_false_iff.mpr hp] at hv
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      have hnp : ¬ Nat.Prime lo := fun h => hp ((isPrimeFast2200_iff (by omega)).mpr h)
      have _hcond : ¬ (Nat.Prime lo ∧ cut ≤ lo ∧ lo < k) := fun h => hnp h.1
      split_ifs
      exact ih (by omega) hv

private theorem sumChunkRange_zero_of_le {lo rem cut k : ℕ} (f : ℕ → ℕ) (hkle : k ≤ lo) :
    ∑ p ∈ (Finset.Ico lo (lo + rem)).filter (fun p => Nat.Prime p ∧ cut ≤ p ∧ p < k), f p = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ico] at hp
  omega

/-- Exact soundness of `sumPrimesCut`: for every `k ≤ 2184`, `sumPrimesCut cut k f primeChunks2184`
equals `∑ p ∈ primesBelowFinset k \ primesBelowFinset cut, f p`. -/
theorem sumPrimesCut_eq_sum_sdiff {cut k : ℕ} (hk : k ≤ 2184) (f : ℕ → ℕ) :
    sumPrimesCut cut k f primeChunks2184 =
      ∑ p ∈ primesBelowFinset k \ primesBelowFinset cut, f p := by
  have halla := verifyAllChunks_a
  have hallb := verifyAllChunks_b
  simp only [Bool.and_eq_true] at halla hallb
  rcases halla with ⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩
  rcases hallb with ⟨⟨⟨⟨⟨⟨⟨⟨hc9, hc10⟩, hc11⟩, hc12⟩, hc13⟩, hc14⟩, hc15⟩, hc16⟩, hc17⟩
  let P := fun p : ℕ => Nat.Prime p ∧ cut ≤ p ∧ p < k
  have hstep : ∀ (cLo rem : ℕ) (ps : List ℕ) (rest : List (ℕ × List ℕ)),
      cLo + rem ≤ 2184 →
      verifyPrimeRange cLo rem ps = true →
      sumPrimesCut cut k f rest = ∑ p ∈ (Finset.Ico (cLo + rem) 2184).filter P, f p →
      sumPrimesCut cut k f ((cLo, ps) :: rest) = ∑ p ∈ (Finset.Ico cLo 2184).filter P, f p := by
    intro cLo rem ps rest h2184 hv hrest
    unfold sumPrimesCut
    have hunion : Finset.Ico cLo 2184 = Finset.Ico cLo (cLo + rem) ∪ Finset.Ico (cLo + rem) 2184 :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right cLo rem) h2184).symm
    have hdisj : Disjoint ((Finset.Ico cLo (cLo + rem)).filter P)
        ((Finset.Ico (cLo + rem) 2184).filter P) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      omega
    rw [hunion, Finset.filter_union, Finset.sum_union hdisj]
    by_cases hkc : fastLe k cLo
    · rw [hkc]; simp only [↓reduceIte]
      have hkle : k ≤ cLo := fastLe_iff.mp hkc
      have hz1 : ∑ p ∈ (Finset.Ico cLo (cLo + rem)).filter P, f p = 0 :=
        sumChunkRange_zero_of_le f hkle
      have hz2 : ∑ p ∈ (Finset.Ico (cLo + rem) 2184).filter P, f p = 0 := by
        apply Finset.sum_eq_zero
        intro p hp; simp only [Finset.mem_filter, Finset.mem_Ico, P] at hp; omega
      rw [hz1, hz2]
    · rw [Bool.eq_false_iff.mpr hkc]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sumChunkRange_eq_finset_sum f (by omega) hv, hrest]
  have hnil : sumPrimesCut cut k f [] = ∑ p ∈ (Finset.Ico 2184 2184).filter P, f p := by
    simp [sumPrimesCut]
  have s17 := hstep 2076 108 pChunk17 [] (by omega) hc17 hnil
  have s16 := hstep 1954 122 pChunk16 _ (by omega) hc16 s17
  have s15 := hstep 1832 122 pChunk15 _ (by omega) hc15 s16
  have s14 := hstep 1710 122 pChunk14 _ (by omega) hc14 s15
  have s13 := hstep 1588 122 pChunk13 _ (by omega) hc13 s14
  have s12 := hstep 1466 122 pChunk12 _ (by omega) hc12 s13
  have s11 := hstep 1344 122 pChunk11 _ (by omega) hc11 s12
  have s10 := hstep 1222 122 pChunk10 _ (by omega) hc10 s11
  have s9  := hstep 1100 122 pChunk9  _ (by omega) hc9  s10
  have s8  := hstep 978  122 pChunk8  _ (by omega) hc8  s9
  have s7  := hstep 856  122 pChunk7  _ (by omega) hc7  s8
  have s6  := hstep 734  122 pChunk6  _ (by omega) hc6  s7
  have s5  := hstep 612  122 pChunk5  _ (by omega) hc5  s6
  have s4  := hstep 490  122 pChunk4  _ (by omega) hc4  s5
  have s3  := hstep 368  122 pChunk3  _ (by omega) hc3  s4
  have s2  := hstep 246  122 pChunk2  _ (by omega) hc2  s3
  have s1  := hstep 124  122 pChunk1  _ (by omega) hc1  s2
  have s0  := hstep 2    122 pChunk0  _ (by omega) hc0  s1
  unfold primeChunks2184
  rw [s0]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, mem_primesBelowFinset, P]
  constructor
  · rintro ⟨_, hp, hcut, hpk⟩
    exact ⟨⟨hpk, hp⟩, fun h => not_lt_of_ge hcut h.1⟩
  · rintro ⟨⟨hpk, hp⟩, hnot⟩
    have hcut : cut ≤ p := by by_contra hlt; exact hnot ⟨by omega, hp⟩
    exact ⟨⟨hp.two_le, by omega⟩, hp, hcut, hpk⟩

/-! ## 4. Corollary P1 Soundness (companion paper, Section 3) & Complete Kernel Grid Proofs -/

private theorem div_sub_div_bounds {m k d : ℕ} (hd : 0 < d) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    k / d ≤ (m + k - 1) / d - (m - 1) / d ∧
    (m + k - 1) / d - (m - 1) / d ≤ (k + d - 1) / d := by
  let q := (m - 1) / d
  let r := (m - 1) % d
  have hdiv : d * q + r = m - 1 := Nat.div_add_mod (m - 1) d
  have hr_lt : r < d := Nat.mod_lt (m - 1) hd
  have hmk : m + k - 1 = (r + k) + q * d := by
    have : d * q = q * d := mul_comm d q
    omega
  have hquot : (m + k - 1) / d = q + (r + k) / d := by
    rw [hmk, Nat.add_mul_div_right _ _ hd]
    omega
  have hlo : k / d ≤ (r + k) / d := Nat.div_le_div_right (by omega)
  have hhi : (r + k) / d ≤ (k + d - 1) / d := Nat.div_le_div_right (by omega)
  change k / d ≤ (m + k - 1) / d - q ∧ (m + k - 1) / d - q ≤ (k + d - 1) / d
  rw [hquot, Nat.add_sub_cancel_left]
  exact ⟨hlo, hhi⟩

private theorem div_sub_div_le_cap {m k p : ℕ} (hp : 0 < p) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (m + k - 1) / p - (m - 1) / p ≤ (k - 1) / p + 1 := by
  have hb := (div_sub_div_bounds hp hm hk).2
  have heq : (k + p - 1) / p = (k - 1) / p + 1 := by
    have : k + p - 1 = (k - 1) + 1 * p := by omega
    rw [this, Nat.add_mul_div_right _ _ hp]
  omega

/-- **Corollary P1 Part (a) (`corP1_part_a_le_nu`, 100% UNCONDITIONAL, the companion paper (a))**:
For any rough-deleted `l`-th power window `[m, m + k - 1]` with `l ≥ 3, k ≥ 2, m > k ^ l` and
cutoff `cut : ℕ` (`S = primesBelowFinset cut`, `O = primesBelowFinset k \ S`),
`k - T.card - ∑_{p ∈ O} (⌊(k - 1) / p⌋ + 1) ≤ nu l S.card`. -/
theorem corP1_part_a_le_nu {l m k cut : ℕ} {T : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hw : IsRoughDeletedPowerWindow l m k T) :
    k - T.card - ∑ p ∈ primesBelowFinset k \ primesBelowFinset cut, ((k - 1) / p + 1) ≤
      nu l (primesBelowFinset cut).card := by
  have hm1 : 1 ≤ m := by have := pow_pos (by omega : 0 < k) l; omega
  let M := Finset.Icc m (m + k - 1) \ T
  let S := primesBelowFinset cut
  let O := primesBelowFinset k \ S
  let F := M.filter (fun x => ∀ p ∈ O, ¬ (p ∣ x))
  have hF_le_nu : F.card ≤ nu l S.card := by
    apply lemmaP_packing_bound (M := M) hl hk hm
    · intro x hx; exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
    · exact roughDeleted_rough_dvd hm1 hw
    · exact Finset.filter_subset _ M
    · intro x hx p hp hpk hpS
      have hxF := Finset.mem_filter.mp hx
      have hpO : p ∈ O := Finset.mem_sdiff.mpr ⟨mem_primesBelowFinset.mpr ⟨hpk, hp⟩, hpS⟩
      rw [Nat.factorization_eq_zero_of_not_dvd (hxF.2 p hpO)]
      exact dvd_zero l
  have hbad_sub : M.filter (fun x => ¬ ∀ p ∈ O, ¬ (p ∣ x)) ⊆
      O.biUnion (fun p => (Finset.Icc m (m + k - 1)).filter (p ∣ ·)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    push Not at hx
    rcases hx.2 with ⟨p, hpO, hpx⟩
    exact Finset.mem_biUnion.mpr ⟨p, hpO,
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx.1).1, hpx⟩⟩
  have hbad_le : (M.filter (fun x => ¬ ∀ p ∈ O, ¬ (p ∣ x))).card ≤
      ∑ p ∈ O, ((k - 1) / p + 1) := by
    refine le_trans (Finset.card_le_card hbad_sub) (le_trans Finset.card_biUnion_le ?_)
    refine Finset.sum_le_sum (fun p hpO => ?_)
    have hp : Nat.Prime p := (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hpO).1).2
    rw [card_multiples_Icc hp.pos hm1 (by omega)]
    exact div_sub_div_le_cap hp.pos hm1 (by omega)
  have hM_card : M.card = k - T.card := roughDeleted_card_members hk hw.1
  have hsplit := Finset.card_filter_add_card_filter_not (s := M) (p := fun x => ∀ p ∈ O, ¬ (p ∣ x))
  change F.card + (M.filter (fun x => ¬ ∀ p ∈ O, ¬ (p ∣ x))).card = M.card at hsplit
  change k - T.card - ∑ p ∈ O, ((k - 1) / p + 1) ≤ nu l S.card
  omega

/-- **Corollary P1 Part (b) for `d = 2` (`corP1_part_b_d2_le_nu`, 100% UNCONDITIONAL,
companion paper, Section 3)**:
When `3 ≤ cut` and `3 ≤ k` (`2 ∈ S`), all even integers in `[m, m + k - 1]` belong to `M`
(none can lie in `< k`-rough `T`!), proving
`min_{h ∈ {⌊k/2⌋, ⌈k/2⌉}} (h - ∑_{p ∈ O} ⌈h / p⌉) ≤ nu l S.card` with **zero `Dmax` dependence**. -/
theorem corP1_part_b_d2_le_nu {l m k cut : ℕ} {T : Finset ℕ}
    (hl : 3 ≤ l) (hk3 : 3 ≤ k) (hcut3 : 3 ≤ cut) (hm : k ^ l < m)
    (hw : IsRoughDeletedPowerWindow l m k T) :
    min (k / 2 - ∑ p ∈ primesBelowFinset k \ primesBelowFinset cut, ((k / 2 + p - 1) / p))
        ((k + 1) / 2 - ∑ p ∈ primesBelowFinset k \ primesBelowFinset cut, (((k + 1) / 2 + p - 1) / p)) ≤
      nu l (primesBelowFinset cut).card := by
  have hm1 : 1 ≤ m := by have := pow_pos (by omega : 0 < k) l; omega
  let M := Finset.Icc m (m + k - 1) \ T
  let S := primesBelowFinset cut
  let O := primesBelowFinset k \ S
  let Ev := (Finset.Icc m (m + k - 1)).filter (2 ∣ ·)
  have hEv_sub_M : Ev ⊆ M := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.1, fun hxT => hw.2.1 x hxT 2 Nat.prime_two (by omega) hx.2⟩
  let F := Ev.filter (fun x => ∀ p ∈ O, ¬ (p ∣ x))
  have hF_le_nu : F.card ≤ nu l S.card := by
    apply lemmaP_packing_bound (M := M) hl (by omega) hm
    · intro x hx; exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
    · exact roughDeleted_rough_dvd hm1 hw
    · exact fun x hx => hEv_sub_M (Finset.mem_of_mem_filter x hx)
    · intro x hx p hp hpk hpS
      have hxF := Finset.mem_filter.mp hx
      have hpO : p ∈ O := Finset.mem_sdiff.mpr ⟨mem_primesBelowFinset.mpr ⟨hpk, hp⟩, hpS⟩
      rw [Nat.factorization_eq_zero_of_not_dvd (hxF.2 p hpO)]
      exact dvd_zero l
  let h := Ev.card
  have hh_eq : h = (m + k - 1) / 2 - (m - 1) / 2 := card_multiples_Icc (by decide) hm1 (by omega)
  have hh_bds := div_sub_div_bounds (d := 2) (by decide) hm1 (by omega)
  have hh_cases : h = k / 2 ∨ h = (k + 1) / 2 := by
    have : (k + 2 - 1) / 2 = (k + 1) / 2 := by omega
    omega
  have hh_pos : 1 ≤ h := by omega
  let q₀ := (m - 1) / 2 + 1
  have hEv_image : Ev = (Finset.Icc q₀ (q₀ + h - 1)).image (· * 2) := by
    ext x
    simp only [Ev, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hxm, hxmk⟩, ⟨c, rfl⟩⟩
      refine ⟨c, ⟨?_, ?_⟩, mul_comm c 2⟩
      · dsimp [q₀]
        by_contra hlt
        have hc_le : c ≤ (m - 1) / 2 := by omega
        have hmul := Nat.mul_le_mul_left 2 hc_le
        have hdiv := Nat.div_add_mod (m - 1) 2
        omega
      · dsimp [q₀]
        have hc_le : c ≤ (m + k - 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
        omega
    · rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_left 2 c⟩
      · have hdiv := Nat.div_add_mod (m - 1) 2
        have hmod : (m - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hq0 : q₀ * 2 = 2 * ((m - 1) / 2) + 2 := by dsimp [q₀]; ring
        have := Nat.mul_le_mul_right 2 hc1
        omega
      · have hhi : (q₀ + h - 1) * 2 ≤ m + k - 1 := by
          have hqh : q₀ + h - 1 = (m + k - 1) / 2 := by dsimp [q₀]; omega
          rw [hqh, mul_comm]
          exact Nat.mul_div_le (m + k - 1) 2
        exact le_trans (Nat.mul_le_mul_right 2 hc2) hhi
  have hbad_le : (Ev.filter (fun x => ¬ ∀ p ∈ O, ¬ (p ∣ x))).card ≤
      ∑ p ∈ O, ((h + p - 1) / p) := by
    have hsub : Ev.filter (fun x => ¬ ∀ p ∈ O, ¬ (p ∣ x)) ⊆
        O.biUnion (fun p => Ev.filter (p ∣ ·)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      push Not at hx
      rcases hx.2 with ⟨p, hpO, hpx⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpO, Finset.mem_filter.mpr ⟨hx.1, hpx⟩⟩
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
    refine Finset.sum_le_sum (fun p hpO => ?_)
    rcases Finset.mem_sdiff.mp hpO with ⟨hp_k, hp_notS⟩
    have hp : Nat.Prime p := (mem_primesBelowFinset.mp hp_k).2
    have hp_ge_cut : cut ≤ p := by
      by_contra hlt; exact hp_notS (mem_primesBelowFinset.mpr ⟨by omega, hp⟩)
    have hp_cop2 : Nat.Coprime p 2 := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega
    have hcard_eq : (Ev.filter (p ∣ ·)).card = ((Finset.Icc q₀ (q₀ + h - 1)).filter (p ∣ ·)).card := by
      rw [hEv_image, Finset.filter_image]
      have hinj : Set.InjOn (· * 2)
          (((Finset.Icc q₀ (q₀ + h - 1)).filter (fun c => p ∣ c * 2)) : Set ℕ) :=
        fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right (by decide) hab
      rw [Finset.card_image_of_injOn hinj]
      congr 1
      ext c
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => ⟨hp_cop2.dvd_of_dvd_mul_right, fun hd => dvd_mul_of_dvd_left hd 2⟩)
    rw [hcard_eq, card_multiples_Icc hp.pos (by dsimp [q₀]; omega) (by omega)]
    have hcap := div_sub_div_le_cap hp.pos (m := q₀) (k := h) (by dsimp [q₀]; omega) hh_pos
    have hceil_eq : (h - 1) / p + 1 = (h + p - 1) / p := by
      have : h + p - 1 = (h - 1) + 1 * p := by omega
      rw [this, Nat.add_mul_div_right _ _ hp.pos]
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Ev) (p := fun x => ∀ p ∈ O, ¬ (p ∣ x))
  change F.card + (Ev.filter (fun x => ¬ ∀ p ∈ O, ¬ (p ∣ x))).card = h at hsplit
  have hlb_h : h - ∑ p ∈ O, ((h + p - 1) / p) ≤ nu l S.card := by omega
  rcases hh_cases with h_eq | h_eq
  · rw [← h_eq]; exact le_trans (min_le_left _ _) hlb_h
  · rw [← h_eq]; exact le_trans (min_le_right _ _) hlb_h

/-- **Unified Corollary P1 Certificate Soundness (`corP1_excludes_span_prime`)**:
Whenever EITHER Part (a) (`8 ≤ k`, using `dmax210 k ≤ dm`) OR Part (b) (`d = 2, 3 ≤ cut`) yields a
smooth lower bound strictly exceeding `nuUb ≥ nu l S.card`, NO rough-deleted `l`-th power window of
span `k` with `m > k ^ l` exists! -/
theorem corP1_excludes_span_prime {l k cut nuUb dm : ℕ}
    (hl : 3 ≤ l) (hk : 3 ≤ k) (hk2184 : k ≤ 2184)
    (hnu : nu l (primesBelowFinset cut).card ≤ nuUb)
    (hcert :
      (8 ≤ k ∧ dmax210 k ≤ dm ∧
        nuUb < k - dm - sumPrimesCut cut k (fun p => (k - 1) / p + 1) primeChunks2184) ∨
      (3 ≤ cut ∧
        nuUb < min (k / 2 - sumPrimesCut cut k (fun p => (k / 2 + p - 1) / p) primeChunks2184)
                   ((k + 1) / 2 - sumPrimesCut cut k (fun p => ((k + 1) / 2 + p - 1) / p) primeChunks2184))) :
    ∀ m > k ^ l, ∀ T : Finset ℕ, ¬ IsRoughDeletedPowerWindow l m k T := by
  intro m hm T hw
  rcases hcert with ⟨hk8, hdm, hgt_a⟩ | ⟨hcut3, hgt_b⟩
  · rw [sumPrimesCut_eq_sum_sdiff hk2184] at hgt_a
    have hT_le : T.card ≤ dm := le_trans (roughDeleted_le_dmax210 hk8 hw) hdm
    have hle := corP1_part_a_le_nu (cut := cut) hl (by omega) hm hw
    omega
  · rw [sumPrimesCut_eq_sum_sdiff hk2184, sumPrimesCut_eq_sum_sdiff hk2184] at hgt_b
    have hle := corP1_part_b_d2_le_nu (cut := cut) hl hk hcut3 hm hw
    omega

/-- Small cutoff cardinalities `(primesBelowFinset cut).card = j` for `j ∈ 1..10`. -/
private theorem primesBelowFinset_cards :
    (primesBelowFinset 3).card  = 1 ∧
    (primesBelowFinset 4).card  = 2 ∧
    (primesBelowFinset 6).card  = 3 ∧
    (primesBelowFinset 8).card  = 4 ∧
    (primesBelowFinset 12).card = 5 ∧
    (primesBelowFinset 14).card = 6 ∧
    (primesBelowFinset 18).card = 7 ∧
    (primesBelowFinset 20).card = 8 ∧
    (primesBelowFinset 24).card = 9 ∧
    (primesBelowFinset 30).card = 10 := by
  decide

/-- Hand Witness 1 (companion paper, Section 3): `(l, k) = (5, 30)` excluded by Corollary P1 Part (a) at
`j = 5` (`S = {2, 3, 5, 7, 11}`, `Dmax ≤ 8`, `N = 11 > 10 = nu 5 5`). -/
theorem corP1_witness_5_30 :
    ∀ m > 30 ^ 5, ∀ T : Finset ℕ, ¬ IsRoughDeletedPowerWindow 5 m 30 T := by
  apply corP1_excludes_span_prime (cut := 12) (nuUb := 10) (dm := 8)
    (by decide) (by decide) (by decide)
  · rw [primesBelowFinset_cards.2.2.2.2.1]
    exact (eq_nu_of_checkNuEq (by decide) (by decide) (by decide : checkNuEq 5 5 10 = true)).le
  · left
    have hdm_all := checkDmax210_small_true
    simp only [Bool.and_eq_true] at hdm_all
    exact ⟨by decide, dmax210_le_of_check (by decide) hdm_all.1.1.1.1.1, by decide⟩

/-- Hand Witness 2 (companion paper, Section 3): `(l, k) = (4, 124)` excluded by Corollary P1 Part (b)
(`d = 2, j = 5`, `N = 15 > 12 = nu 4 5`). -/
theorem corP1_witness_4_124 :
    ∀ m > 124 ^ 4, ∀ T : Finset ℕ, ¬ IsRoughDeletedPowerWindow 4 m 124 T := by
  apply corP1_excludes_span_prime (cut := 12) (nuUb := 12) (dm := 0)
    (by decide) (by decide) (by decide)
  · rw [primesBelowFinset_cards.2.2.2.2.1]
    exact (eq_nu_of_checkNuEq (by decide) (by decide) (by decide : checkNuEq 4 5 12 = true)).le
  · right
    exact ⟨by decide, by decide⟩

/-- Boolean check for Corollary P1 Part (b) (`d = 2`) at cutoff `cut` and upper bound `nuUb`. -/
def checkP1PartB2 (k cut nuUb : ℕ) : Bool :=
  let v1 := k / 2 - sumPrimesCut cut k (fun p => (k / 2 + p - 1) / p) primeChunks2184
  let v2 := (k + 1) / 2 - sumPrimesCut cut k (fun p => ((k + 1) / 2 + p - 1) / p) primeChunks2184
  fastLt nuUb v1 && fastLt nuUb v2

private theorem checkP1PartB2_sound {l k cut nuUb : ℕ}
    (hl : 3 ≤ l) (hk : 3 ≤ k) (hk2184 : k ≤ 2184) (hcut3 : 3 ≤ cut)
    (hnu : nu l (primesBelowFinset cut).card ≤ nuUb)
    (hok : checkP1PartB2 k cut nuUb = true) :
    ∀ m > k ^ l, ∀ T : Finset ℕ, ¬ IsRoughDeletedPowerWindow l m k T := by
  unfold checkP1PartB2 at hok
  dsimp only at hok
  rw [Bool.and_eq_true, fastLt_iff, fastLt_iff] at hok
  exact corP1_excludes_span_prime (dm := 0) hl hk hk2184 hnu (Or.inr ⟨hcut3, lt_min hok.1 hok.2⟩)

/-- Single-term upper-bound certificate `nu l j ≤ v` via `fastSignedCount (v + 1) ((l - 1)/2) ((l - 1)/2) > l^j`. -/
private theorem nu_le_of_fastSignedCount_gt {l j v : ℕ} (hl : 2 ≤ l) (hl510 : l ≤ 510)
    (h : fastLt (l ^ j) (fastSignedCount (v + 1) ((l - 1) / 2) ((l - 1) / 2)) = true) :
    nu l j ≤ v := by
  rw [fastLt_iff, fastSignedCount_eq (by omega)] at h
  let b := (l - 1) / 2
  change l ^ j < signedCount (v + 1) b b at h
  have hmem : (b, b) ∈ (Finset.range l ×ˢ Finset.range l).filter
      (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = 0 ∧ ab.1 + ab.2 ≤ l - 1) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by dsimp [b]; omega, by dsimp [b]; omega⟩, by omega, by dsimp [b]; omega⟩
  have hle_ball : signedCount (v + 1) b b ≤ ballCount l (v + 1) 0 :=
    Finset.single_le_sum (f := fun ab : ℕ × ℕ => signedCount (v + 1) ab.1 ab.2)
      (fun _ _ => Nat.zero_le _) hmem
  have hle_beta : ballCount l (v + 1) 0 ≤ beta l (v + 1) := le_max_left _ _
  by_contra hgt
  have hge : v + 1 ≤ nu l j := by omega
  have hbeta_le : beta l (v + 1) ≤ l ^ j := (le_nu_iff hl).mp hge
  omega

/-- Fast `O(1)` single-term dominance check `nu q (3..6) ≤ [4, 6, 9, 12]` for all `17 ≤ q ≤ 109`. -/
def checkNu7Single (q : ℕ) : Bool :=
  let b := (q - 1) / 2
  fastLt (q ^ 3) (fastSignedCount 5  b b) &&
  fastLt (q ^ 4) (fastSignedCount 7  b b) &&
  fastLt (q ^ 5) (fastSignedCount 10 b b) &&
  fastLt (q ^ 6) (fastSignedCount 13 b b)

private theorem checkNu7Single_17_to_109_true :
    allRangeFuel 7 17 93 checkNu7Single = true := by
  decide

private theorem nu_le_nu7_of_prime {q : ℕ} (hq : Nat.Prime q) (hq7 : 7 ≤ q) (hq109 : q ≤ 109) :
    nu q 3 ≤ 4 ∧ nu q 4 ≤ 6 ∧ nu q 5 ≤ 9 ∧ nu q 6 ≤ 12 := by
  by_cases hq16 : q ≤ 16
  · have ht := nu_table_verified
    interval_cases q
    · have h7 := ht.2.2.1
      exact ⟨by have := congr_arg (·[3]?) h7; simp at this; omega,
             by have := congr_arg (·[4]?) h7; simp at this; omega,
             by have := congr_arg (·[5]?) h7; simp at this; omega,
             by have := congr_arg (·[6]?) h7; simp at this; omega⟩
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · have h11 := ht.2.2.2.1
      exact ⟨by have := congr_arg (·[3]?) h11; simp at this; omega,
             by have := congr_arg (·[4]?) h11; simp at this; omega,
             by have := congr_arg (·[5]?) h11; simp at this; omega,
             by have := congr_arg (·[6]?) h11; simp at this; omega⟩
    · exact absurd hq (by decide)
    · have h13 := ht.2.2.2.2.1
      exact ⟨by have := congr_arg (·[3]?) h13; simp at this; omega,
             by have := congr_arg (·[4]?) h13; simp at this; omega,
             by have := congr_arg (·[5]?) h13; simp at this; omega,
             by have := congr_arg (·[6]?) h13; simp at this; omega⟩
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
  · have hok := allRangeFuel_sound _ 7 17 93 checkNu7Single_17_to_109_true (q - 17) (by omega)
    rw [show 17 + (q - 17) = q by omega] at hok
    unfold checkNu7Single at hok
    dsimp only at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
    exact ⟨nu_le_of_fastSignedCount_gt (by omega) (by omega) h3,
           nu_le_of_fastSignedCount_gt (by omega) (by omega) h4,
           nu_le_of_fastSignedCount_gt (by omega) (by omega) h5,
           nu_le_of_fastSignedCount_gt (by omega) (by omega) h6⟩

def checkP1Primes7Span (k : ℕ) : Bool :=
  checkP1PartB2 k 6 4 || checkP1PartB2 k 8 6 || checkP1PartB2 k 12 9 || checkP1PartB2 k 14 12

private theorem checkP1Primes7_26_to_318_true :
    allRangeFuel 9 26 293 checkP1Primes7Span = true := by
  decide

def checkP1Prime5Span (k : ℕ) : Bool :=
  if fastEq k 30 || fastEq k 31 || fastEq k 32 || fastEq k 33 || fastEq k 48 || fastEq k 49 then
    true
  else
    checkP1PartB2 k 6 4 || checkP1PartB2 k 8 7 || checkP1PartB2 k 12 10 ||
    checkP1PartB2 k 14 16 || checkP1PartB2 k 18 24

private theorem checkP1Prime5_26_to_318_true :
    allRangeFuel 9 26 293 checkP1Prime5Span = true := by
  decide

private theorem checkP1Prime5_six_partA_true :
    (fastLt 10 (30 - 8  - sumPrimesCut 12 30 (fun p => 29 / p + 1) primeChunks2184) &&
     fastLt 10 (31 - 8  - sumPrimesCut 12 31 (fun p => 30 / p + 1) primeChunks2184) &&
     fastLt 10 (32 - 8  - sumPrimesCut 12 32 (fun p => 31 / p + 1) primeChunks2184) &&
     fastLt 10 (33 - 9  - sumPrimesCut 12 33 (fun p => 32 / p + 1) primeChunks2184) &&
     fastLt 10 (48 - 12 - sumPrimesCut 12 48 (fun p => 47 / p + 1) primeChunks2184) &&
     fastLt 10 (49 - 12 - sumPrimesCut 12 49 (fun p => 48 / p + 1) primeChunks2184)) = true := by
  decide

/-- **Full Pure-Kernel Discharge of ALL 27 Primes `5 ≤ q ≤ 109` on ALL Spans `26 ≤ k ≤ 318`**
(`corP1_excludes_all_primes_26_to_318`, 100% UNCONDITIONAL):
Covers `27 × 293 = 7,911` pairs `(q, k)` in-kernel via Corollary P1! -/
theorem corP1_excludes_all_primes_26_to_318 {q k : ℕ}
    (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hq109 : q ≤ 109)
    (hk26 : 26 ≤ k) (hk318 : k ≤ 318) :
    ∀ m > k ^ q, ∀ T : Finset ℕ, ¬ IsRoughDeletedPowerWindow q m k T := by
  have hcards := primesBelowFinset_cards
  by_cases hq_eq5 : q = 5
  · subst hq_eq5
    have hnu5 := nu_table_verified.2.1
    have h5_3 : nu 5 (primesBelowFinset 6).card ≤ 4 := by
      rw [hcards.2.2.1]; have := congr_arg (·[3]?) hnu5; simp at this; omega
    have h5_4 : nu 5 (primesBelowFinset 8).card ≤ 7 := by
      rw [hcards.2.2.2.1]; have := congr_arg (·[4]?) hnu5; simp at this; omega
    have h5_5 : nu 5 (primesBelowFinset 12).card ≤ 10 := by
      rw [hcards.2.2.2.2.1]; have := congr_arg (·[5]?) hnu5; simp at this; omega
    have h5_6 : nu 5 (primesBelowFinset 14).card ≤ 16 := by
      rw [hcards.2.2.2.2.2.1]; have := congr_arg (·[6]?) hnu5; simp at this; omega
    have h5_7 : nu 5 (primesBelowFinset 18).card ≤ 24 := by
      rw [hcards.2.2.2.2.2.2.1]; have := congr_arg (·[7]?) hnu5; simp at this; omega
    by_cases hsix : k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 48 ∨ k = 49
    · have hdm := checkDmax210_small_true
      simp only [Bool.and_eq_true] at hdm
      rcases hdm with ⟨⟨⟨⟨⟨hd30, hd31⟩, hd32⟩, hd33⟩, hd48⟩, hd49⟩
      have hpa := checkP1Prime5_six_partA_true
      simp only [Bool.and_eq_true, fastLt_iff] at hpa
      rcases hpa with ⟨⟨⟨⟨⟨ha30, ha31⟩, ha32⟩, ha33⟩, ha48⟩, ha49⟩
      rcases hsix with rfl | rfl | rfl | rfl | rfl | rfl
      · exact corP1_excludes_span_prime (by decide) (by decide) (by decide) h5_5
          (Or.inl ⟨by decide, dmax210_le_of_check (by decide) hd30, ha30⟩)
      · exact corP1_excludes_span_prime (by decide) (by decide) (by decide) h5_5
          (Or.inl ⟨by decide, dmax210_le_of_check (by decide) hd31, ha31⟩)
      · exact corP1_excludes_span_prime (by decide) (by decide) (by decide) h5_5
          (Or.inl ⟨by decide, dmax210_le_of_check (by decide) hd32, ha32⟩)
      · exact corP1_excludes_span_prime (by decide) (by decide) (by decide) h5_5
          (Or.inl ⟨by decide, dmax210_le_of_check (by decide) hd33, ha33⟩)
      · exact corP1_excludes_span_prime (by decide) (by decide) (by decide) h5_5
          (Or.inl ⟨by decide, dmax210_le_of_check (by decide) hd48, ha48⟩)
      · exact corP1_excludes_span_prime (by decide) (by decide) (by decide) h5_5
          (Or.inl ⟨by decide, dmax210_le_of_check (by decide) hd49, ha49⟩)
    · have hk_ok := allRangeFuel_sound _ 9 26 293 checkP1Prime5_26_to_318_true (k - 26) (by omega)
      have hkeq : 26 + (k - 26) = k := by omega
      rw [hkeq] at hk_ok
      unfold checkP1Prime5Span at hk_ok
      have hcond_f : (fastEq k 30 || fastEq k 31 || fastEq k 32 || fastEq k 33 ||
          fastEq k 48 || fastEq k 49) = false := by
        rw [Bool.eq_false_iff]
        intro ht'
        simp only [Bool.or_eq_true, fastEq_iff] at ht'
        omega
      rw [hcond_f] at hk_ok
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hk_ok
      rcases hk_ok with (((hb3 | hb4) | hb5) | hb6) | hb7
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h5_3 hb3
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h5_4 hb4
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h5_5 hb5
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h5_6 hb6
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h5_7 hb7
  · have hq7 : 7 ≤ q := by
      by_contra hlt7
      have hq6 : q = 6 := by omega
      subst hq6
      exact absurd hq (by decide)
    rcases nu_le_nu7_of_prime hq hq7 hq109 with ⟨hd3, hd4, hd5, hd6⟩
    have hq_3 : nu q (primesBelowFinset 6).card ≤ 4 := by rwa [hcards.2.2.1]
    have hq_4 : nu q (primesBelowFinset 8).card ≤ 6 := by rwa [hcards.2.2.2.1]
    have hq_5 : nu q (primesBelowFinset 12).card ≤ 9 := by rwa [hcards.2.2.2.2.1]
    have hq_6 : nu q (primesBelowFinset 14).card ≤ 12 := by rwa [hcards.2.2.2.2.2.1]
    have hk_ok := allRangeFuel_sound _ 9 26 293 checkP1Primes7_26_to_318_true (k - 26) (by omega)
    have hkeq : 26 + (k - 26) = k := by omega
    rw [hkeq] at hk_ok
    unfold checkP1Primes7Span at hk_ok
    simp only [Bool.or_eq_true] at hk_ok
    rcases hk_ok with ((hb3 | hb4) | hb5) | hb6
    · exact checkP1PartB2_sound (by omega) (by omega) (by omega) (by decide) hq_3 hb3
    · exact checkP1PartB2_sound (by omega) (by omega) (by omega) (by decide) hq_4 hb4
    · exact checkP1PartB2_sound (by omega) (by omega) (by omega) (by decide) hq_5 hb5
    · exact checkP1PartB2_sound (by omega) (by omega) (by omega) (by decide) hq_6 hb6

/-- Fast Corollary P1 Part (b) (`d = 2`) selector for `l = 4` across `86 ≤ k ≤ 1307`. -/
def checkP1FourSpan (k : ℕ) : Bool :=
  if fastLt k 220 then
    checkP1PartB2 k 12 12 || checkP1PartB2 k 14 20 || checkP1PartB2 k 8 8
  else if fastLt k 600 then
    checkP1PartB2 k 18 32 || checkP1PartB2 k 20 51 || checkP1PartB2 k 14 20
  else
    checkP1PartB2 k 24 80 || checkP1PartB2 k 30 128 || checkP1PartB2 k 20 51

private theorem checkP1Four_a : allRangeFuel 8 86   205 checkP1FourSpan = true := by decide
private theorem checkP1Four_b : allRangeFuel 8 291  205 checkP1FourSpan = true := by decide
private theorem checkP1Four_c : allRangeFuel 8 496  205 checkP1FourSpan = true := by decide
private theorem checkP1Four_d : allRangeFuel 8 701  205 checkP1FourSpan = true := by decide
private theorem checkP1Four_e : allRangeFuel 8 906  205 checkP1FourSpan = true := by decide
private theorem checkP1Four_f : allRangeFuel 8 1111 197 checkP1FourSpan = true := by decide

/-- **Full Pure-Kernel Discharge of `l = 4` on ALL Spans `86 ≤ k ≤ 1307`**
(`corP1_excludes_four_86_to_1307`, 100% UNCONDITIONAL):
Proves no rough-deleted fourth-power window of span `86 ≤ k ≤ 1307` with `m > k ^ 4` exists! -/
theorem corP1_excludes_four_86_to_1307 {k : ℕ} (hk86 : 86 ≤ k) (hk1307 : k ≤ 1307) :
    ∀ m > k ^ 4, ∀ T : Finset ℕ, ¬ IsRoughDeletedPowerWindow 4 m k T := by
  have hk_ok : checkP1FourSpan k = true := by
    by_cases h1 : k < 291
    · have h := allRangeFuel_sound _ 8 86 205 checkP1Four_a (k - 86) (by omega)
      rwa [show 86 + (k - 86) = k by omega] at h
    · by_cases h2 : k < 496
      · have h := allRangeFuel_sound _ 8 291 205 checkP1Four_b (k - 291) (by omega)
        rwa [show 291 + (k - 291) = k by omega] at h
      · by_cases h3 : k < 701
        · have h := allRangeFuel_sound _ 8 496 205 checkP1Four_c (k - 496) (by omega)
          rwa [show 496 + (k - 496) = k by omega] at h
        · by_cases h4 : k < 906
          · have h := allRangeFuel_sound _ 8 701 205 checkP1Four_d (k - 701) (by omega)
            rwa [show 701 + (k - 701) = k by omega] at h
          · by_cases h5 : k < 1111
            · have h := allRangeFuel_sound _ 8 906 205 checkP1Four_e (k - 906) (by omega)
              rwa [show 906 + (k - 906) = k by omega] at h
            · have h := allRangeFuel_sound _ 8 1111 197 checkP1Four_f (k - 1111) (by omega)
              rwa [show 1111 + (k - 1111) = k by omega] at h
  have hcards := primesBelowFinset_cards
  have hnu4 := nu_table_verified.1
  have h4_4 : nu 4 (primesBelowFinset 8).card ≤ 8 := by
    rw [hcards.2.2.2.1]; have := congr_arg (·[4]?) hnu4; simp at this; omega
  have h4_5 : nu 4 (primesBelowFinset 12).card ≤ 12 := by
    rw [hcards.2.2.2.2.1]; have := congr_arg (·[5]?) hnu4; simp at this; omega
  have h4_6 : nu 4 (primesBelowFinset 14).card ≤ 20 := by
    rw [hcards.2.2.2.2.2.1]; have := congr_arg (·[6]?) hnu4; simp at this; omega
  have h4_7 : nu 4 (primesBelowFinset 18).card ≤ 32 := by
    rw [hcards.2.2.2.2.2.2.1]; have := congr_arg (·[7]?) hnu4; simp at this; omega
  have h4_8 : nu 4 (primesBelowFinset 20).card ≤ 51 := by
    rw [hcards.2.2.2.2.2.2.2.1]; have := congr_arg (·[8]?) hnu4; simp at this; omega
  have h4_9 : nu 4 (primesBelowFinset 24).card ≤ 80 := by
    rw [hcards.2.2.2.2.2.2.2.2.1]; have := congr_arg (·[9]?) hnu4; simp at this; omega
  have h4_10 : nu 4 (primesBelowFinset 30).card ≤ 128 := by
    rw [hcards.2.2.2.2.2.2.2.2.2]; have := congr_arg (·[10]?) hnu4; simp at this; omega
  unfold checkP1FourSpan at hk_ok
  by_cases hc220 : fastLt k 220
  · rw [hc220] at hk_ok; simp only [↓reduceIte, Bool.or_eq_true] at hk_ok
    rcases hk_ok with (hb5 | hb6) | hb4
    · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h4_5 hb5
    · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h4_6 hb6
    · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h4_4 hb4
  · rw [Bool.eq_false_iff.mpr hc220] at hk_ok
    simp only [Bool.false_eq_true, ↓reduceIte] at hk_ok
    by_cases hc600 : fastLt k 600
    · rw [hc600] at hk_ok; simp only [↓reduceIte, Bool.or_eq_true] at hk_ok
      rcases hk_ok with (hb7 | hb8) | hb6
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h4_7 hb7
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h4_8 hb8
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h4_6 hb6
    · rw [Bool.eq_false_iff.mpr hc600] at hk_ok
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hk_ok
      rcases hk_ok with (hb9 | hb10) | hb8
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h4_9 hb9
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h4_10 hb10
      · exact checkP1PartB2_sound (by decide) (by omega) (by omega) (by decide) h4_8 hb8

/-! ## 5. Complete Proof of Lemma C4 (companion paper, Section 3) & `1308 ≤ k ≤ 2184` Sweep -/

/-- `cap4(p, k) = j + 1 - [j ≡ 0 (mod 4) ∧ p^2 ≥ k]`, `j = ⌊(k - 1) / p⌋`. -/
def cap4 (p k : ℕ) : ℕ :=
  let j := (k - 1) / p
  j + 1 - (if fastZero (j % 4) && fastLe k (p * p) then 1 else 0)

/-- `b_4(m1) = 4^{m1} + ⌊(4^{m1} - 1) / 2⌋ + 1` (companion paper, Section 3). -/
def c4Budget (m1 : ℕ) : ℕ :=
  4 ^ m1 + (4 ^ m1 - 1) / 2 + 1

/-- The 7-case per-prime inequality of Lemma C4 (companion paper, Section 3): for `a + b + c ≥ 1`,
`a + b + c ≤ 1 + (a * c + C(b + 1, 2)) + ((a - 1) + (b - 1) + (c - 1))`. -/
theorem lemmaC4_seven_cases {a b c : ℕ} (hpos : 1 ≤ a + b + c) :
    a + b + c ≤ 1 + (a * c + Nat.choose (b + 1) 2) + ((a - 1) + (b - 1) + (c - 1)) := by
  have hb2 : 2 * Nat.choose (b + 1) 2 = (b + 1) * b := by
    rw [Nat.choose_two_right (b + 1), Nat.add_sub_cancel]
    have hmul_even : 2 ∣ (b + 1) * b := by
      rcases Nat.even_or_odd b with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · refine ⟨(2 * u + 1) * u, ?_⟩; ring
      · refine ⟨(u + 1) * (2 * u + 1), ?_⟩; ring
    exact Nat.mul_div_cancel' hmul_even
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb1
  · simp only [zero_add, Nat.zero_sub, mul_zero] at hb2 ⊢
    rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha1
    · omega
    · rcases eq_or_lt_of_le (Nat.zero_le c) with rfl | hc1
      · omega
      · have hac : 1 ≤ a * c := Nat.mul_pos ha1 hc1
        omega
  · have hch_pos : 1 ≤ Nat.choose (b + 1) 2 := by nlinarith
    rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha1
    · omega
    · rcases eq_or_lt_of_le (Nat.zero_le c) with rfl | hc1
      · omega
      · have hac : 1 ≤ a * c := Nat.mul_pos ha1 hc1
        omega

/-- The `n_0` quadratic inequality of Lemma C4 (companion paper, Section 3):
`2 * n₀ ≤ 1 + C(n₀ + 1, 2) + (n₀ - 1)` for all `n₀ : ℕ`. -/
theorem lemmaC4_n0_quadratic_le_one (n₀ : ℕ) :
    2 * n₀ ≤ 1 + Nat.choose (n₀ + 1) 2 + (n₀ - 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le n₀) with rfl | hn1
  · simp
  · have h2 : 2 * Nat.choose (n₀ + 1) 2 = (n₀ + 1) * n₀ := by
      rw [Nat.choose_two_right (n₀ + 1), Nat.add_sub_cancel]
      have hmul_even : 2 ∣ (n₀ + 1) * n₀ := by
        rcases Nat.even_or_odd n₀ with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · refine ⟨(2 * u + 1) * u, ?_⟩; ring
        · refine ⟨(u + 1) * (2 * u + 1), ?_⟩; ring
      exact Nat.mul_div_cancel' hmul_even
    have hsq : 0 ≤ (n₀ - 1) * n₀ := Nat.zero_le _
    zify [hn1] at hsq ⊢
    nlinarith

/-- Exact `N'_p ≤ cap4(p, k)` bound of Lemma C4 (companion paper, Section 3): for any rough-deleted
`4`-th power window `[m, m + k - 1]` and any prime `p < k`, the number `N'_p` of members `x ∈ M`
with `¬ (4 ∣ x.factorization p)` satisfies `N'_p ≤ cap4 p k`. -/
theorem lemmaC4_cap4_bound {m k p : ℕ} {T : Finset ℕ}
    (hm1 : 1 ≤ m) (hk2 : 2 ≤ k) (hp : Nat.Prime p) (hpk : p < k)
    (hw : IsRoughDeletedPowerWindow 4 m k T) :
    ((Finset.Icc m (m + k - 1) \ T).filter (fun x => ¬ (4 ∣ x.factorization p))).card ≤
      cap4 p k := by
  let M := Finset.Icc m (m + k - 1) \ T
  let Mp := (Finset.Icc m (m + k - 1)).filter (p ∣ ·)
  have hMp_sub_M : Mp ⊆ M := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.1, fun hxT => hw.2.1 x hxT p hp hpk hx.2⟩
  let M' := M.filter (fun x => ¬ (4 ∣ x.factorization p))
  have hM'_sub_Mp : M' ⊆ Mp := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx.1).1, ?_⟩
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_dvd hnp] at hx
    exact hx.2 (dvd_zero 4)
  let j := (k - 1) / p
  have hMp_card : Mp.card = (m + k - 1) / p - (m - 1) / p :=
    card_multiples_Icc hp.pos hm1 (by omega)
  have hMp_le : Mp.card ≤ j + 1 := by
    rw [hMp_card]; exact div_sub_div_le_cap hp.pos hm1 (by omega)
  unfold cap4
  dsimp only
  by_cases hspec : fastZero (j % 4) && fastLe k (p * p)
  · rw [hspec]; simp only [↓reduceIte, Nat.add_sub_cancel]
    rw [Bool.and_eq_true, fastZero_iff, fastLe_iff] at hspec
    rcases hspec with ⟨hj4, hpsq⟩
    by_cases hMp_j : Mp.card ≤ j
    · exact le_trans (Finset.card_le_card hM'_sub_Mp) hMp_j
    · have hMp_eq : Mp.card = j + 1 := by omega
      have hprod0 : (∏ x ∈ M, x) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun x hx => by
          have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1; omega)
      have hdvd_sum : 4 ∣ ∑ x ∈ M, x.factorization p := by
        rw [← prod_factorization_apply (fun x hx => by
          have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1; omega) p]
        exact dvd_factorization_of_isPerfectPower p hprod0 hw.2.2
      have hsum_Mp : (∑ x ∈ M, x.factorization p) = ∑ x ∈ Mp, x.factorization p := by
        symm
        apply Finset.sum_subset hMp_sub_M
        intro x hx hnotMp
        have hnp : ¬ p ∣ x := fun hpx =>
          hnotMp (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hpx⟩)
        exact Nat.factorization_eq_zero_of_not_dvd hnp
      rw [hsum_Mp] at hdvd_sum
      -- At most one element of Mp is divisible by p^2 (since p * p ≥ k); in fact one MUST exist
      -- because otherwise ∑_{x ∈ Mp} v_p(x) = j + 1 ≡ 1 (mod 4)!
      have hex_sq : ∃ x₀ ∈ Mp, p ^ 2 ∣ x₀ := by
        by_contra hnone
        push Not at hnone
        have hall1 : ∀ x ∈ Mp, x.factorization p = 1 := by
          intro x hx
          have hx_icc := (Finset.mem_filter.mp hx).1
          have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hx_icc).1; omega
          have h1 : 1 ≤ x.factorization p :=
            (hp.pow_dvd_iff_le_factorization hx0).mp
              (by simpa only [pow_one] using (Finset.mem_filter.mp hx).2)
          have hlt2 : ¬ (2 ≤ x.factorization p) := fun h2 =>
            hnone x hx ((hp.pow_dvd_iff_le_factorization hx0).mpr h2)
          omega
        rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, mul_one, hMp_eq] at hdvd_sum
        rcases hdvd_sum with ⟨q, hq⟩
        omega
      rcases hex_sq with ⟨x₀, hx₀Mp, hx₀sq⟩
      have hother1 : ∀ x ∈ Mp.erase x₀, x.factorization p = 1 := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hne, hxMp⟩
        have hx_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hxMp).1
        have hx0_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx₀Mp).1
        have hx0_ne : x ≠ 0 := by omega
        have h1 : 1 ≤ x.factorization p :=
          (hp.pow_dvd_iff_le_factorization hx0_ne).mp
            (by simpa only [pow_one] using (Finset.mem_filter.mp hxMp).2)
        have hlt2 : ¬ (2 ≤ x.factorization p) := by
          intro h2
          have hsq : p * p ∣ x := by
            simpa [sq] using (hp.pow_dvd_iff_le_factorization hx0_ne).mpr h2
          have hx₀sq' : p * p ∣ x₀ := by simpa [sq] using hx₀sq
          exact hne (rough_prime_unique_in_window hpsq hx_icc hx0_icc hsq hx₀sq')
        omega
      rw [← Finset.add_sum_erase _ _ hx₀Mp, Finset.sum_congr rfl hother1,
          Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hx₀Mp,
          hMp_eq, Nat.add_sub_cancel] at hdvd_sum
      have hj_dvd : 4 ∣ j := Nat.dvd_of_mod_eq_zero hj4
      have hx₀_dvd4 : 4 ∣ x₀.factorization p := (Nat.dvd_add_left hj_dvd).mp hdvd_sum
      have hM'_sub_erase : M' ⊆ Mp.erase x₀ := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, hM'_sub_Mp hx⟩
        intro rfl
        exact (Finset.mem_filter.mp hx).2 hx₀_dvd4
      have := Finset.card_le_card hM'_sub_erase
      rw [Finset.card_erase_of_mem hx₀Mp, hMp_eq, Nat.add_sub_cancel] at this
      exact this
  · rw [Bool.eq_false_iff.mpr hspec]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    exact le_trans (Finset.card_le_card hM'_sub_Mp) hMp_le

private theorem card_ordered_le_pairs (A : Finset ℕ) :
    ((A ×ˢ A).filter (fun xy : ℕ × ℕ => xy.1 ≤ xy.2)).card = Nat.choose (A.card + 1) 2 := by
  let diag := (A ×ˢ A).filter (fun xy : ℕ × ℕ => xy.1 = xy.2)
  let ltSet := (A ×ˢ A).filter (fun xy : ℕ × ℕ => xy.1 < xy.2)
  let gtSet := (A ×ˢ A).filter (fun xy : ℕ × ℕ => xy.2 < xy.1)
  have hdiag_card : diag.card = A.card := by
    refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
    · intro xy hxy; exact (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
    · intro u hu v hv huv
      have hu_eq := (Finset.mem_filter.mp hu).2
      have hv_eq := (Finset.mem_filter.mp hv).2
      exact Prod.ext huv (hu_eq.symm.trans (huv.trans hv_eq))
    · intro x hx
      exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
  have hswap : ltSet.card = gtSet.card := by
    refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
    · intro xy hxy
      rcases Finset.mem_filter.mp hxy with ⟨hp, hlt⟩
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro u _ v _ heq
      exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · intro xy hxy
      rcases Finset.mem_filter.mp hxy with ⟨hp, hgt⟩
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact ⟨(xy.2, xy.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hgt⟩, rfl⟩
  have hdisj_dl : Disjoint diag ltSet := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hdisj_dlg : Disjoint (diag ∪ ltSet) gtSet := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    have e2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hd | hl
    · have := (Finset.mem_filter.mp hd).2; omega
    · have := (Finset.mem_filter.mp hl).2; omega
  have hunion_all : A ×ˢ A = (diag ∪ ltSet) ∪ gtSet := by
    ext xy
    simp only [diag, ltSet, gtSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases lt_trichotomy xy.1 xy.2 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨h, hlt⟩)
      · exact Or.inl (Or.inl ⟨h, heq⟩)
      · exact Or.inr ⟨h, hgt⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hle_eq : (A ×ˢ A).filter (fun xy : ℕ × ℕ => xy.1 ≤ xy.2) = diag ∪ ltSet := by
    ext xy
    simp only [diag, ltSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hle⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl ⟨hp, heq⟩
      · exact Or.inr ⟨hp, hlt⟩
    · rintro (⟨hp, heq⟩ | ⟨hp, hlt⟩)
      · exact ⟨hp, heq.le⟩
      · exact ⟨hp, hlt.le⟩
  have htot := congr_arg Finset.card hunion_all
  rw [Finset.card_product, Finset.card_union_of_disjoint hdisj_dlg,
      Finset.card_union_of_disjoint hdisj_dl, hdiag_card, ← hswap] at htot
  rw [hle_eq, Finset.card_union_of_disjoint hdisj_dl, hdiag_card,
      Nat.choose_two_right (A.card + 1), Nat.add_sub_cancel]
  have h2 : 2 * (A.card + ltSet.card) = (A.card + 1) * A.card := by linarith
  rw [← h2]
  exact (Nat.mul_div_cancel_left _ (by decide : 0 < 2)).symm

/-- **Lemma C4 (`lemmaC4_inequality_sound`, 100% UNCONDITIONAL, the companion paper)**:
For any rough-deleted `4`-th power window `[m, m + k - 1]` with `k ≥ 2, m > k ^ 4` and any cutoff
`cut : ℕ` (`S = primesBelowFinset cut`, `O = primesBelowFinset k \ S`),
`2 * (k - T.card) ≤ ∑_{p ∈ O} cap4(p, k) + O.card + c4Budget S.card`. -/
theorem lemmaC4_inequality_sound {m k cut : ℕ} {T : Finset ℕ}
    (hk2 : 2 ≤ k) (hm : k ^ 4 < m)
    (hw : IsRoughDeletedPowerWindow 4 m k T) :
    2 * (k - T.card) ≤
      (∑ p ∈ primesBelowFinset k \ primesBelowFinset cut, cap4 p k) +
      (primesBelowFinset k \ primesBelowFinset cut).card +
      c4Budget (primesBelowFinset cut).card := by
  have hm1 : 1 ≤ m := by have := pow_pos (by omega : 0 < k) 4; omega
  let M := Finset.Icc m (m + k - 1) \ T
  let S := primesBelowFinset cut
  let O := primesBelowFinset k \ S
  have hM_win : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1 :=
    fun x hx => Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  have hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → 4 ∣ x.factorization p :=
    roughDeleted_rough_dvd hm1 hw
  let cS : ℕ → (S → ZMod 4) := fun x p => (x.factorization p.1 : ZMod 4)
  let tau : ℕ → (O → ZMod 4) := fun x p => (x.factorization p.1 : ZMod 4)
  -- Helper linking (cS, tau) equality on 2-element multisets to full classMod 4 equality
  have hpair_eq : ∀ {x₁ y₁ x₂ y₂ : ℕ}, x₁ ∈ M → y₁ ∈ M → x₂ ∈ M → y₂ ∈ M →
      cS x₁ + cS y₁ = cS x₂ + cS y₂ →
      tau x₁ + tau y₁ = tau x₂ + tau y₂ →
      ({x₁, y₁} : Multiset ℕ) = {x₂, y₂} := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hcS htau
    apply lemmaS_distinct_class_sums (l := 4) (k := k) (m := m) (h := 2) (M := M)
      (by decide) hk2 hm hM_win hM_rough (by decide) (by decide)
    · intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    · intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    · simp
    · simp
    · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton]
      ext ⟨idx, hidx⟩
      simp only [Pi.add_apply, classMod, Fin.getElem_fin]
      let p := (primesBelow k)[idx]
      have hp_mem : p ∈ primesBelowFinset k :=
        mem_primesBelowFinset.mpr (mem_primesBelow.mp (List.getElem_mem hidx))
      by_cases hpS : p ∈ S
      · have h := congr_fun hcS ⟨p, hpS⟩
        simpa [cS, p] using h
      · have hpO : p ∈ O := Finset.mem_sdiff.mpr ⟨hp_mem, hpS⟩
        have h := congr_fun htau ⟨p, hpO⟩
        simpa [tau, p] using h
  -- Inequality (i): Collisions across ALL types τ in O → ZMod 4 are at most (4^|S| - 1) / 2
  let sameTypePairs := (M ×ˢ M).filter (fun xy : ℕ × ℕ => xy.1 ≠ xy.2 ∧ tau xy.1 = tau xy.2)
  have hsame_card_le : sameTypePairs.card ≤ 4 ^ S.card - 1 := by
    let nonZeroS := (Finset.univ : Finset (S → ZMod 4)).erase 0
    have hnz_card : nonZeroS.card = 4 ^ S.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_pi]
      simp [ZMod.card]
    rw [← hnz_card]
    refine Finset.card_le_card_of_injOn (fun xy => cS xy.1 - cS xy.2) ?_ ?_
    · intro xy hxy
      rcases Finset.mem_filter.mp hxy with ⟨hp, hne, htau_eq⟩
      rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hsub0
      have hcS_eq : cS xy.1 = cS xy.2 := sub_eq_zero.mp hsub0
      have heq_ms : ({xy.1} : Multiset ℕ) = {xy.2} := by
        apply lemmaS_distinct_class_sums (l := 4) (k := k) (m := m) (h := 1) (M := M)
          (by decide) hk2 hm hM_win hM_rough (by decide) (by decide)
        · intro z hz; simp at hz; subst hz; exact hx
        · intro z hz; simp at hz; subst hz; exact hy
        · simp
        · simp
        · simp only [Multiset.map_singleton, Multiset.sum_singleton]
          ext ⟨idx, hidx⟩
          simp only [classMod, Fin.getElem_fin]
          let p := (primesBelow k)[idx]
          have hp_mem : p ∈ primesBelowFinset k :=
            mem_primesBelowFinset.mpr (mem_primesBelow.mp (List.getElem_mem hidx))
          by_cases hpS : p ∈ S
          · simpa [cS, p] using congr_fun hcS_eq ⟨p, hpS⟩
          · simpa [tau, p] using congr_fun htau_eq ⟨p, Finset.mem_sdiff.mpr ⟨hp_mem, hpS⟩⟩
      exact hne (Multiset.singleton_inj.mp heq_ms)
    · intro u hu v hv hdiff
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      rcases Finset.mem_product.mp hu.1 with ⟨hu1, hu2⟩
      rcases Finset.mem_product.mp hv.1 with ⟨hv1, hv2⟩
      dsimp only at hdiff
      have hcS_add : cS u.1 + cS v.2 = cS v.1 + cS u.2 := by
        ext p
        have h := congr_fun hdiff p
        simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
        calc
          cS u.1 p + cS v.2 p = (cS u.1 p - cS u.2 p) + cS u.2 p + cS v.2 p := by ring
          _ = (cS v.1 p - cS v.2 p) + cS u.2 p + cS v.2 p := by rw [h]
          _ = cS v.1 p + cS u.2 p := by ring
      have htau_add : tau u.1 + tau v.2 = tau v.1 + tau u.2 := by
        rw [hu.2.2, hv.2.2, add_comm]
      have hms := hpair_eq hu1 hv2 hv1 hu2 hcS_add htau_add
      have hu1_mem : u.1 ∈ ({v.1, u.2} : Multiset ℕ) := by
        rw [← hms]; exact Multiset.mem_cons_self _ _
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu1_mem
      rcases hu1_mem with hu1_eq | hu1_eq
      · have hv2_eq : v.2 = u.2 := by
          rw [hu1_eq] at hms
          exact Multiset.singleton_inj.mp (add_left_cancel (a := ({v.1} : Multiset ℕ)) hms)
        exact Prod.ext hu1_eq hv2_eq.symm
      · exact absurd hu1_eq hu.2.1
  -- Fiberwise lower bound: for any fiber F_t = M.filter (tau · = t), 2 * (|F_t| - 1) ≤ |(F_t × F_t).filter (≠)|
  let fiber := fun t : O → ZMod 4 => M.filter (fun x => tau x = t)
  have hcoll_sum :
      2 * (∑ t : O → ZMod 4, ((fiber t).card - 1)) ≤ sameTypePairs.card := by
    have hmaps : ∀ xy ∈ sameTypePairs, tau xy.1 ∈ (Finset.univ : Finset (O → ZMod 4)) :=
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum (fun t _ => ?_)
    have hfib_eq : sameTypePairs.filter (fun xy => tau xy.1 = t) = (fiber t).offDiag := by
      ext xy
      simp only [sameTypePairs, fiber, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hne, htau⟩, ht1⟩
        exact ⟨⟨hx, ht1⟩, ⟨hy, htau.symm.trans ht1⟩, hne⟩
      · rintro ⟨⟨hx, ht1⟩, ⟨hy, ht2⟩, hne⟩
        exact ⟨⟨⟨hx, hy⟩, hne, ht1.trans ht2.symm⟩, ht1⟩
    rw [hfib_eq, Finset.offDiag_card]
    rcases (fiber t).card with _ | _ | d
    · simp
    · simp
    · change 2 * (d + 1) ≤ (d + 2) * (d + 2) - (d + 2)
      have hmul : (d + 2) * (d + 2) = (d + 2) + (2 * (d + 1) + d * d + d) := by ring
      omega
  -- Inequality (ii): Ordered pairs (x ≤ y) in M with tau x + tau y = 0 are at most 4^|S|
  let zeroSumPairs := (M ×ˢ M).filter (fun xy : ℕ × ℕ => xy.1 ≤ xy.2 ∧ tau xy.1 + tau xy.2 = 0)
  have hzero_card_le : zeroSumPairs.card ≤ 4 ^ S.card := by
    have huniv_card : (Finset.univ : Finset (S → ZMod 4)).card = 4 ^ S.card := by
      rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
    rw [← huniv_card]
    refine Finset.card_le_card_of_injOn (fun xy => cS xy.1 + cS xy.2)
      (fun _ _ => Finset.mem_univ _) ?_
    intro u hu v hv hsum
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    rcases Finset.mem_product.mp hu.1 with ⟨hu1, hu2⟩
    rcases Finset.mem_product.mp hv.1 with ⟨hv1, hv2⟩
    dsimp only at hsum
    have hms := hpair_eq hu1 hu2 hv1 hv2 hsum (hu.2.2.trans hv.2.2.symm)
    have hu1_mem : u.1 ∈ ({v.1, v.2} : Multiset ℕ) := by rw [← hms]; exact Multiset.mem_cons_self _ _
    have hv1_mem : v.1 ∈ ({u.1, u.2} : Multiset ℕ) := by rw [hms]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu1_mem hv1_mem
    have hu1_eq_v1 : u.1 = v.1 := by
      have hv_ord := hv.2.1
      have hu_ord := hu.2.1
      omega
    have hu2_eq_v2 : u.2 = v.2 := by
      rw [hu1_eq_v1] at hms
      exact Multiset.singleton_inj.mp (add_left_cancel (a := ({v.1} : Multiset ℕ)) hms)
    exact Prod.ext hu1_eq_v1 hu2_eq_v2
  -- Classify M by r(x) = #{p ∈ O | tau x p ≠ 0}: n_0 (r = 0), n_1 (r = 1), n_2 (r ≥ 2)
  let rCount : ℕ → ℕ := fun x => (O.filter (fun p => ¬ (4 ∣ x.factorization p))).card
  have hr0_iff : ∀ x, rCount x = 0 ↔ tau x = 0 := by
    intro x
    simp only [rCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h
      ext ⟨p, hpO⟩
      have hdvd : 4 ∣ x.factorization p := by by_contra hnd; exact h hpO hnd
      exact (ZMod.natCast_eq_zero_iff _ 4).mpr hdvd
    · intro htau0 p hpO hnd
      have h := congr_fun htau0 ⟨p, hpO⟩
      exact hnd ((ZMod.natCast_eq_zero_iff _ 4).mp h)
  let M0 := M.filter (fun x => rCount x = 0)
  let M1 := M.filter (fun x => rCount x = 1)
  let M2 := M.filter (fun x => 2 ≤ rCount x)
  have hM0_eq : M0 = fiber 0 := by ext x; simp [M0, fiber, hr0_iff]
  have hM_part : M.card = M0.card + M1.card + M2.card := by
    have hdisj01 : Disjoint M0 M1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by omega)
    have hdisj012 : Disjoint (M0 ∪ M1) M2 := by
      rw [Finset.disjoint_left]
      intro x hx h2
      rw [Finset.mem_filter] at h2
      rcases Finset.mem_union.mp hx with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    have hun : M = (M0 ∪ M1) ∪ M2 := by
      ext x
      simp only [M0, M1, M2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases lt_trichotomy (rCount x) 1 with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨hx, by omega⟩)
        · exact Or.inl (Or.inr ⟨hx, h1⟩)
        · exact Or.inr ⟨hx, by omega⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    conv_lhs => rw [hun]
    rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01]
  -- H = ∑_{p ∈ O} N'_p = ∑_{x ∈ M} rCount x ≥ M1.card + 2 * M2.card
  let H := ∑ p ∈ O, (M.filter (fun x => ¬ (4 ∣ x.factorization p))).card
  have hH_le_cap : H ≤ ∑ p ∈ O, cap4 p k := by
    refine Finset.sum_le_sum (fun p hpO => ?_)
    rcases mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hpO).1 with ⟨hpk, hp⟩
    exact lemmaC4_cap4_bound hm1 hk2 hp hpk hw
  have hH_ge : M1.card + 2 * M2.card ≤ H := by
    have hswap_sum : H = ∑ x ∈ M, rCount x := by
      dsimp only [H, rCount]
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap_sum]
    have hdisj12 : Disjoint M1 M2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hsub12 : M1 ∪ M2 ⊆ M :=
      Finset.union_subset (Finset.filter_subset _ M) (Finset.filter_subset _ M)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub12)
    rw [Finset.sum_union hdisj12]
    have hs1 : M1.card ≤ ∑ x ∈ M1, rCount x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
    have hs2 : 2 * M2.card ≤ ∑ x ∈ M2, rCount x := by
      have : 2 * M2.card = ∑ _x ∈ M2, 2 := by simp [mul_comm]
      rw [this]
      exact Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    omega
  -- Unit vectors c * e_q in O → ZMod 4 for q ∈ O and c ∈ {1, 2, 3}
  let unitVec : (q : ℕ) → q ∈ O → ZMod 4 → (O → ZMod 4) :=
    fun q hqO v p => if p.1 = q then v else 0
  have hunit_ne0 : ∀ q (hqO : q ∈ O) (v : ZMod 4), v ≠ 0 → unitVec q hqO v ≠ 0 := by
    intro q hqO v hv h0
    have h := congr_fun h0 ⟨q, hqO⟩
    simp [unitVec] at h
    exact hv h
  have hunit_inj : ∀ q₁ (hq₁ : q₁ ∈ O) (v₁ : ZMod 4) q₂ (hq₂ : q₂ ∈ O) (v₂ : ZMod 4),
      v₁ ≠ 0 → v₂ ≠ 0 → unitVec q₁ hq₁ v₁ = unitVec q₂ hq₂ v₂ → q₁ = q₂ ∧ v₁ = v₂ := by
    intro q₁ hq₁ v₁ q₂ hq₂ v₂ hv₁ _ heq
    have h1 := congr_fun heq ⟨q₁, hq₁⟩
    simp only [unitVec, ↓reduceIte] at h1
    by_cases hqq : q₁ = q₂
    · subst hqq; simp at h1; exact ⟨rfl, h1⟩
    · simp [hqq] at h1; exact absurd h1 hv₁
  -- Decompose M1 across q ∈ O and c ∈ {1, 2, 3}
  have hM1_decomp : ∀ x ∈ M1, ∃ q, ∃ hqO : q ∈ O,
      tau x = unitVec q hqO 1 ∨ tau x = unitVec q hqO 2 ∨ tau x = unitVec q hqO 3 := by
    intro x hx
    have hr1 : (O.filter (fun p => ¬ (4 ∣ x.factorization p))).card = 1 :=
      (Finset.mem_filter.mp hx).2
    rcases Finset.card_eq_one.mp hr1 with ⟨q, hq_sing⟩
    have hq_mem : q ∈ O.filter (fun p => ¬ (4 ∣ x.factorization p)) := by
      rw [hq_sing]; exact Finset.mem_singleton_self q
    rcases Finset.mem_filter.mp hq_mem with ⟨hqO, hndvd⟩
    have hv_ne0 : (x.factorization q : ZMod 4) ≠ 0 :=
      fun h0 => hndvd ((ZMod.natCast_eq_zero_iff _ 4).mp h0)
    have htau_eq : tau x = unitVec q hqO (x.factorization q : ZMod 4) := by
      ext ⟨p, hpO⟩
      simp only [tau, unitVec]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp only [hpq, ↓reduceIte]
        have hp_not : p ∉ O.filter (fun r => ¬ (4 ∣ x.factorization r)) := by
          rw [hq_sing, Finset.mem_singleton]; exact hpq
        have hdvd : 4 ∣ x.factorization p := by
          by_contra hnd; exact hp_not (Finset.mem_filter.mpr ⟨hpO, hnd⟩)
        exact (ZMod.natCast_eq_zero_iff _ 4).mpr hdvd
    refine ⟨q, hqO, ?_⟩
    rw [htau_eq]
    generalize (x.factorization q : ZMod 4) = v at hv_ne0 ⊢
    fin_cases v
    · exact absurd rfl hv_ne0
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  let a_q : (q : ℕ) → q ∈ O → ℕ := fun q hqO => (fiber (unitVec q hqO 1)).card
  let b_q : (q : ℕ) → q ∈ O → ℕ := fun q hqO => (fiber (unitVec q hqO 2)).card
  let c_q : (q : ℕ) → q ∈ O → ℕ := fun q hqO => (fiber (unitVec q hqO 3)).card
  have hM1_le_sum : M1.card ≤ ∑ p ∈ O.attach, (a_q p.1 p.2 + b_q p.1 p.2 + c_q p.1 p.2) := by
    have hsub : M1 ⊆ O.attach.biUnion (fun p =>
        fiber (unitVec p.1 p.2 1) ∪ fiber (unitVec p.1 p.2 2) ∪ fiber (unitVec p.1 p.2 3)) := by
      intro x hx
      rcases hM1_decomp x hx with ⟨q, hqO, h1 | h2 | h3⟩
      · exact Finset.mem_biUnion.mpr ⟨⟨q, hqO⟩, Finset.mem_attach _ _,
          Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h1⟩))))⟩
      · exact Finset.mem_biUnion.mpr ⟨⟨q, hqO⟩, Finset.mem_attach _ _,
          Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h2⟩))))⟩
      · exact Finset.mem_biUnion.mpr ⟨⟨q, hqO⟩, Finset.mem_attach _ _,
          Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h3⟩))⟩
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
    refine Finset.sum_le_sum (fun p _ => ?_)
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  -- Collisions of type 0 plus unit types {e_q, 2e_q, 3e_q} are a subset of all types in O → ZMod 4
  let unitTypes : Finset (O → ZMod 4) := O.attach.biUnion (fun p =>
    {unitVec p.1 p.2 1, unitVec p.1 p.2 2, unitVec p.1 p.2 3})
  have h0_not_unit : (0 : O → ZMod 4) ∉ unitTypes := by
    intro hm0
    rcases Finset.mem_biUnion.mp hm0 with ⟨p, _, hpv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpv
    rcases hpv with h | h | h
    · exact hunit_ne0 p.1 p.2 1 (by decide) h.symm
    · exact hunit_ne0 p.1 p.2 2 (by decide) h.symm
    · exact hunit_ne0 p.1 p.2 3 (by decide) h.symm
  have hcoll_bound :
      (M0.card - 1) + ∑ p ∈ O.attach,
        ((a_q p.1 p.2 - 1) + (b_q p.1 p.2 - 1) + (c_q p.1 p.2 - 1)) ≤
      (4 ^ S.card - 1) / 2 := by
    have htotal : ∑ t : O → ZMod 4, ((fiber t).card - 1) ≤ (4 ^ S.card - 1) / 2 := by
      omega
    refine le_trans ?_ htotal
    have hsub_univ : insert (0 : O → ZMod 4) unitTypes ⊆ Finset.univ := fun _ _ => Finset.mem_univ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub_univ)
    rw [Finset.sum_insert h0_not_unit, ← hM0_eq]
    apply Nat.add_le_add_left
    have hdisj_p : (O.attach : Set {x // x ∈ O}).PairwiseDisjoint (fun p =>
        ({unitVec p.1 p.2 1, unitVec p.1 p.2 2, unitVec p.1 p.2 3} : Finset (O → ZMod 4))) := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
      have hv1 : ∃ v : ZMod 4, v ≠ 0 ∧ t = unitVec p₁.1 p₁.2 v := by
        rcases ht1 with rfl | rfl | rfl
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
        · exact ⟨3, by decide, rfl⟩
      have hv2 : ∃ w : ZMod 4, w ≠ 0 ∧ t = unitVec p₂.1 p₂.2 w := by
        rcases ht2 with rfl | rfl | rfl
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
        · exact ⟨3, by decide, rfl⟩
      rcases hv1 with ⟨v, hv0, htv⟩
      rcases hv2 with ⟨w, hw0, htw⟩
      exact hne (Subtype.ext (hunit_inj p₁.1 p₁.2 v p₂.1 p₂.2 w hv0 hw0 (htv.symm.trans htw)).1)
    rw [Finset.sum_biUnion hdisj_p]
    refine Finset.sum_le_sum (fun p _ => ?_)
    have h12 : unitVec p.1 p.2 1 ≠ unitVec p.1 p.2 2 := fun h => by
      have := (hunit_inj p.1 p.2 1 p.1 p.2 2 (by decide) (by decide) h).2
      exact absurd this (by decide)
    have h13 : unitVec p.1 p.2 1 ≠ unitVec p.1 p.2 3 := fun h => by
      have := (hunit_inj p.1 p.2 1 p.1 p.2 3 (by decide) (by decide) h).2
      exact absurd this (by decide)
    have h23 : unitVec p.1 p.2 2 ≠ unitVec p.1 p.2 3 := fun h => by
      have := (hunit_inj p.1 p.2 2 p.1 p.2 3 (by decide) (by decide) h).2
      exact absurd this (by decide)
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
    dsimp only [a_q, b_q, c_q]
    omega
  -- Zero-sum pair lower bound: C(n_0 + 1, 2) + ∑_{q ∈ O} (a_q * c_q + C(b_q + 1, 2)) ≤ 4^|S|
  have hzero_bound :
      Nat.choose (M0.card + 1) 2 + ∑ p ∈ O.attach,
        (a_q p.1 p.2 * c_q p.1 p.2 + Nat.choose (b_q p.1 p.2 + 1) 2) ≤ 4 ^ S.card := by
    refine le_trans ?_ hzero_card_le
    let Z0 := (M0 ×ˢ M0).filter (fun xy : ℕ × ℕ => xy.1 ≤ xy.2)
    let Zq : {x // x ∈ O} → Finset (ℕ × ℕ) := fun p =>
      ((fiber (unitVec p.1 p.2 1) ×ˢ fiber (unitVec p.1 p.2 3)).image
        (fun uv : ℕ × ℕ => (min uv.1 uv.2, max uv.1 uv.2))) ∪
      ((fiber (unitVec p.1 p.2 2) ×ˢ fiber (unitVec p.1 p.2 2)).filter
        (fun xy : ℕ × ℕ => xy.1 ≤ xy.2))
    have hZ0_sub : Z0 ⊆ zeroSumPairs := by
      intro xy hxy
      rcases Finset.mem_filter.mp hxy with ⟨hp, hle⟩
      rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
      rw [hM0_eq] at hx hy
      rcases Finset.mem_filter.mp hx with ⟨hxM, hx0⟩
      rcases Finset.mem_filter.mp hy with ⟨hyM, hy0⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxM, hyM⟩, hle, by rw [hx0, hy0, add_zero]⟩
    have hZq_sub : ∀ p ∈ O.attach, Zq p ⊆ zeroSumPairs := by
      intro p _ xy hxy
      rcases Finset.mem_union.mp hxy with himg | h22
      · rcases Finset.mem_image.mp himg with ⟨uv, huv, rfl⟩
        rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
        rcases Finset.mem_filter.mp hu with ⟨huM, hut⟩
        rcases Finset.mem_filter.mp hv with ⟨hvM, hvt⟩
        have hsum0 : unitVec p.1 p.2 1 + unitVec p.1 p.2 3 = 0 := by
          ext r; simp only [Pi.add_apply, Pi.zero_apply, unitVec]
          split_ifs <;> decide
        rcases le_total uv.1 uv.2 with hle | hge
        · simp only [min_eq_left hle, max_eq_right hle]
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huM, hvM⟩, hle, by rw [hut, hvt, hsum0]⟩
        · simp only [min_eq_right hge, max_eq_left hge]
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvM, huM⟩, hge,
            by rw [hvt, hut, add_comm, hsum0]⟩
      · rcases Finset.mem_filter.mp h22 with ⟨hp, hle⟩
        rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
        rcases Finset.mem_filter.mp hx with ⟨hxM, hxt⟩
        rcases Finset.mem_filter.mp hy with ⟨hyM, hyt⟩
        have hsum0 : unitVec p.1 p.2 2 + unitVec p.1 p.2 2 = 0 := by
          ext r; simp only [Pi.add_apply, Pi.zero_apply, unitVec]
          split_ifs <;> decide
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxM, hyM⟩, hle, by rw [hxt, hyt, hsum0]⟩
    have hmem_Zq_tau : ∀ p (xy : ℕ × ℕ), xy ∈ Zq p →
        ∃ v : ZMod 4, v ≠ 0 ∧ tau xy.1 = unitVec p.1 p.2 v := by
      intro p xy hxy
      rcases Finset.mem_union.mp hxy with himg | h22
      · rcases Finset.mem_image.mp himg with ⟨uv, huv, rfl⟩
        rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
        rcases le_total uv.1 uv.2 with hle | hge
        · rw [min_eq_left hle]; exact ⟨1, by decide, (Finset.mem_filter.mp hu).2⟩
        · rw [min_eq_right hge]; exact ⟨3, by decide, (Finset.mem_filter.mp hv).2⟩
      · rcases Finset.mem_product.mp (Finset.mem_filter.mp h22).1 with ⟨hx, _⟩
        exact ⟨2, by decide, (Finset.mem_filter.mp hx).2⟩
    have hdisj_Z0_Zq : Disjoint Z0 (O.attach.biUnion Zq) := by
      rw [Finset.disjoint_left]
      intro xy h0 hq
      have hx0 : tau xy.1 = 0 := by
        have hxM0 := (Finset.mem_product.mp (Finset.mem_filter.mp h0).1).1
        rw [hM0_eq] at hxM0
        exact (Finset.mem_filter.mp hxM0).2
      rcases Finset.mem_biUnion.mp hq with ⟨p, _, hpxy⟩
      rcases hmem_Zq_tau p xy hpxy with ⟨v, hv0, htv⟩
      exact hunit_ne0 p.1 p.2 v hv0 (htv.symm.trans hx0)
    have hdisj_Zq : (O.attach : Set {x // x ∈ O}).PairwiseDisjoint Zq := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro xy h1 h2
      rcases hmem_Zq_tau p₁ xy h1 with ⟨v₁, hv₁, ht1⟩
      rcases hmem_Zq_tau p₂ xy h2 with ⟨v₂, hv₂, ht2⟩
      exact hne (Subtype.ext (hunit_inj p₁.1 p₁.2 v₁ p₂.1 p₂.2 v₂ hv₁ hv₂ (ht1.symm.trans ht2)).1)
    have hunion_sub : Z0 ∪ O.attach.biUnion Zq ⊆ zeroSumPairs :=
      Finset.union_subset hZ0_sub (Finset.biUnion_subset.mpr hZq_sub)
    refine le_trans ?_ (Finset.card_le_card hunion_sub)
    rw [Finset.card_union_of_disjoint hdisj_Z0_Zq, Finset.card_biUnion hdisj_Zq,
        card_ordered_le_pairs M0]
    apply Nat.add_le_add_left
    refine Finset.sum_le_sum (fun p _ => ?_)
    -- Show the two parts of Zq p are disjoint and have exact sizes a_q * c_q and C(b_q + 1, 2)
    let P13 := (fiber (unitVec p.1 p.2 1) ×ˢ fiber (unitVec p.1 p.2 3)).image
      (fun uv : ℕ × ℕ => (min uv.1 uv.2, max uv.1 uv.2))
    let P22 := (fiber (unitVec p.1 p.2 2) ×ˢ fiber (unitVec p.1 p.2 2)).filter
      (fun xy : ℕ × ℕ => xy.1 ≤ xy.2)
    have hdisj_13_22 : Disjoint P13 P22 := by
      rw [Finset.disjoint_left]
      intro xy h13 h22
      rcases Finset.mem_image.mp h13 with ⟨uv, huv, rfl⟩
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      have hx2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h22).1).1).2
      rcases le_total uv.1 uv.2 with hle | hge
      · rw [min_eq_left hle] at hx2
        have hx1 := (Finset.mem_filter.mp hu).2
        have := (hunit_inj p.1 p.2 1 p.1 p.2 2 (by decide) (by decide) (hx1.symm.trans hx2)).2
        exact absurd this (by decide)
      · rw [min_eq_right hge] at hx2
        have hx3 := (Finset.mem_filter.mp hv).2
        have := (hunit_inj p.1 p.2 3 p.1 p.2 2 (by decide) (by decide) (hx3.symm.trans hx2)).2
        exact absurd this (by decide)
    have hcard_13 : P13.card = a_q p.1 p.2 * c_q p.1 p.2 := by
      dsimp only [P13, a_q, c_q]
      rw [← Finset.card_product]
      apply Finset.card_image_of_injOn
      intro u hu v hv heq
      rw [Finset.mem_coe, Finset.mem_product] at hu hv
      have hu1 := (Finset.mem_filter.mp hu.1).2
      have hu2 := (Finset.mem_filter.mp hu.2).2
      have hv1 := (Finset.mem_filter.mp hv.1).2
      have hv2 := (Finset.mem_filter.mp hv.2).2
      have hset_eq : ({u.1, u.2} : Multiset ℕ) = {v.1, v.2} := by
        have hmin := (Prod.mk.inj heq).1
        have hmax := (Prod.mk.inj heq).2
        have hm1_u : ({min u.1 u.2, max u.1 u.2} : Multiset ℕ) = {u.1, u.2} := by
          rcases le_total u.1 u.2 with h | h
          · rw [min_eq_left h, max_eq_right h]
          · rw [min_eq_right h, max_eq_left h]; exact Multiset.pair_comm u.2 u.1
        have hm1_v : ({min v.1 v.2, max v.1 v.2} : Multiset ℕ) = {v.1, v.2} := by
          rcases le_total v.1 v.2 with h | h
          · rw [min_eq_left h, max_eq_right h]
          · rw [min_eq_right h, max_eq_left h]; exact Multiset.pair_comm v.2 v.1
        rw [← hm1_u, ← hm1_v, hmin, hmax]
      have hu1_in : u.1 ∈ ({v.1, v.2} : Multiset ℕ) := by
        rw [← hset_eq]; exact Multiset.mem_cons_self _ _
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu1_in
      rcases hu1_in with h11 | h12
      · have h22' : u.2 = v.2 := by
          rw [h11] at hset_eq
          exact Multiset.singleton_inj.mp (add_left_cancel (a := ({v.1} : Multiset ℕ)) hset_eq)
        exact Prod.ext h11 h22'
      · exfalso
        rw [h12] at hu1
        have := (hunit_inj p.1 p.2 1 p.1 p.2 3 (by decide) (by decide) (hu1.symm.trans hv2)).2
        exact absurd this (by decide)
    have hcard_22 : P22.card = Nat.choose (b_q p.1 p.2 + 1) 2 :=
      card_ordered_le_pairs (fiber (unitVec p.1 p.2 2))
    change (P13 ∪ P22).card ≥ _
    rw [Finset.card_union_of_disjoint hdisj_13_22, hcard_13, hcard_22]
  -- Combine per-prime 7-case inequality across O.attach (0 ≤ 1 trivially when a+b+c = 0!)
  have hper_prime :
      ∑ p ∈ O.attach, (a_q p.1 p.2 + b_q p.1 p.2 + c_q p.1 p.2) ≤
      O.card +
      (∑ p ∈ O.attach, (a_q p.1 p.2 * c_q p.1 p.2 + Nat.choose (b_q p.1 p.2 + 1) 2)) +
      (∑ p ∈ O.attach, ((a_q p.1 p.2 - 1) + (b_q p.1 p.2 - 1) + (c_q p.1 p.2 - 1))) := by
    have hO_card : O.card = ∑ _p ∈ O.attach, 1 := by simp
    rw [hO_card, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun p _ => ?_)
    by_cases hpos : 1 ≤ a_q p.1 p.2 + b_q p.1 p.2 + c_q p.1 p.2
    · exact lemmaC4_seven_cases hpos
    · omega
  have hn0_ineq := lemmaC4_n0_quadratic_le_one M0.card
  have hM_card : M.card = k - T.card := roughDeleted_card_members hk2 hw.1
  change 2 * (k - T.card) ≤ (∑ p ∈ O, cap4 p k) + O.card + c4Budget S.card
  unfold c4Budget
  omega

/-- Fast evaluator `V_4(k; cut, m1)` (companion paper, Section 3). -/
def c4Val (k cut m1 : ℕ) : ℕ :=
  let sumCap := sumPrimesCut cut k (fun p => cap4 p k) primeChunks2184
  let cardO := sumPrimesCut cut k (fun _ => 1) primeChunks2184
  2 * k - sumCap - cardO - c4Budget m1

/-- Sharp margin-1 witness `k = 124, m1 = 2` (`cut = 4`, `S = {2, 3}`): `V_4(124) = 55`
(companion paper, Section 3: `248 - 141 - 28 - 24 = 55`). -/
theorem corC4_witness_124_val : c4Val 124 4 2 = 55 := by
  decide

/-- Fast boolean check `2 * dmax210Ub k < V_4(k; 6, 3) || 2 * dmax210Ub k < V_4(k; 8, 4)`
(`m1 ∈ {3, 4}`). -/
def checkC4FourSpan (k : ℕ) : Bool :=
  fastLt (2 * dmax210Ub k) (c4Val k 6 3) || fastLt (2 * dmax210Ub k) (c4Val k 8 4)

private theorem checkC4Four_a : allRangeFuel 8 1308 148 checkC4FourSpan = true := by decide
private theorem checkC4Four_b : allRangeFuel 8 1456 150 checkC4FourSpan = true := by decide
private theorem checkC4Four_c : allRangeFuel 8 1606 150 checkC4FourSpan = true := by decide
private theorem checkC4Four_d : allRangeFuel 8 1756 150 checkC4FourSpan = true := by decide
private theorem checkC4Four_e : allRangeFuel 8 1906 150 checkC4FourSpan = true := by decide
private theorem checkC4Four_f : allRangeFuel 8 2056 129 checkC4FourSpan = true := by decide

/-- **Full Pure-Kernel Discharge of `l = 4` on ALL Spans `1308 ≤ k ≤ 2184`**
(`corC4_excludes_four_1308_to_2184`, 100% UNCONDITIONAL):
Proves via Lemma C4 (`m1 ∈ {3, 4}`) and `dmax210_le_dmax210Ub` that no rough-deleted fourth-power
window of span `1308 ≤ k ≤ 2184` with `m > k ^ 4` exists! -/
theorem corC4_excludes_four_1308_to_2184 {k : ℕ} (hk1308 : 1308 ≤ k) (hk2184 : k ≤ 2184) :
    ∀ m > k ^ 4, ∀ T : Finset ℕ, ¬ IsRoughDeletedPowerWindow 4 m k T := by
  intro m hm T hw
  have hk_ok : checkC4FourSpan k = true := by
    by_cases h1 : k < 1456
    · have h := allRangeFuel_sound _ 8 1308 148 checkC4Four_a (k - 1308) (by omega)
      rwa [show 1308 + (k - 1308) = k by omega] at h
    · by_cases h2 : k < 1606
      · have h := allRangeFuel_sound _ 8 1456 150 checkC4Four_b (k - 1456) (by omega)
        rwa [show 1456 + (k - 1456) = k by omega] at h
      · by_cases h3 : k < 1756
        · have h := allRangeFuel_sound _ 8 1606 150 checkC4Four_c (k - 1606) (by omega)
          rwa [show 1606 + (k - 1606) = k by omega] at h
        · by_cases h4 : k < 1906
          · have h := allRangeFuel_sound _ 8 1756 150 checkC4Four_d (k - 1756) (by omega)
            rwa [show 1756 + (k - 1756) = k by omega] at h
          · by_cases h5 : k < 2056
            · have h := allRangeFuel_sound _ 8 1906 150 checkC4Four_e (k - 1906) (by omega)
              rwa [show 1906 + (k - 1906) = k by omega] at h
            · have h := allRangeFuel_sound _ 8 2056 129 checkC4Four_f (k - 2056) (by omega)
              rwa [show 2056 + (k - 2056) = k by omega] at h
  have hT_le : T.card ≤ dmax210Ub k :=
    le_trans (roughDeleted_le_dmax210 (by omega) hw) (dmax210_le_dmax210Ub k)
  unfold checkC4FourSpan c4Val at hk_ok
  dsimp only at hk_ok
  rw [Bool.or_eq_true] at hk_ok
  rcases hk_ok with hm3 | hm4
  · rw [fastLt_iff, sumPrimesCut_eq_sum_sdiff hk2184, sumPrimesCut_eq_sum_sdiff hk2184] at hm3
    have hcardO : (∑ _p ∈ primesBelowFinset k \ primesBelowFinset 6, 1) =
        (primesBelowFinset k \ primesBelowFinset 6).card := by simp
    rw [hcardO] at hm3
    have hc4 := lemmaC4_inequality_sound (cut := 6) (by omega) hm hw
    rw [primesBelowFinset_cards.2.2.1] at hc4
    omega
  · rw [fastLt_iff, sumPrimesCut_eq_sum_sdiff hk2184, sumPrimesCut_eq_sum_sdiff hk2184] at hm4
    have hcardO : (∑ _p ∈ primesBelowFinset k \ primesBelowFinset 8, 1) =
        (primesBelowFinset k \ primesBelowFinset 8).card := by simp
    rw [hcardO] at hm4
    have hc4 := lemmaC4_inequality_sound (cut := 8) (by omega) hm hw
    rw [primesBelowFinset_cards.2.2.2.1] at hc4
    omega

/-! ## 6. Unconditional Short-Span Exclusions (`k = 2`, `k = 3`, `k = 5`) -/

private theorem isPerfectPower_of_coprime_mul {l x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y) (hpow : IsPerfectPower l (x * y)) :
    IsPerfectPower l x ∧ IsPerfectPower l y := by
  by_cases hl0 : l = 0
  · subst hl0
    rcases hpow with ⟨m, hm⟩
    simp only [pow_zero] at hm
    have hx1 : x = 1 := Nat.eq_one_of_mul_eq_one_right hm.symm
    have hy1 : y = 1 := Nat.eq_one_of_mul_eq_one_left hm.symm
    exact ⟨⟨1, by simp [hx1]⟩, ⟨1, by simp [hy1]⟩⟩
  · have hprod0 : x * y ≠ 0 := mul_ne_zero hx.ne' hy.ne'
    have hdvd_xy : ∀ p, l ∣ x.factorization p ∧ l ∣ y.factorization p := by
      intro p
      have hdvd := dvd_factorization_of_isPerfectPower p hprod0 hpow
      rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply] at hdvd
      by_cases hp : Nat.Prime p
      · by_cases hpx : p ∣ x
        · have hnpy : ¬ p ∣ y := fun hpy => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpx hpy)
          have hy0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnpy
          rw [hy0, add_zero] at hdvd
          exact ⟨hdvd, by rw [hy0]; exact dvd_zero l⟩
        · have hx0 : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpx
          rw [hx0, zero_add] at hdvd
          exact ⟨by rw [hx0]; exact dvd_zero l, hdvd⟩
      · rw [Nat.factorization_eq_zero_of_not_prime x hp,
            Nat.factorization_eq_zero_of_not_prime y hp]
        exact ⟨dvd_zero l, dvd_zero l⟩
    have hmk : ∀ z : ℕ, 0 < z → (∀ p, l ∣ z.factorization p) → IsPerfectPower l z := by
      intro z hz hzdvd
      let u := ∏ p ∈ z.primeFactors, p ^ (z.factorization p / l)
      have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr
        (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
      refine ⟨u, ?_⟩
      apply Nat.eq_of_factorization_eq (pow_ne_zero l hu0) hz.ne'
      intro q
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hprod_fac : ∀ s : Finset ℕ, (∀ r ∈ s, Nat.Prime r) →
          (∏ r ∈ s, r ^ (z.factorization r / l)).factorization q =
            if q ∈ s then z.factorization q / l else 0 := by
        intro s hs_prime
        induction s using Finset.cons_induction with
        | empty => simp
        | cons p s hps ih =>
          have hp : Nat.Prime p := hs_prime p (Finset.mem_cons_self p s)
          have hp0 : p ^ (z.factorization p / l) ≠ 0 := pow_ne_zero _ hp.ne_zero
          have hs_sub : ∀ r ∈ s, Nat.Prime r := fun r hr => hs_prime r (Finset.mem_cons_of_mem hr)
          have hs0 : (∏ r ∈ s, r ^ (z.factorization r / l)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (hs_sub r hr).ne_zero)
          rw [Finset.prod_cons, Nat.factorization_mul hp0 hs0, Finsupp.add_apply,
              Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ih hs_sub]
          simp only [Finset.mem_cons]
          by_cases hqp : q = p
          · subst hqp; simp [hp.factorization_self, hps]
          · have h0 : p.factorization q = 0 := by
              rw [hp.factorization, Finsupp.single_eq_of_ne hqp]
            simp [hqp, h0]
      have hu_fac : u.factorization q =
          if q ∈ z.primeFactors then z.factorization q / l else 0 :=
        hprod_fac z.primeFactors (fun r hr => Nat.prime_of_mem_primeFactors hr)
      rw [hu_fac]
      by_cases hqz : q ∈ z.primeFactors
      · simp only [hqz, ↓reduceIte]
        exact Nat.mul_div_cancel' (hzdvd q)
      · simp only [hqz, ↓reduceIte, mul_zero]
        exact (Finsupp.notMem_support_iff.mp hqz).symm
    exact ⟨hmk x hx (fun p => (hdvd_xy p).1), hmk y hy (fun p => (hdvd_xy p).2)⟩

/-- **100% Unconditional Span `k = 2` Exclusion (`no_composite_power_span_2`)**:
No two consecutive composites `[a, a + 1]` multiply to a perfect `l`-th power for ANY `l ≥ 2`. -/
theorem no_composite_power_span_2 {a l : ℕ} (hl : 2 ≤ l) (hblk : IsCompositeBlock a (a + 1)) :
    ¬ IsPerfectPower l (compositeProd a (a + 1)) := by
  intro hpow
  have ha4 : 4 ≤ a := hblk.1.four_le
  have hset : (Finset.Icc a (a + 1)).filter IsComposite = {a, a + 1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, _⟩; omega
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, by omega⟩, hblk.1⟩
      · exact ⟨⟨by omega, le_rfl⟩, hblk.2.1⟩
  unfold compositeProd at hpow
  rw [hset, Finset.prod_pair (by omega)] at hpow
  rcases isPerfectPower_of_coprime_mul (by omega) (by omega)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)) hpow with
    ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, zero_pow (by omega)] at hu
    omega
  have huv : u < v := by
    by_contra hge; push Not at hge
    have := Nat.pow_le_pow_left hge l
    omega
  have hstep : u ^ l + 2 ≤ v ^ l := by
    have h2 : (u + 1) ^ l ≤ v ^ l := Nat.pow_le_pow_left huv l
    have hexp_all : ∀ d : ℕ, u ^ (d + 2) + 2 ≤ (u + 1) ^ (d + 2) := by
      intro d
      induction d with
      | zero => simp; nlinarith
      | succ d ih =>
        rw [show d + 1 + 2 = (d + 2) + 1 by omega, pow_succ (u + 1), pow_succ u]
        have hmul := Nat.mul_le_mul_right (u + 1) ih
        nlinarith [pow_pos (by omega : 0 < u) (d + 2)]
    have hexp : u ^ l + 2 ≤ (u + 1) ^ l := by
      simpa [show l - 2 + 2 = l by omega] using hexp_all (l - 2)
    exact le_trans hexp h2
  omega

/-- **100% Unconditional Span `k = 3` Even-Power Exclusion (`no_composite_even_power_span_3`)**:
For EVERY even exponent `l ≥ 2` (`2 ∣ l`, in particular `l = 4`) and EVERY composite block
`[a, a + 2]`, `compositeProd a (a + 2)` is NOT a perfect `l`-th power (`a * (a + 2)` lies strictly
between `a ^ 2` and `(a + 1) ^ 2`, whether `a + 1` is prime or composite!). -/
theorem no_composite_even_power_span_3 {a l : ℕ}
    (_hl : 2 ≤ l) (heven : 2 ∣ l) (hblk : IsCompositeBlock a (a + 2)) :
    ¬ IsPerfectPower l (compositeProd a (a + 2)) := by
  intro hpow
  have hsq_all : IsPerfectPower 2 (compositeProd a (a + 2)) :=
    hpow.of_dvd heven
  have ha4 : 4 ≤ a := hblk.1.four_le
  have hprod_cases :
      compositeProd a (a + 2) = a * (a + 2) ∨
      compositeProd a (a + 2) = (a + 1) * (a * (a + 2)) := by
    unfold compositeProd
    by_cases hc1 : IsComposite (a + 1)
    · right
      have hset : (Finset.Icc a (a + 2)).filter IsComposite = {a, a + 1, a + 2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, _⟩; omega
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨le_rfl, by omega⟩, hblk.1⟩
          · exact ⟨⟨by omega, by omega⟩, hc1⟩
          · exact ⟨⟨by omega, le_rfl⟩, hblk.2.1⟩
      rw [hset, Finset.prod_insert (by simp), Finset.prod_pair (by omega)]
      ring
    · left
      have hset : (Finset.Icc a (a + 2)).filter IsComposite = {a, a + 2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hcx⟩
          by_cases hx1 : x = a + 1
          · subst hx1; exact absurd hcx hc1
          · omega
        · rintro (rfl | rfl)
          · exact ⟨⟨le_rfl, by omega⟩, hblk.1⟩
          · exact ⟨⟨by omega, le_rfl⟩, hblk.2.1⟩
      rw [hset, Finset.prod_pair (by omega)]
  have hsq_ac : IsPerfectPower 2 (a * (a + 2)) := by
    rcases hprod_cases with heq | heq
    · rwa [← heq]
    · rw [heq] at hsq_all
      have hcop : Nat.Coprime (a + 1) (a * (a + 2)) := by
        apply Nat.Coprime.mul_right
        · exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left a)
        · have : a + 2 = (a + 1) + 1 := by omega
          rw [this]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      exact (isPerfectPower_of_coprime_mul (by omega) (by nlinarith) hcop hsq_all).2
  rcases hsq_ac with ⟨w, hw⟩
  by_cases hwa : w ≤ a
  · have : w ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hwa 2
    nlinarith
  · have ha1w : a + 1 ≤ w := by omega
    have : (a + 1) ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left ha1w 2
    nlinarith

/-- **100% Unconditional Span `k = 5` Exclusion (`no_rough_deleted_power_span_5`,
companion paper finite-box proof)**:
For EVERY `l ≥ 3`, EVERY `m > 5 ^ l`, and EVERY `< 5`-rough interior subset `T ⊆ [m + 1, m + 3]`,
`¬ IsRoughDeletedPowerWindow l m 5 T` (proved directly from `nu l 2 = 3` and `nu l 1 = 2`!). -/
theorem no_rough_deleted_power_span_5 {l m : ℕ} {T : Finset ℕ}
    (hl : 3 ≤ l) (hm : 5 ^ l < m) :
    ¬ IsRoughDeletedPowerWindow l m 5 T := by
  intro hw
  have hm1 : 1 ≤ m := by have := pow_pos (by decide : 0 < 5) l; omega
  let M := Finset.Icc m (m + 4) \ T
  have hM_eq : Finset.Icc m (m + 5 - 1) \ T = M := rfl
  have hM_win : ∀ x ∈ M, m ≤ x ∧ x ≤ m + 5 - 1 := by
    intro x hx; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1; omega
  have hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → 5 ≤ p → l ∣ x.factorization p := by
    rw [← hM_eq]; exact roughDeleted_rough_dvd hm1 hw
  -- Every prime < 5 lies in {2, 3}, so M.card ≤ nu l 2 = 3!
  have hS23_card : ({2, 3} : Finset ℕ).card = 2 := by decide
  have hM_le3 : M.card ≤ 3 := by
    have hpack := lemmaP_packing_bound (M := M) (S := {2, 3}) (F := M) hl (by decide) hm
      hM_win hM_rough (fun _ hx => hx) (by
        intro x _ p hp hp5 hpS
        exfalso
        interval_cases p
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact hpS (by simp)
        · exact hpS (by simp)
        · exact absurd hp (by decide))
    rwa [hS23_card, nu_two hl] at hpack
  have hM_card : M.card = 5 - T.card := by
    rw [← hM_eq]; exact roughDeleted_card_members (by decide) hw.1
  have hT_ge2 : 2 ≤ T.card := by omega
  have hT_sub : T ⊆ {m + 1, m + 2, m + 3} := by
    intro t ht
    have h := Finset.mem_Icc.mp (hw.1 ht)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hT_cop23 : ∀ t ∈ T, ¬ (2 ∣ t) ∧ ¬ (3 ∣ t) :=
    fun t ht => ⟨hw.2.1 t ht 2 Nat.prime_two (by decide),
                 hw.2.1 t ht 3 Nat.prime_three (by decide)⟩
  -- If m + 1 is even, m + 3 is also even, so T ⊆ {m + 2} has card ≤ 1!
  by_cases hm1_even : 2 ∣ m + 1
  · have hT_le1 : T ⊆ {m + 2} := by
      intro t ht
      rcases hT_cop23 t ht with ⟨ht2, _⟩
      have hmem := hT_sub ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl
      · exact absurd hm1_even ht2
      · rfl
      · exfalso; apply ht2
        have : m + 3 = (m + 1) + 2 := by omega
        rw [this]; exact dvd_add hm1_even (dvd_refl 2)
    have := le_trans (Finset.card_le_card hT_le1) (by simp : ({m + 2} : Finset ℕ).card ≤ 1)
    omega
  · -- m + 1 is odd, so m + 2 is even, hence T ⊆ {m + 1, m + 3}; since T.card ≥ 2, T = {m + 1, m + 3}!
    have hm2_even : 2 ∣ m + 2 := by omega
    have hT_sub13 : T ⊆ {m + 1, m + 3} := by
      intro t ht
      rcases hT_cop23 t ht with ⟨ht2, _⟩
      have hmem := hT_sub ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl
      · left; rfl
      · exact absurd hm2_even ht2
      · right; rfl
    have hT_eq : T = {m + 1, m + 3} := by
      apply Finset.eq_of_subset_of_card_le hT_sub13
      have hc13 : ({m + 1, m + 3} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
      omega
    have hm1_in : m + 1 ∈ T := by rw [hT_eq]; simp
    have hm3_in : m + 3 ∈ T := by rw [hT_eq]; simp
    have hm1_ndvd3 : ¬ (3 ∣ m + 1) := (hT_cop23 (m + 1) hm1_in).2
    have hm3_ndvd3 : ¬ (3 ∣ m + 3) := (hT_cop23 (m + 3) hm3_in).2
    have hm0_ndvd3 : ¬ (3 ∣ m) := by intro hd; apply hm3_ndvd3; exact dvd_add hd (dvd_refl 3)
    have hm4_ndvd3 : ¬ (3 ∣ m + 4) := by
      intro hd; apply hm1_ndvd3
      have : m + 4 = (m + 1) + 3 := by omega
      rw [this] at hd
      exact (Nat.dvd_add_self_right.mp hd)
    have hM_explicit : M = {m, m + 2, m + 4} := by
      ext x
      simp only [M, hT_eq, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hM_card3 : M.card = 3 := by
      rw [hM_explicit, Finset.card_insert_of_notMem (by simp),
          Finset.card_pair (by omega)]
    -- In M = {m, m + 2, m + 4}, only m + 2 can be divisible by 3, so l ∣ (m + 2).factorization 3!
    have hm2_dvd_l : l ∣ (m + 2).factorization 3 := by
      have hpow := hw.2.2
      rw [hM_eq] at hpow
      have hprod0 : (∏ x ∈ M, x) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun x hx => by have := (hM_win x hx).1; omega)
      have hdvd := dvd_factorization_of_isPerfectPower 3 hprod0 hpow
      rw [prod_factorization_apply (fun x hx => by have := (hM_win x hx).1; omega) 3,
          hM_explicit, Finset.sum_insert (by simp), Finset.sum_pair (by omega),
          Nat.factorization_eq_zero_of_not_dvd hm0_ndvd3,
          Nat.factorization_eq_zero_of_not_dvd hm4_ndvd3] at hdvd
      simpa using hdvd
    -- Therefore EVERY x ∈ M has class supported on S = {2}, forcing 3 = M.card ≤ nu l 1 = 2!
    have hM_le2 : M.card ≤ nu l ({2} : Finset ℕ).card := by
      apply lemmaP_packing_bound (M := M) (S := {2}) (F := M) hl (by decide) hm
        hM_win hM_rough (fun _ hx => hx)
      intro x hx p hp hp5 hp2
      have hp_eq3 : p = 3 := by
        simp only [Finset.mem_singleton] at hp2
        interval_cases p
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd rfl hp2
        · rfl
        · exact absurd hp (by decide)
      subst hp_eq3
      rw [hM_explicit] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [Nat.factorization_eq_zero_of_not_dvd hm0_ndvd3]; exact dvd_zero l
      · exact hm2_dvd_l
      · rw [Nat.factorization_eq_zero_of_not_dvd hm4_ndvd3]; exact dvd_zero l
    rw [Finset.card_singleton, nu_one hl, hM_card3] at hM_le2
    omega

/-! ## 7. Lemma X Local Feasibility & Soundness (companion paper, Section 3) -/

/-- Exact minimal exponent `T_p = ⌊log_p (k - 1)⌋ + 1` satisfying `p ^ (T_p - 1) < k ≤ p ^ T_p`
for `p ≥ 2, k ≥ 2` (companion paper, Section 3). -/
def lemmaXTpow (p k : ℕ) : ℕ :=
  Nat.log p (k - 1) + 1

theorem le_pow_lemmaXTpow {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    k ≤ p ^ lemmaXTpow p k := by
  unfold lemmaXTpow
  have hlt : k - 1 < p ^ (Nat.log p (k - 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < p) (k - 1)
  omega

theorem pow_pred_lemmaXTpow_lt {p k : ℕ} (hk : 2 ≤ k) :
    p ^ (lemmaXTpow p k - 1) < k := by
  unfold lemmaXTpow
  rw [Nat.add_sub_cancel]
  have hle : p ^ Nat.log p (k - 1) ≤ k - 1 :=
    Nat.pow_log_le_self p (by omega : k - 1 ≠ 0)
  omega

/-- Canonical `(F1)` active member positions in `0..k-1` (companion paper, Section 3):
contains both endpoints `0` and `k - 1` together with every multiple `i % p = a_p % p` of every
prime `p < k`. -/
def lemmaXActiveSet (k : ℕ) (a : primesBelowFinset k → ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun i =>
    i = 0 ∨ i = k - 1 ∨ ∃ p : primesBelowFinset k, i % p.1 = a p % p.1)

/-- **Exact Local-Obstruction Predicate of Lemma X (companion paper, Section 3)**:
There exist deep-position offsets `a : primesBelowFinset k → ℕ` (`a_p < p^{T_p}`) and class vectors
`c : ℕ → primesBelowFinset k → ZMod l` on the canonical `(F1)` active set `I = lemmaXActiveSet k a`
such that:
1. **Deep-position valuation rule (`w_p(i)`):** for every `i < k` and `p < k` with `i ≠ a_p`,
   `c i p = (|i - a_p|.factorization p : ZMod l)` (in particular `c i p = 0` outside `p`'s class);
2. **Column-sum vanishing (`(F1)`):** for every `p < k`, `∑ i ∈ I, c i p = 0` (uniquely fixing
   `c (a_p) p` when `a_p < k`, and requiring the `w_p` sum to vanish mod `l` when `a_p ≥ k`);
3. **`(X1)` Lemma P packing:** for every `S ⊆ primesBelowFinset k`, at most `nu l |S|` positions in `I`
   have classes supported on `S`;
4. **`(X2)` Lemma S `B_h` distinctness:** for every `1 ≤ h ≤ l - 1`, distinct size-`h` multisets in `I`
   have distinct class sums in `primesBelowFinset k → ZMod l`;
5. **`(X3)` `l`-th power residue sieve:** for every prime `q'`, there exists `M : ZMod q'` — pinned to
   `M + a_{q'} = 0` (`M ≡ -r_{q'} mod q'`) whenever `q' < k` — such that for every `i ∈ I`,
   `M + i = (∏_{p < k} p^{(c i p).val}) * u ^ l` for some `u : ZMod q'` (`u = 0` when `M + i = 0`, and
   a non-zero `l`-th power root of `(M + i) / A_i` when `M + i ≠ 0`). -/
def LemmaXLocallyFeasible (l k : ℕ) : Prop :=
  ∃ (a : primesBelowFinset k → ℕ) (c : ℕ → primesBelowFinset k → ZMod l),
    (∀ p : primesBelowFinset k, a p < p.1 ^ lemmaXTpow p.1 k) ∧
    (∀ i ∈ Finset.range k, ∀ p : primesBelowFinset k, i ≠ a p →
      c i p = ((Int.natAbs ((i : ℤ) - (a p : ℤ))).factorization p.1 : ZMod l)) ∧
    (∀ p : primesBelowFinset k, ∑ i ∈ lemmaXActiveSet k a, c i p = 0) ∧
    (∀ S ⊆ primesBelowFinset k,
      ((lemmaXActiveSet k a).filter
        (fun i => ∀ p : primesBelowFinset k, p.1 ∉ S → c i p = 0)).card ≤ nu l S.card) ∧
    (∀ h : ℕ, 1 ≤ h → h ≤ l - 1 → ∀ A B : Multiset ℕ,
      (∀ i ∈ A, i ∈ lemmaXActiveSet k a) → (∀ i ∈ B, i ∈ lemmaXActiveSet k a) →
      A.card = h → B.card = h →
      (A.map c).sum = (B.map c).sum → A = B) ∧
    (∀ q' : ℕ, Nat.Prime q' →
      ∃ M : ZMod q',
        (∀ hq' : q' ∈ primesBelowFinset k, M + (a ⟨q', hq'⟩ : ZMod q') = 0) ∧
        (∀ i ∈ lemmaXActiveSet k a,
          ∃ u : ZMod q',
            M + (i : ZMod q') =
              (∏ p ∈ (primesBelowFinset k).attach, (p.1 : ZMod q') ^ (c i p).val) * u ^ l))

private theorem neg_mod_dvd_add (m N : ℕ) (hN : 0 < N) :
    N ∣ m + (N - m % N) % N := by
  have hm_lt : m % N < N := Nat.mod_lt m hN
  rw [Nat.dvd_iff_mod_eq_zero]
  calc
    (m + (N - m % N) % N) % N
        = (m % N + (N - m % N) % N % N) % N := Nat.add_mod _ _ _
    _ = (m % N + (N - m % N)) % N := by simp [Nat.add_mod]
    _ = N % N := by congr 1; omega
    _ = 0 := Nat.mod_self N

private theorem factorization_add_eq_natAbs_sub {m i a p T : ℕ}
    (hp : Nat.Prime p) (hm1 : 1 ≤ m)
    (hi : i < p ^ T) (ha : a < p ^ T) (hne : i ≠ a)
    (hdvdT : p ^ T ∣ m + a) :
    (m + i).factorization p = (Int.natAbs ((i : ℤ) - (a : ℤ))).factorization p := by
  let d := Int.natAbs ((i : ℤ) - (a : ℤ))
  have hd_pos : 0 < d := by
    dsimp [d]
    exact Int.natAbs_pos.mpr (by omega)
  have hd_lt : d < p ^ T := by
    dsimp [d]
    omega
  have hnot_dvdT : ¬ (p ^ T ∣ d) := fun hd => absurd (Nat.le_of_dvd hd_pos hd) (by omega)
  have he_lt : d.factorization p < T := by
    by_contra hge
    exact hnot_dvdT ((hp.pow_dvd_iff_le_factorization hd_pos.ne').mpr (by omega))
  let e := d.factorization p
  have hd_dvd_e : p ^ e ∣ d :=
    (hp.pow_dvd_iff_le_factorization hd_pos.ne').mpr le_rfl
  have hd_not_e1 : ¬ (p ^ (e + 1) ∣ d) := fun hd =>
    absurd ((hp.pow_dvd_iff_le_factorization hd_pos.ne').mp hd) (by omega)
  have hma_e1 : p ^ (e + 1) ∣ m + a :=
    dvd_trans (Nat.pow_dvd_pow p (by omega : e + 1 ≤ T)) hdvdT
  have hma_e : p ^ e ∣ m + a :=
    dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ e)) hma_e1
  have hmi_ne0 : m + i ≠ 0 := by omega
  have hmi_bds : p ^ e ∣ m + i ∧ ¬ (p ^ (e + 1) ∣ m + i) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd_eq : d = a - i := by dsimp [d]; omega
      have hsum : (m + i) + d = m + a := by omega
      refine ⟨(Nat.dvd_add_left hd_dvd_e).mp (hsum.symm ▸ hma_e), ?_⟩
      intro hmi_e1
      exact hd_not_e1 ((Nat.dvd_add_right hmi_e1).mp (hsum.symm ▸ hma_e1))
    · have hd_eq : d = i - a := by dsimp [d]; omega
      have hsum : (m + a) + d = m + i := by omega
      refine ⟨hsum ▸ dvd_add hma_e hd_dvd_e, ?_⟩
      intro hmi_e1
      exact hd_not_e1 ((Nat.dvd_add_right hma_e1).mp (hsum.symm ▸ hmi_e1))
  have hle1 : e ≤ (m + i).factorization p :=
    (hp.pow_dvd_iff_le_factorization hmi_ne0).mp hmi_bds.1
  have hlt1 : ¬ (e + 1 ≤ (m + i).factorization p) := fun hge =>
    hmi_bds.2 ((hp.pow_dvd_iff_le_factorization hmi_ne0).mpr hge)
  dsimp only [e, d] at hle1 hlt1
  omega

/-- **Lemma X Soundness (`lemmaX_sound_for_rough_deleted`, 100% UNCONDITIONAL, the companion paper, §3.3, “Local feasibility (short spans)”)**:
Every rough-deleted `l`-th power window (`l ≥ 3, k ≥ 2, m > k ^ l`) induces `(a, c)` satisfying the
complete `LemmaXLocallyFeasible l k` specification (`(F1)` active multiples, `a_p < p^{T_p}`
deep-position valuation law, `(X1)`, `(X2)`, and `(X3)` across all primes `q'`). -/
theorem lemmaX_sound_for_rough_deleted {l m k : ℕ} {T : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hw : IsRoughDeletedPowerWindow l m k T) :
    LemmaXLocallyFeasible l k := by
  have hm1 : 1 ≤ m := by have := pow_pos (by omega : 0 < k) l; omega
  have : NeZero l := ⟨by omega⟩
  let M := Finset.Icc m (m + k - 1) \ T
  have hM_win : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1 :=
    fun x hx => Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  have hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p :=
    roughDeleted_rough_dvd hm1 hw
  let a : primesBelowFinset k → ℕ := fun p =>
    let P := p.1 ^ lemmaXTpow p.1 k
    (P - m % P) % P
  let c : ℕ → primesBelowFinset k → ZMod l := fun i p =>
    ((m + i).factorization p.1 : ZMod l)
  have ha_dvdT : ∀ p : primesBelowFinset k, p.1 ^ lemmaXTpow p.1 k ∣ m + a p := by
    intro p
    have hp_pos : 0 < p.1 := (mem_primesBelowFinset.mp p.2).2.pos
    exact neg_mod_dvd_add m _ (pow_pos hp_pos _)
  have ha_dvd_p : ∀ p : primesBelowFinset k, p.1 ∣ m + a p := by
    intro p
    have hT1 : 1 ≤ lemmaXTpow p.1 k := by unfold lemmaXTpow; omega
    exact dvd_trans (by simpa using Nat.pow_dvd_pow p.1 hT1) (ha_dvdT p)
  have ha_mod_iff : ∀ p : primesBelowFinset k, ∀ i : ℕ,
      p.1 ∣ m + i ↔ i % p.1 = a p % p.1 := by
    intro p i
    have hp_pos : 0 < p.1 := (mem_primesBelowFinset.mp p.2).2.pos
    have hma0 : (m + a p) % p.1 = 0 := Nat.mod_eq_zero_of_dvd (ha_dvd_p p)
    rw [Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro hmi0
      have hx := Nat.mod_lt m hp_pos
      have hy := Nat.mod_lt i hp_pos
      have hz := Nat.mod_lt (a p) hp_pos
      have hxy0 : (m % p.1 + i % p.1) % p.1 = 0 := by rwa [← Nat.add_mod]
      have hxz0 : (m % p.1 + a p % p.1) % p.1 = 0 := by rwa [← Nat.add_mod]
      have hdiv_y := Nat.div_add_mod (m % p.1 + i % p.1) p.1
      have hdiv_z := Nat.div_add_mod (m % p.1 + a p % p.1) p.1
      have hqy : (m % p.1 + i % p.1) / p.1 < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hqz : (m % p.1 + a p % p.1) / p.1 < 2 := Nat.div_lt_of_lt_mul (by omega)
      have h1 : p.1 * ((m % p.1 + i % p.1) / p.1) = m % p.1 + i % p.1 := by omega
      have h2 : p.1 * ((m % p.1 + a p % p.1) / p.1) = m % p.1 + a p % p.1 := by omega
      rcases eq_or_lt_of_le (Nat.zero_le ((m % p.1 + i % p.1) / p.1)) with hy0 | hy1 <;>
        rcases eq_or_lt_of_le (Nat.zero_le ((m % p.1 + a p % p.1) / p.1)) with hz0 | hz1
      · rw [← hy0] at h1; rw [← hz0] at h2; omega
      · rw [← hy0] at h1; have : (m % p.1 + a p % p.1) / p.1 = 1 := by omega
        rw [this] at h2; omega
      · rw [← hz0] at h2; have : (m % p.1 + i % p.1) / p.1 = 1 := by omega
        rw [this] at h1; omega
      · have e1 : (m % p.1 + i % p.1) / p.1 = 1 := by omega
        have e2 : (m % p.1 + a p % p.1) / p.1 = 1 := by omega
        rw [e1] at h1; rw [e2] at h2; omega
    · intro hmod_eq
      rw [Nat.add_mod, hmod_eq, ← Nat.add_mod, hma0]
  let I := lemmaXActiveSet k a
  have htoM : ∀ i ∈ I, m + i ∈ M := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hik, hcond⟩
    rw [Finset.mem_range] at hik
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro hT
    have hT_icc := Finset.mem_Icc.mp (hw.1 hT)
    rcases hcond with rfl | rfl | ⟨p, hp_mod⟩
    · omega
    · omega
    · rcases mem_primesBelowFinset.mp p.2 with ⟨hpk, hp⟩
      exact hw.2.1 (m + i) hT p.1 hp hpk ((ha_mod_iff p i).mpr hp_mod)
  refine ⟨a, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have hp_pos : 0 < p.1 := (mem_primesBelowFinset.mp p.2).2.pos
    exact Nat.mod_lt _ (pow_pos hp_pos _)
  · intro i hik p hne
    rw [Finset.mem_range] at hik
    rcases mem_primesBelowFinset.mp p.2 with ⟨_, hp⟩
    have hk_le_pow : k ≤ p.1 ^ lemmaXTpow p.1 k := le_pow_lemmaXTpow hp.two_le hk
    have ha_lt : a p < p.1 ^ lemmaXTpow p.1 k := Nat.mod_lt _ (pow_pos hp.pos _)
    have hfac_eq := factorization_add_eq_natAbs_sub hp hm1 (by omega) ha_lt hne (ha_dvdT p)
    simp [c, hfac_eq]
  · intro p
    let Im := I.image (m + ·)
    have hIm_sub : Im ⊆ M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact htoM i hi
    have hinj : Set.InjOn (m + ·) (I : Set ℕ) := fun x _ y _ hxy => Nat.add_left_cancel hxy
    have hsum_eq : ∑ i ∈ I, (m + i).factorization p.1 = ∑ x ∈ M, x.factorization p.1 := by
      rw [← Finset.sum_image (f := fun x : ℕ => x.factorization p.1) hinj]
      apply Finset.sum_subset hIm_sub
      intro x hxM hxNotIm
      rcases hM_win x hxM with ⟨hxm, hxmk⟩
      let i := x - m
      have hx_eq : m + i = x := by omega
      have hi_lt : i < k := by omega
      have hi_notI : i ∉ I := fun hiI =>
        hxNotIm (hx_eq ▸ Finset.mem_image_of_mem (m + ·) hiI)
      have hnot_dvd : ¬ (p.1 ∣ x) := by
        rw [← hx_eq, ha_mod_iff p i]
        intro hmod
        apply hi_notI
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, Or.inr (Or.inr ⟨p, hmod⟩)⟩
      exact Nat.factorization_eq_zero_of_not_dvd hnot_dvd
    have hprod0 : (∏ x ∈ M, x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun x hx => by have := (hM_win x hx).1; omega)
    have hdvd := dvd_factorization_of_isPerfectPower p.1 hprod0 hw.2.2
    rw [prod_factorization_apply (fun x hx => by have := (hM_win x hx).1; omega) p.1,
        ← hsum_eq] at hdvd
    have hcast0 : ((∑ i ∈ I, (m + i).factorization p.1 : ℕ) : ZMod l) = 0 :=
      (ZMod.natCast_eq_zero_iff _ l).mpr hdvd
    simpa [c, I, Nat.cast_sum] using hcast0
  · intro S _hS
    let F := (I.filter (fun i => ∀ p : primesBelowFinset k, p.1 ∉ S → c i p = 0)).image (m + ·)
    have hcard_eq : F.card =
        (I.filter (fun i => ∀ p : primesBelowFinset k, p.1 ∉ S → c i p = 0)).card :=
      Finset.card_image_of_injective _ (add_right_injective m)
    rw [← hcard_eq]
    apply lemmaP_packing_bound (M := M) hl hk hm hM_win hM_rough
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact htoM i (Finset.mem_of_mem_filter i hi)
    · intro x hx q hq hqk hqS
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have h0 := (Finset.mem_filter.mp hi).2 ⟨q, mem_primesBelowFinset.mpr ⟨hqk, hq⟩⟩ hqS
      exact (ZMod.natCast_eq_zero_iff _ l).mp h0
  · intro h hh1 hhl A B hAI hBI hAc hBc hsum
    let Am := A.map (m + ·)
    let Bm := B.map (m + ·)
    have hAm_eq_Bm : Am = Bm := by
      apply lemmaS_distinct_class_sums (M := M) hl hk hm hM_win hM_rough hh1 hhl
      · intro x hx; rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩; exact htoM i (hAI i hi)
      · intro x hx; rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩; exact htoM i (hBI i hi)
      · simpa [Am] using hAc
      · simpa [Bm] using hBc
      · ext ⟨idx, hidx⟩
        let p := (primesBelow k)[idx]
        have hp_mem : p ∈ primesBelowFinset k :=
          mem_primesBelowFinset.mpr (mem_primesBelow.mp (List.getElem_mem hidx))
        have heval := congr_fun hsum ⟨p, hp_mem⟩
        have hms_eval : ∀ D : Multiset ℕ,
            ((D.map (m + ·)).map (classMod l (primesBelow k))).sum ⟨idx, hidx⟩ =
            (D.map c).sum ⟨p, hp_mem⟩ := by
          intro D
          induction D using Multiset.induction_on with
          | empty => simp
          | cons d s ih =>
            rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
                Multiset.map_cons, Multiset.sum_cons]
            simp only [Pi.add_apply, ih, classMod, c, p, Fin.getElem_fin]
        rw [hms_eval A, hms_eval B, heval]
    exact Multiset.map_injective (add_right_injective m) hAm_eq_Bm
  · intro q' _hq'
    refine ⟨(m : ZMod q'), ?_, ?_⟩
    · intro hq'
      have hdvd : q' ∣ m + a ⟨q', hq'⟩ := ha_dvd_p ⟨q', hq'⟩
      have hz : ((m + a ⟨q', hq'⟩ : ℕ) : ZMod q') = 0 :=
        (ZMod.natCast_eq_zero_iff _ q').mpr hdvd
      simpa [Nat.cast_add] using hz
    · intro i hiI
      have hmi_M : m + i ∈ M := htoM i hiI
      rcases smoothPartMod_decomp (by omega : 0 < l) (by omega : 0 < m + i)
          (hM_rough (m + i) hmi_M) with ⟨y, _, hy_eq⟩
      refine ⟨(y : ZMod q'), ?_⟩
      have hcast := congr_arg (fun n : ℕ => (n : ZMod q')) hy_eq
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hcast
      rw [hcast]
      congr 1
      unfold smoothPartMod
      rw [← Finset.prod_attach (primesBelowFinset k), Nat.cast_prod]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      rw [Nat.cast_pow]
      congr 1
      simp [c, ZMod.val_natCast]

/-! ## 8. Hypothesis Bundles, Theorem G, `Track6ACertHyp` version of Corollary 6, & Main classification reduction (companion paper, Theorem 3) -/

/-- Explicit finite short-span certificate hypothesis for short-span local-feasibility searches
(short-span local-feasibility obstruction; discharged purely in `Track6ACertDischarge.lean`).
Note that `k = 5`, `26 ≤ k ≤ 318` (all 27 primes), `86 ≤ k ≤ 1307` (`l = 4`), and `1308 ≤ k ≤ 2184`
(`l = 4`) are ALL already proved **100% unconditionally in-kernel** above! -/
structure Track6ACertHyp : Prop where
  /-- Lemma X infeasibility for `l = 4` on short spans `6 ≤ k ≤ 85` (`logs/exact_l4.log`). -/
  lemmaX_infeasible_four_6_to_85 :
    ∀ k : ℕ, 6 ≤ k → k ≤ 85 → ¬ LemmaXLocallyFeasible 4 k
  /-- Lemma X infeasibility for primes `5 ≤ q ≤ 109` on short spans `6 ≤ k ≤ 25` (`logs/exact_primes.log`). -/
  lemmaX_infeasible_primes_6_to_25 :
    ∀ q : ℕ, Nat.Prime q → 5 ≤ q → q ≤ 109 →
    ∀ k : ℕ, 6 ≤ k → k ≤ 25 → ¬ LemmaXLocallyFeasible q k

/-- Upstream base hypothesis bundle (companion paper, Proposition 7, hypotheses `(H1)`–`(H5)`):
- Hypothesis `(H1)`: lower bound `a > k^l` outside `[4, 9]`;
- Hypothesis `(H2)`: unique cube block `[4, 9]` at `l = 3`;
- Hypothesis `(H3)` & `(H4)`: `k ≤ 2184` for `l = 4`, `k ≤ 318` for primes `q ≥ 5`;
- Hypothesis `(H4)`: `9 ≤ k` and `q ≤ 109` for prime `q ≥ 5`;
- Span `k = 4` one-omitted-term fourth-power exclusion (hypothesis `(H5)` in the companion paper; spans `k = 2` and
  `k = 3` are proved unconditionally in-kernel above). -/
structure Phase45BaseHyp : Prop where
  /-- Hypothesis `(H1)`: lower bound `a > k ^ l` for composite power blocks other than `[4, 9]`. -/
  phase4_lower_bound_R :
    ∀ a b l : ℕ, 3 ≤ l → IsCompositeBlock a b → ¬ (a = 4 ∧ b = 9) →
      IsPerfectPower l (compositeProd a b) → (b - a + 1) ^ l < a
  /-- Hypothesis `(H2)`: `[4, 9]` is the only composite block whose product is a cube (`l = 3`). -/
  phase5_thm1_cubes :
    ∀ a b : ℕ, IsCompositeBlock a b → IsPerfectPower 3 (compositeProd a b) → a = 4 ∧ b = 9
  /-- Hypothesis `(H3)` (`l = 4`): fourth-power composite blocks have span `k ≤ 2184`. -/
  phase5_thm2_span_four :
    ∀ a b : ℕ, IsCompositeBlock a b → IsPerfectPower 4 (compositeProd a b) → b - a + 1 ≤ 2184
  /-- Hypothesis `(H4)` (`q ≥ 5` prime): `9 ≤ k ≤ 318` and `q ≤ 109`. -/
  phase5_thm2_3_primes :
    ∀ a b q : ℕ, Nat.Prime q → 5 ≤ q → IsCompositeBlock a b →
      IsPerfectPower q (compositeProd a b) →
      9 ≤ b - a + 1 ∧ b - a + 1 ≤ 318 ∧ q ≤ 109
  /-- Hypothesis `(H5)`: no composite block of span `4` has a fourth-power product. -/
  span4_no_fourth_power :
    ∀ a : ℕ, IsCompositeBlock a (a + 3) → ¬ IsPerfectPower 4 (compositeProd a (a + 3))

/-- **Theorem G (`theoremG_deleted_coprime_transfer`, companion paper Theorem 5)**:
Assume `Track6ACertHyp`.
Let `(q = 4 ∧ 5 ≤ k ≤ 2184)` or `(Nat.Prime q ∧ 5 ≤ q ≤ 109 ∧ 5 ≤ k ≤ 318)`. For EVERY `m > k ^ q`
and EVERY interior `< k`-rough subset `T ⊆ [m + 1, m + k - 2]`, the remaining product
`∏ x ∈ [m, m + k - 1] \ T, x` is NOT a perfect `q`-th power! -/
theorem theoremG_deleted_coprime_transfer (h6a : Track6ACertHyp) {q m k : ℕ} {T : Finset ℕ}
    (hqk : (q = 4 ∧ 5 ≤ k ∧ k ≤ 2184) ∨ (Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318))
    (hm : k ^ q < m) :
    ¬ IsRoughDeletedPowerWindow q m k T := by
  rcases hqk with ⟨rfl, hk5, hk2184⟩ | ⟨hq, hq5, hq109, hk5, hk318⟩
  · by_cases hk_eq5 : k = 5
    · subst hk_eq5; exact no_rough_deleted_power_span_5 (by decide) hm
    · by_cases hk85 : k ≤ 85
      · intro hw
        exact h6a.lemmaX_infeasible_four_6_to_85 k (by omega) hk85
          (lemmaX_sound_for_rough_deleted (by decide) (by omega) hm hw)
      · by_cases hk1307 : k ≤ 1307
        · exact corP1_excludes_four_86_to_1307 (by omega) hk1307 m hm T
        · exact corC4_excludes_four_1308_to_2184 (by omega) hk2184 m hm T
  · by_cases hk_eq5 : k = 5
    · subst hk_eq5; exact no_rough_deleted_power_span_5 (by omega) hm
    · by_cases hk25 : k ≤ 25
      · intro hw
        exact h6a.lemmaX_infeasible_primes_6_to_25 q hq hq5 hq109 k (by omega) hk25
          (lemmaX_sound_for_rough_deleted (by omega) (by omega) hm hw)
      · exact corP1_excludes_all_primes_26_to_318 hq hq5 hq109 (by omega) hk318 m hm T

/-- **`Track6ACertHyp` version of the companion paper’s Corollary 6 (`theorem4_no_q_power_block`)**:
Assume `Track6ACertHyp`.
Let `(q = 4 ∧ 5 ≤ k ≤ 2184)` or `(Nat.Prime q ∧ 5 ≤ q ≤ 109 ∧ 5 ≤ k ≤ 318)`. There is NO composite
block `[a, b]` of span `k = b - a + 1` with `k ^ q < a` whose product `compositeProd a b` is a
perfect `q`-th power. -/
theorem theorem4_no_q_power_block (h6a : Track6ACertHyp) {q a b k : ℕ}
    (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1)
    (hqk : (q = 4 ∧ 5 ≤ k ∧ k ≤ 2184) ∨ (Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318))
    (hm : k ^ q < a) :
    ¬ IsPerfectPower q (compositeProd a b) := by
  intro hpow
  have hq_ge4 : 4 ≤ q := by rcases hqk with ⟨rfl, _⟩ | ⟨_, hq5, _⟩ <;> omega
  have hk_ge5 : 5 ≤ k := by rcases hqk with ⟨_, hk5, _⟩ | ⟨_, _, _, hk5, _⟩ <;> exact hk5
  have hk_le_kq : k ≤ k ^ q := by
    calc
      k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ q := Nat.pow_le_pow_right (by omega) (by omega)
  have hw := compositeBlock_to_roughDeletedWindow hblk hk_eq (by omega) hpow
  exact theoremG_deleted_coprime_transfer h6a hqk hm hw

/-- **Main classification reduction (`theorem5_unique_composite_power_all_l_ge_3`,
companion paper, Theorem 3)**:
Assume `Phase45BaseHyp` and `Track6ACertHyp`.
For EVERY `l ≥ 3` and EVERY composite block `[a, b]` (`IsComposite a ∧ IsComposite b ∧ a < b`),
`compositeProd a b` is a perfect `l`-th power if and only if **`a = 4 ∧ b = 9 ∧ l = 3`**
(`4 * 6 * 8 * 9 = 1728 = 12 ^ 3`)! -/
theorem theorem5_unique_composite_power_all_l_ge_3
    (h45 : Phase45BaseHyp) (h6a : Track6ACertHyp)
    {a b l : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 := by
  constructor
  · intro hpow
    by_cases h49 : a = 4 ∧ b = 9
    · rcases h49 with ⟨rfl, rfl⟩
      rw [compositeProd_4_9] at hpow
      exact ⟨rfl, rfl, eq_three_of_isPerfectPower_1728 hl hpow⟩
    · exfalso
      rcases power_exponent_reduction hl hpow with ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨q, hq_prime, hq5, _, hq_pow⟩
      · exact h49 (h45.phase5_thm1_cubes a b hblk h3)
      · let k := b - a + 1
        have hab : a < b := hblk.2.2
        have hk2 : 2 ≤ k := by omega
        by_cases hk_eq2 : k = 2
        · have hb_eq : b = a + 1 := by omega
          subst hb_eq
          exact no_composite_power_span_2 (by decide) hblk h4
        · by_cases hk_eq3 : k = 3
          · have hb_eq : b = a + 2 := by omega
            subst hb_eq
            exact no_composite_even_power_span_3 (by decide) ⟨2, rfl⟩ hblk h4
          · by_cases hk_eq4 : k = 4
            · have hb_eq : b = a + 3 := by omega
              subst hb_eq
              exact h45.span4_no_fourth_power a hblk h4
            · have hk5 : 5 ≤ k := by omega
              have hk2184 : k ≤ 2184 := h45.phase5_thm2_span_four a b hblk h4
              have hm_gt : k ^ 4 < a := h45.phase4_lower_bound_R a b 4 (by decide) hblk h49 h4
              exact theorem4_no_q_power_block h6a hblk rfl (Or.inl ⟨rfl, hk5, hk2184⟩) hm_gt h4
      · let k := b - a + 1
        rcases h45.phase5_thm2_3_primes a b q hq_prime hq5 hblk hq_pow with ⟨hk9, hk318, hq109⟩
        have hm_gt : k ^ q < a := h45.phase4_lower_bound_R a b q (by omega) hblk h49 hq_pow
        exact theorem4_no_q_power_block h6a hblk rfl
          (Or.inr ⟨hq_prime, hq5, hq109, by omega, hk318⟩) hm_gt hq_pow
  · rintro ⟨rfl, rfl, rfl⟩
    rw [compositeProd_4_9]
    exact ⟨12, by decide⟩

/-- Combined biconditional form of Main classification reduction (`(∃ m, compositeProd a b = m ^ l) ∧ 3 ≤ l`). -/
theorem theorem5_biconditional_all_blocks
    (h45 : Phase45BaseHyp) (h6a : Track6ACertHyp)
    {a b l : ℕ} (hblk : IsCompositeBlock a b) :
    (∃ m : ℕ, compositeProd a b = m ^ l) ∧ 3 ≤ l ↔ a = 4 ∧ b = 9 ∧ l = 3 := by
  constructor
  · rintro ⟨⟨m, hm⟩, hl⟩
    exact (theorem5_unique_composite_power_all_l_ge_3 h45 h6a hl hblk).mp ⟨m, hm.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨⟨12, by rw [compositeProd_4_9]; decide⟩, by decide⟩

/-- **Interval Form of Main classification reduction (`theorem5_interval_form`)**:
Assume `Phase45BaseHyp` and `Track6ACertHyp`. For natural numbers `u, v, l` with
`2 ≤ (compositesFinset u v).card`, `compositeProd u v` is a perfect `l`-th power with
`l ≥ 3` iff `compositesIn u v = [4, 6, 8, 9]` and `l = 3`. -/
theorem theorem5_interval_form
    (h45 : Phase45BaseHyp) (h6a : Track6ACertHyp)
    {u v l : ℕ} (hcard : 2 ≤ (compositesFinset u v).card) :
    IsPerfectPower l (compositeProd u v) ∧ 3 ≤ l ↔
      compositesIn u v = [4, 6, 8, 9] ∧ l = 3 := by
  rcases interval_trim_to_compositeBlock hcard with ⟨a, b, _, _, hblk, _, hlist_eq, hprod_eq⟩
  constructor
  · rintro ⟨hpow, hl⟩
    rw [hprod_eq] at hpow
    rcases (theorem5_unique_composite_power_all_l_ge_3 h45 h6a hl hblk).mp hpow with
      ⟨rfl, rfl, rfl⟩
    rw [hlist_eq, compositesIn_4_9]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hlist, rfl⟩
    rw [← compositesIn_prod, hlist]
    exact ⟨⟨12, by decide⟩, by decide⟩

/-- **Interval Endpoint Characterization for `2 ≤ u ≤ v` (`theorem5_interval_endpoints`)**:
Assume `Phase45BaseHyp` and `Track6ACertHyp`.
Note `10 = 2 * 5` is composite, so among `2 ≤ u ≤ v` containing `≥ 2` composites,
`IsPerfectPower l (compositeProd u v) ∧ 3 ≤ l ↔ (u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 9 ∧ l = 3`. -/
theorem theorem5_interval_endpoints
    (h45 : Phase45BaseHyp) (h6a : Track6ACertHyp)
    {u v l : ℕ} (hu2 : 2 ≤ u) (huv : u ≤ v) (hcard : 2 ≤ (compositesFinset u v).card) :
    IsPerfectPower l (compositeProd u v) ∧ 3 ≤ l ↔
      (u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 9 ∧ l = 3 := by
  rw [theorem5_interval_form h45 h6a hcard, compositesIn_eq_4_6_8_9_iff_two_le hu2 huv, and_assoc]

end ConsecutiveComposites
