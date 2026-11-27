module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ConsecutiveComposites.BhSharpnessAndBajnok

/-!
# 100% Unconditional Pure-Kernel Discharge of `Track6ACertHyp` (Making Theorems G & 4 Unconditional!)

Discharges BOTH fields of `Track6ACertHyp` (`SpanExclusionsAndMain.lean`) **100% unconditionally
inside Lean 4's pure kernel** (zero `sorry`, zero `native_decide`, zero `set_option`, standard
3 axioms only):
1. **Unique-Multiple Vanishing (`(F3)`) & Unified Packing Bounds**:
   - `lemmaX_col_zero_of_not_class` and `lemmaX_col_zero_of_card_le_one`: when `a p % p + p ≥ k`,
     `c i p = 0` for all `i ∈ lemmaXActiveSet k a`.
   - Combining `σ((ZMod 4)^3, 3) = 4` (`BhSharpnessAndBajnok.lean`) with `nu_three_le_four_of_five_le`
     gives `[1, 2, 3, 4]` for `j ≤ 3` across **ALL** `l ≥ 4`!
2. **Compact Pure-Kernel `Stage1Cert`/`Stage2Cert` Verifier (`753` Stage-1 + `847` Stage-2 =
   `1,600` constructor nodes across `78` spans)**:
   - Discharges `k = 8` for all 23 primes `17 ≤ q ≤ 109` (`certX1_k8_nu17`);
   - Discharges ALL 17 spans `9 ≤ k ≤ 25` simultaneously for **ALL** `l ≥ 4` (including `l = 4`
     and every prime `q ≥ 5`, unbounded!) using only `j ≤ 3` (`certsX1_9_to_25`);
   - Discharges ALL 60 spans `26 ≤ k ≤ 85` for `l = 4` (`certsX1_26_to_85`).
3. **Pure-Kernel Euler-Criterion `(X3)` Sieve**:
   - Discharges `k = 6` across ALL 27 primes `5 ≤ q ≤ 109` (`lemmaX_infeasible_primes_6`);
   - Discharges `k = 8` across `l ∈ {4, 5, 7, 11, 13}` (`lemmaX_infeasible_four_8`,
     `lemmaX_infeasible_primes_5_to_13_8`).
4. **Unconditional Headline Corollaries**:
   - `track6ACertHyp_proved : Track6ACertHyp`
   - `theoremG_unconditional`: **Theorem G (`10,658 / 10,658` pairs = `100%` in pure kernel!)**
   - `theorem4_unconditional`: **Theorem 4 (`100%` in pure kernel!)**
   - `theorem5_*_from_phase45`: **Main classification reduction depending ONLY on `Phase45BaseHyp`**
     (zero finite-box external certificates!). -/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. `(F3)` Unique-Multiple Column Vanishing & List Primitives -/

/-- Outside `p`'s residue class (`i % p ≠ a p % p`), `c i p = 0` in any `LemmaXLocallyFeasible` witness. -/
theorem lemmaX_col_zero_of_not_class {l k : ℕ}
    {a : primesBelowFinset k → ℕ} {c : ℕ → primesBelowFinset k → ZMod l}
    (hval : ∀ i ∈ Finset.range k, ∀ p : primesBelowFinset k, i ≠ a p →
      c i p = ((Int.natAbs ((i : ℤ) - (a p : ℤ))).factorization p.1 : ZMod l))
    {i : ℕ} (hi : i < k) (p : primesBelowFinset k) (hmod : i % p.1 ≠ a p % p.1) :
    c i p = 0 := by
  have hne : i ≠ a p := fun h => hmod (by rw [h])
  rw [hval i (Finset.mem_range.mpr hi) p hne]
  have hp : Nat.Prime p.1 := (mem_primesBelowFinset.mp p.2).2
  have hndvd : ¬ (p.1 ∣ Int.natAbs ((i : ℤ) - (a p : ℤ))) := by
    intro hdvd
    have hzdvd : (p.1 : ℤ) ∣ (i : ℤ) - (a p : ℤ) := Int.natCast_dvd.mpr hdvd
    rcases hzdvd with ⟨t, ht⟩
    have heq : (i : ℤ) = (a p : ℤ) + (p.1 : ℤ) * t := by linarith
    have hm1 : (i : ℤ) % (p.1 : ℤ) = (a p : ℤ) % (p.1 : ℤ) := by
      rw [heq, Int.add_mul_emod_self_left]
    have hmod_nat : i % p.1 = a p % p.1 := by exact_mod_cast hm1
    exact hmod hmod_nat
  rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
  simp

/-- **`(F3)` Unique-Multiple Vanishing**: when `a p % p + p ≥ k`, at most one `i < k` satisfies
`i % p = a p % p`, so column-sum vanishing forces `c i p = 0` for EVERY `i ∈ lemmaXActiveSet k a`. -/
theorem lemmaX_col_zero_of_card_le_one {l k : ℕ}
    {a : primesBelowFinset k → ℕ} {c : ℕ → primesBelowFinset k → ZMod l}
    (hval : ∀ i ∈ Finset.range k, ∀ p : primesBelowFinset k, i ≠ a p →
      c i p = ((Int.natAbs ((i : ℤ) - (a p : ℤ))).factorization p.1 : ZMod l))
    (hcol : ∀ p : primesBelowFinset k, ∑ i ∈ lemmaXActiveSet k a, c i p = 0)
    (p : primesBelowFinset k) (hge : k ≤ a p % p.1 + p.1) :
    ∀ i ∈ lemmaXActiveSet k a, c i p = 0 := by
  intro i hi
  have hik : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  by_cases hmod : i % p.1 = a p % p.1
  · have hp_pos : 0 < p.1 := (mem_primesBelowFinset.mp p.2).2.pos
    have hr_lt : a p % p.1 < p.1 := Nat.mod_lt _ hp_pos
    have hi_eq : i = a p % p.1 := by
      have hdiv := Nat.div_add_mod i p.1
      by_cases hq0 : i / p.1 = 0
      · rw [hq0, mul_zero, zero_add] at hdiv; omega
      · have hq1 : 1 ≤ i / p.1 := Nat.pos_of_ne_zero hq0
        have hmul : p.1 * 1 ≤ p.1 * (i / p.1) := Nat.mul_le_mul_left p.1 hq1
        rw [mul_one] at hmul
        omega
    have hsum := hcol p
    rw [← Finset.add_sum_erase _ _ hi] at hsum
    have herase : ∑ j ∈ (lemmaXActiveSet k a).erase i, c j p = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hj_lt : j < k := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1
      apply lemmaX_col_zero_of_not_class hval hj_lt p
      intro hj_mod
      apply hj_ne
      have hdiv := Nat.div_add_mod j p.1
      by_cases hq0 : j / p.1 = 0
      · rw [hq0, mul_zero, zero_add] at hdiv; omega
      · have hq1 : 1 ≤ j / p.1 := Nat.pos_of_ne_zero hq0
        have hmul : p.1 * 1 ≤ p.1 * (j / p.1) := Nat.mul_le_mul_left p.1 hq1
        rw [mul_one] at hmul
        omega
    rw [herase, add_zero] at hsum
    exact hsum
  · exact lemmaX_col_zero_of_not_class hval hik p hmod

/-! ## 2. Compact Pure-Kernel `Stage1Cert` / `Stage2Cert` Verifier & Soundness -/

/-- Stage-2 bad-residue splitting certificate (`L` = direct leaf, `S p mh bad good` = split on `p`). -/
inductive Stage2Cert where
  | L
  | S (p mh : ℕ) (bad : List (ℕ × Stage2Cert)) (good : Stage2Cert)

/-- Stage-1 residue branching + subset-selection certificate (`C` = enter Stage 2, `B` = branch on `p`). -/
inductive Stage1Cert where
  | C (S : List ℕ) (onlyP2 : Bool) (c : Stage2Cert)
  | B (p : ℕ) (children : List Stage1Cert)

def listMemNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => fastEq x y || listMemNat x ys

theorem listMemNat_iff {x : ℕ} : ∀ {l : List ℕ}, listMemNat x l = true ↔ x ∈ l
  | [] => by simp [listMemNat]
  | y :: ys => by
    simp only [listMemNat, Bool.or_eq_true, fastEq_iff, listMemNat_iff, List.mem_cons]

def listNodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !listMemNat x xs && listNodupNat xs

theorem listNodupNat_sound : ∀ {l : List ℕ}, listNodupNat l = true → l.Nodup
  | [] => fun _ => List.nodup_nil
  | x :: xs => fun h => by
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hx => ?_, listNodupNat_sound h.2⟩
    rw [listMemNat_iff.mpr hx] at h
    exact Bool.false_ne_true h.1.symm

def assignedLookup (p : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (q, r) :: rest => if fastEq p q then some r else assignedLookup p rest

theorem assignedLookup_some_mem {p r : ℕ} :
    ∀ {asgn : List (ℕ × ℕ)}, assignedLookup p asgn = some r → (p, r) ∈ asgn
  | [] => fun h => by simp [assignedLookup] at h
  | (q, r0) :: rest => fun h => by
    unfold assignedLookup at h
    by_cases hpq : fastEq p q
    · rw [hpq] at h; simp only [↓reduceIte, Option.some.injEq] at h
      rw [fastEq_iff.mp hpq, h]
      exact List.mem_cons_self
    · rw [Bool.eq_false_iff.mpr hpq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (assignedLookup_some_mem h)

def hitCountGe2 (k p r : ℕ) (A : List ℕ) : ℕ :=
  if fastLt (r + p) k then (A.filter (fun i => fastEq (i % p) r)).length else 0

def maxHitAux (k p : ℕ) (A : List ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => max (hitCountGe2 k p (x % p) A) (maxHitAux k p A xs)

def maxHitGe2 (k p : ℕ) (A : List ℕ) : ℕ :=
  maxHitAux k p A A

private theorem hitCountGe2_le_maxHitAux (k p r : ℕ) (A : List ℕ) :
    ∀ {xs : List ℕ}, (∃ x ∈ xs, x % p = r) → hitCountGe2 k p r A ≤ maxHitAux k p A xs
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: xs, ⟨y, hy, hyr⟩ => by
    unfold maxHitAux
    rcases List.mem_cons.mp hy with rfl | hys
    · rw [hyr]; exact le_max_left _ _
    · exact le_trans (hitCountGe2_le_maxHitAux k p r A ⟨y, hys, hyr⟩) (le_max_right _ _)

theorem hitCountGe2_le_maxHitGe2 (k p r : ℕ) (A : List ℕ) :
    hitCountGe2 k p r A ≤ maxHitGe2 k p A := by
  by_cases hex : ∃ x ∈ A, x % p = r
  · exact hitCountGe2_le_maxHitAux k p r A hex
  · push Not at hex
    unfold hitCountGe2
    split_ifs with hlt
    · have hemp : A.filter (fun i => fastEq (i % p) r) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [fastEq_iff, hex x hx]
      rw [hemp]; simp
    · exact Nat.zero_le _

def sumMaxHitGe2 (k : ℕ) (A : List ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => maxHitGe2 k p A + sumMaxHitGe2 k A ps

def checkBadCover (k p mh : ℕ) (A : List ℕ) (badR : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    let r := x % p
    (if fastLt (r + p) k then
      (listMemNat r badR || fastLt (hitCountGe2 k p r A) mh)
     else true) && checkBadCover k p mh A badR xs

private theorem checkBadCover_sound {k p mh : ℕ} {A badR : List ℕ} (hmh : 1 ≤ mh) :
    ∀ {xs : List ℕ}, checkBadCover k p mh A badR xs = true →
      ∀ x ∈ xs, x % p ∉ badR → hitCountGe2 k p (x % p) A < mh
  | [], _, _, hx, _ => absurd hx List.not_mem_nil
  | y :: ys, h, x, hx, hnot => by
    unfold checkBadCover at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hys
    · have h1 := h.1
      by_cases hlt : fastLt (x % p + p) k
      · rw [hlt] at h1
        simp only [↓reduceIte, Bool.or_eq_true, listMemNat_iff, fastLt_iff] at h1
        rcases h1 with hmem | hlt_mh
        · exact absurd hmem hnot
        · exact hlt_mh
      · unfold hitCountGe2
        rw [Bool.eq_false_iff.mpr hlt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
    · exact checkBadCover_sound hmh h.2 x hys hnot

def listEraseNat (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | q :: qs => if fastEq p q then listEraseNat p qs else q :: listEraseNat p qs

theorem mem_listEraseNat {p q : ℕ} :
    ∀ {U : List ℕ}, q ∈ listEraseNat p U ↔ q ∈ U ∧ q ≠ p
  | [] => by simp [listEraseNat]
  | x :: xs => by
    unfold listEraseNat
    by_cases hpx : fastEq p x
    · rw [hpx]; simp only [↓reduceIte, mem_listEraseNat, List.mem_cons]
      have heq := fastEq_iff.mp hpx
      subst heq
      constructor
      · rintro ⟨hq, hne⟩; exact ⟨Or.inr hq, hne⟩
      · rintro ⟨rfl | hq, hne⟩
        · exact absurd rfl hne
        · exact ⟨hq, hne⟩
    · rw [Bool.eq_false_iff.mpr hpx]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_listEraseNat]
      have hne : p ≠ x := fastEq_eq_false_iff.mp (Bool.eq_false_iff.mpr hpx)
      constructor
      · rintro (rfl | ⟨hq, hqp⟩)
        · exact ⟨Or.inl rfl, hne.symm⟩
        · exact ⟨Or.inr hq, hqp⟩
      · rintro ⟨rfl | hq, hqp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hq, hqp⟩

def checkStage2 (k : ℕ) (A U : List ℕ) (bound : ℕ) : Stage2Cert → Bool
  | .L => fastLt bound (A.length - sumMaxHitGe2 k A U)
  | .S p mh bad good =>
    listMemNat p U && fastLt 0 mh &&
    checkBadCover k p mh A (bad.map Prod.fst) A &&
    let U' := listEraseNat p U
    checkStage2 k A U' (bound + (mh - 1)) good &&
    checkBadList k p A U' bound bad
where
  checkBadList (k p : ℕ) (A U' : List ℕ) (bound : ℕ) : List (ℕ × Stage2Cert) → Bool
  | [] => true
  | (r, c) :: rest =>
    checkStage2 k (A.filter (fun i => !fastEq (i % p) r)) U' bound c &&
    checkBadList k p A U' bound rest

/-- Surviving positions of `A` after removing every `p ∈ U` with `N_p(r_p) ≥ 2` (`r_p + p < k`). -/
def survList (k : ℕ) (res : ℕ → ℕ) (A U : List ℕ) : List ℕ :=
  A.filter (fun i => U.all (fun p => !(fastLt (res p + p) k && fastEq (i % p) (res p))))

private theorem filter_length_add_not (A : List ℕ) (f : ℕ → Bool) :
    (A.filter f).length + (A.filter (fun i => !f i)).length = A.length := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    cases hfx : f x <;> simp [hfx] <;> omega

private theorem filter_sub_length {A : List ℕ} {f g : ℕ → Bool}
    (h : ∀ x ∈ A, f x = true → g x = true) :
    (A.filter f).length ≤ (A.filter g).length := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    by_cases hfx : f x = true
    · have hgx : g x = true := h x List.mem_cons_self hfx
      simp [hfx, hgx]
      exact ih'
    · have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
      cases hgx : g x <;> simp [hfx', hgx] <;> omega

private theorem survList_cons_ge (k : ℕ) (res : ℕ → ℕ) (A : List ℕ) (p : ℕ) (ps : List ℕ) :
    (survList k res A ps).length - hitCountGe2 k p (res p) A ≤
      (survList k res A (p :: ps)).length := by
  unfold survList
  let P := fun i => ps.all (fun q => !(fastLt (res q + q) k && fastEq (i % q) (res q)))
  let Q := fun i => !(fastLt (res p + p) k && fastEq (i % p) (res p))
  have heq : A.filter (fun i => (p :: ps).all (fun q => !(fastLt (res q + q) k && fastEq (i % q) (res q)))) =
      (A.filter P).filter Q := by
    rw [List.filter_filter]
    refine List.filter_congr (fun i _ => ?_)
    simp [P, Q]
  rw [heq]
  have hsplit := filter_length_add_not (A.filter P) Q
  have hdrop : ((A.filter P).filter (fun i => !Q i)).length ≤ hitCountGe2 k p (res p) A := by
    rw [List.filter_filter]
    unfold hitCountGe2
    by_cases hlt : fastLt (res p + p) k
    · rw [hlt]; simp only [↓reduceIte]
      apply filter_sub_length
      intro x _ hx
      simp only [Q, Bool.not_not, Bool.and_eq_true] at hx
      exact hx.1.2
    · rw [Bool.eq_false_iff.mpr hlt]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hemp : A.filter (fun i => !Q i && P i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x _
        simp [Q, Bool.eq_false_iff.mpr hlt]
      rw [hemp]; simp
  dsimp only [P] at *
  omega

private theorem survList_leaf_bound (k : ℕ) (res : ℕ → ℕ) (A : List ℕ) :
    ∀ U : List ℕ, A.length - sumMaxHitGe2 k A U ≤ (survList k res A U).length
  | [] => by simp [survList, sumMaxHitGe2]
  | p :: ps => by
    unfold sumMaxHitGe2
    have ih := survList_leaf_bound k res A ps
    have hstep := survList_cons_ge k res A p ps
    have hmh := hitCountGe2_le_maxHitGe2 k p (res p) A
    omega

private theorem survList_erase_ge (k : ℕ) (res : ℕ → ℕ) (A U : List ℕ) (p : ℕ) :
    (survList k res A (listEraseNat p U)).length - hitCountGe2 k p (res p) A ≤
      (survList k res A U).length := by
  have hle : (survList k res A (p :: listEraseNat p U)).length ≤ (survList k res A U).length := by
    unfold survList
    apply filter_sub_length
    intro x _ hx
    rw [List.all_eq_true] at hx ⊢
    intro q hq
    by_cases hqp : q = p
    · subst hqp; exact hx q List.mem_cons_self
    · exact hx q (List.mem_cons_of_mem p (mem_listEraseNat.mpr ⟨hq, hqp⟩))
  exact le_trans (survList_cons_ge k res A p (listEraseNat p U)) hle

private theorem survList_filter_ne_le (k : ℕ) (res : ℕ → ℕ) (A U : List ℕ) (p : ℕ) :
    (survList k res (A.filter (fun i => !fastEq (i % p) (res p))) (listEraseNat p U)).length ≤
      (survList k res A U).length := by
  unfold survList
  rw [List.filter_filter]
  apply filter_sub_length
  intro x _ hx
  rw [Bool.and_eq_true] at hx
  rcases hx with ⟨hx1, hx2⟩
  rw [List.all_eq_true] at hx1 ⊢
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    have hne : fastEq (x % q) (res q) = false := by
      cases h : fastEq (x % q) (res q) <;> simp [h] at hx2 ⊢
    simp [hne]
  · exact hx1 q (mem_listEraseNat.mpr ⟨hq, hqp⟩)

private theorem checkBadList_find {k p : ℕ} {A U' : List ℕ} {bound : ℕ} {r : ℕ}
    {bad : List (ℕ × Stage2Cert)}
    (hbad : checkStage2.checkBadList k p A U' bound bad = true)
    (hmem : r ∈ bad.map Prod.fst) :
    ∃ c : Stage2Cert, (r, c) ∈ bad ∧
      checkStage2 k (A.filter (fun i => !fastEq (i % p) r)) U' bound c = true := by
  induction bad with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨r0, c0⟩
    unfold checkStage2.checkBadList at hbad
    rw [Bool.and_eq_true] at hbad
    simp only [List.map_cons, List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · exact ⟨c0, List.mem_cons_self, hbad.1⟩
    · rcases ih hbad.2 htl with ⟨c, hc_mem, hc_ok⟩
      exact ⟨c, List.mem_cons_of_mem _ hc_mem, hc_ok⟩

/-- **Soundness of `checkStage2` (`checkStage2_sound`, 100% UNCONDITIONAL)**:
Whenever `checkStage2 k A U bound cert = true`, for EVERY residue assignment `res : ℕ → ℕ`,
strictly more than `bound` positions of `A` survive all primes in `U`. -/
theorem checkStage2_sound (k : ℕ) (res : ℕ → ℕ) :
    ∀ (cert : Stage2Cert) (A U : List ℕ) (bound : ℕ),
      checkStage2 k A U bound cert = true →
      bound < (survList k res A U).length
  | .L, A, U, bound, h => by
    unfold checkStage2 at h
    rw [fastLt_iff] at h
    exact lt_of_lt_of_le h (survList_leaf_bound k res A U)
  | .S p mh bad good, A, U, bound, h => by
    unfold checkStage2 at h
    dsimp only at h
    simp only [Bool.and_eq_true, listMemNat_iff, fastLt_iff] at h
    rcases h with ⟨⟨⟨_, hmh_pos⟩, hcov⟩, hgood, hbad⟩
    by_cases hr_bad : res p ∈ bad.map Prod.fst
    · rcases checkBadList_find hbad hr_bad with ⟨c, hc_mem, hc_ok⟩
      have ih_c : bound < (survList k res (A.filter (fun i => !fastEq (i % p) (res p)))
          (listEraseNat p U)).length :=
        checkStage2_sound k res c _ _ _ hc_ok
      exact lt_of_lt_of_le ih_c (survList_filter_ne_le k res A U p)
    · have ih_g : bound + (mh - 1) < (survList k res A (listEraseNat p U)).length :=
        checkStage2_sound k res good _ _ _ hgood
      have hhit_lt : hitCountGe2 k p (res p) A < mh := by
        by_cases hex : ∃ x ∈ A, x % p = res p
        · rcases hex with ⟨x, hxA, hxr⟩
          rw [← hxr]
          exact checkBadCover_sound hmh_pos hcov x hxA (hxr.symm ▸ hr_bad)
        · push Not at hex
          unfold hitCountGe2
          split_ifs with hlt
          · have hemp : A.filter (fun i => fastEq (i % p) (res p)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx; simp [fastEq_iff, hex x hx]
            rw [hemp]; simp; omega
          · omega
      have herase := survList_erase_ge k res A U p
      omega
termination_by cert => sizeOf cert
decreasing_by
  · have hsz : sizeOf c < sizeOf (Stage2Cert.S p mh bad good) := by
      have h1 : sizeOf c < sizeOf (res p, c) := by simp
      have h2 : sizeOf (res p, c) < sizeOf bad := List.sizeOf_lt_of_mem hc_mem
      simp; omega
    exact hsz
  · simp_wf

def primesBelowFast (k : ℕ) : List ℕ :=
  (List.range k).filter isPrimeFast2200

theorem mem_primesBelowFast {k p : ℕ} (hk : k ≤ 2200) :
    p ∈ primesBelowFast k ↔ p ∈ primesBelowFinset k := by
  simp only [primesBelowFast, List.mem_filter, List.mem_range, mem_primesBelowFinset]
  constructor
  · rintro ⟨hpk, hpr⟩; exact ⟨hpk, (isPrimeFast2200_iff (by omega)).mp hpr⟩
  · rintro ⟨hpk, hpr⟩; exact ⟨hpk, (isPrimeFast2200_iff (by omega)).mpr hpr⟩

def isActiveAssigned (k : ℕ) (asgn : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  fastEq i 0 || fastEq i (k - 1) || asgn.any (fun pr => fastEq (i % pr.1) pr.2)

def notKilledAssigned (k : ℕ) (asgn : List (ℕ × ℕ)) (S : List ℕ) (i : ℕ) : Bool :=
  asgn.all (fun pr =>
    listMemNat pr.1 S || !(fastLt (pr.2 + pr.1) k && fastEq (i % pr.1) pr.2))

def checkStage1 (k : ℕ) (nuList : List ℕ) (asgn : List (ℕ × ℕ)) : Stage1Cert → Bool
  | .C S onlyP2 c2 =>
    listNodupNat S &&
    fastLt S.length nuList.length &&
    S.all (fun p => fastLt p k && isPrimeFast2200 p) &&
    let U := (primesBelowFast k).filter (fun p =>
      !listMemNat p S && (assignedLookup p asgn).isNone)
    let bound := nuList.getD S.length 0
    if onlyP2 then
      match assignedLookup 2 asgn with
      | none => false
      | some r2 =>
        let A := (List.range k).filter (fun i =>
          fastEq (i % 2) r2 && notKilledAssigned k asgn S i)
        checkStage2 k A U bound c2
    else
      let A := (List.range k).filter (fun i =>
        isActiveAssigned k asgn i && notKilledAssigned k asgn S i)
      checkStage2 k A U bound c2
  | .B p children =>
    fastLt p k && isPrimeFast2200 p && fastEq children.length p &&
    checkChildren k nuList asgn p 0 children
where
  checkChildren (k : ℕ) (nuList : List ℕ) (asgn : List (ℕ × ℕ)) (p r : ℕ) : List Stage1Cert → Bool
  | [] => true
  | ch :: rest =>
    checkStage1 k nuList ((p, r) :: asgn) ch &&
    checkChildren k nuList asgn p (r + 1) rest

private theorem checkChildren_getElem {k : ℕ} {nuList : List ℕ} {asgn : List (ℕ × ℕ)} {p : ℕ} :
    ∀ (r0 : ℕ) (chs : List Stage1Cert),
      checkStage1.checkChildren k nuList asgn p r0 chs = true →
      ∀ (j : ℕ) (hj : j < chs.length),
        checkStage1 k nuList ((p, r0 + j) :: asgn) chs[j] = true
  | _, [], _, _, hj => by simp at hj
  | r0, ch :: rest, h, 0, _ => by
    unfold checkStage1.checkChildren at h
    rw [Bool.and_eq_true] at h
    simpa using h.1
  | r0, ch :: rest, h, j + 1, hj => by
    unfold checkStage1.checkChildren at h
    rw [Bool.and_eq_true] at h
    have ih := checkChildren_getElem (r0 + 1) rest h.2 j (by simpa using hj)
    have hadd : r0 + 1 + j = r0 + (j + 1) := by omega
    simpa [hadd] using ih

/-- **Soundness of `checkStage1` (`checkStage1_sound`, 100% UNCONDITIONAL)**:
If `checkStage1 k nuList asgn cert = true`, and `(a, c)` satisfies `LemmaXLocallyFeasible l k`
with support bound `|I_S| ≤ nuList.getD S.card 0` for every `S` with `S.card < nuList.length` and
agrees with `asgn` (`a p % p = r` for `(p, r) ∈ asgn`), then `False`! -/
theorem checkStage1_sound {l k : ℕ} (hk2200 : k ≤ 2200) (nuList : List ℕ)
    {a : primesBelowFinset k → ℕ} {c : ℕ → primesBelowFinset k → ZMod l}
    (hval : ∀ i ∈ Finset.range k, ∀ p : primesBelowFinset k, i ≠ a p →
      c i p = ((Int.natAbs ((i : ℤ) - (a p : ℤ))).factorization p.1 : ZMod l))
    (hcol : ∀ p : primesBelowFinset k, ∑ i ∈ lemmaXActiveSet k a, c i p = 0)
    (hnu : ∀ S ⊆ primesBelowFinset k, S.card < nuList.length →
      ((lemmaXActiveSet k a).filter
        (fun i => ∀ p : primesBelowFinset k, p.1 ∉ S → c i p = 0)).card ≤
      nuList.getD S.card 0) :
    ∀ (cert : Stage1Cert) (asgn : List (ℕ × ℕ)),
      (∀ p r, (p, r) ∈ asgn → ∃ hp : p ∈ primesBelowFinset k, a ⟨p, hp⟩ % p = r) →
      checkStage1 k nuList asgn cert = true → False
  | .B p children, asgn, hasgn, h => by
    unfold checkStage1 at h
    simp only [Bool.and_eq_true, fastLt_iff, fastEq_iff] at h
    rcases h with ⟨⟨⟨hpk, hp_fast⟩, hlen⟩, hchs⟩
    have hp_prime : Nat.Prime p := (isPrimeFast2200_iff (by omega)).mp hp_fast
    have hp_mem : p ∈ primesBelowFinset k := mem_primesBelowFinset.mpr ⟨hpk, hp_prime⟩
    let r := a ⟨p, hp_mem⟩ % p
    have hr_lt : r < children.length := by rw [hlen]; exact Nat.mod_lt _ hp_prime.pos
    have hch_ok := checkChildren_getElem 0 children hchs r hr_lt
    simp only [zero_add] at hch_ok
    have hasgn' : ∀ q r', (q, r') ∈ (p, r) :: asgn →
        ∃ hq : q ∈ primesBelowFinset k, a ⟨q, hq⟩ % q = r' := by
      intro q r' hmem
      rcases List.mem_cons.mp hmem with hhead | htl
      · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
        exact ⟨hp_mem, rfl⟩
      · exact hasgn q r' htl
    exact checkStage1_sound hk2200 nuList hval hcol hnu children[r] ((p, r) :: asgn) hasgn' hch_ok
  | .C S onlyP2 c2, asgn, hasgn, h => by
    unfold checkStage1 at h
    simp only [Bool.and_eq_true, fastLt_iff] at h
    rcases h with ⟨⟨⟨hS_nodup_b, hS_len⟩, hS_primes⟩, hrest⟩
    have hS_nodup : S.Nodup := listNodupNat_sound hS_nodup_b
    let Sfin : Finset ℕ := S.toFinset
    have hSfin_card : Sfin.card = S.length := List.toFinset_card_of_nodup hS_nodup
    have hSfin_sub : Sfin ⊆ primesBelowFinset k := by
      intro p hp
      rw [List.mem_toFinset] at hp
      have hp' := List.all_eq_true.mp hS_primes p hp
      simp only [Bool.and_eq_true, fastLt_iff] at hp'
      exact mem_primesBelowFinset.mpr ⟨hp'.1, (isPrimeFast2200_iff (by omega)).mp hp'.2⟩
    let res : ℕ → ℕ := fun p =>
      if hp : p ∈ primesBelowFinset k then a ⟨p, hp⟩ % p else 0
    let U := (primesBelowFast k).filter (fun p =>
      !listMemNat p S && (assignedLookup p asgn).isNone)
    let bound := nuList.getD S.length 0
    have hkill : ∀ A : List ℕ, A.Nodup →
        (∀ i ∈ A, i ∈ lemmaXActiveSet k a ∧ notKilledAssigned k asgn S i = true) →
        checkStage2 k A U bound c2 = true → False := by
      intro A hA_nodup hA_inv h2
      have hgt : bound < (survList k res A U).length := checkStage2_sound k res c2 A U bound h2
      have hsurv_nodup : (survList k res A U).Nodup := hA_nodup.filter _
      have hsub : (survList k res A U).toFinset ⊆
          (lemmaXActiveSet k a).filter
            (fun i => ∀ p : primesBelowFinset k, p.1 ∉ Sfin → c i p = 0) := by
        intro i hi
        rw [List.mem_toFinset] at hi
        rcases List.mem_filter.mp hi with ⟨hiA, hiU⟩
        rcases hA_inv i hiA with ⟨hiAct, hiAsgn⟩
        rw [Finset.mem_filter]
        refine ⟨hiAct, fun p hpS => ?_⟩
        have hp_notS : listMemNat p.1 S = false := by
          apply Bool.eq_false_iff.mpr
          intro ht; exact hpS (List.mem_toFinset.mpr (listMemNat_iff.mp ht))
        cases hlook : assignedLookup p.1 asgn with
        | some r =>
          have hmem_asgn : (p.1, r) ∈ asgn := assignedLookup_some_mem hlook
          rcases hasgn p.1 r hmem_asgn with ⟨hp_mem', hreq⟩
          have hr_eq : a p % p.1 = r := by
            have : (⟨p.1, hp_mem'⟩ : primesBelowFinset k) = p := Subtype.ext rfl
            rwa [this] at hreq
          have hall := List.all_eq_true.mp hiAsgn (p.1, r) hmem_asgn
          simp only [Bool.or_eq_true, hp_notS, Bool.false_eq_true, false_or,
            Bool.not_eq_true', Bool.and_eq_false_iff] at hall
          by_cases hlt : r + p.1 < k
          · have hne : i % p.1 ≠ r := by
              rcases hall with h1 | h2
              · exact absurd (fastLt_iff.mpr hlt) (by rw [h1]; decide)
              · exact fastEq_eq_false_iff.mp h2
            exact lemmaX_col_zero_of_not_class hval
              (Finset.mem_range.mp (Finset.mem_filter.mp hiAct).1) p (hr_eq.symm ▸ hne)
          · exact lemmaX_col_zero_of_card_le_one hval hcol p (by omega) i hiAct
        | none =>
          have hpU : p.1 ∈ U := by
            rw [List.mem_filter]
            exact ⟨(mem_primesBelowFast hk2200).mpr p.2, by simp [hp_notS, hlook]⟩
          have hU_p := List.all_eq_true.mp hiU p.1 hpU
          have hres_p : res p.1 = a p % p.1 := by simp [res, p.2]
          rw [hres_p] at hU_p
          by_cases hlt : a p % p.1 + p.1 < k
          · have hne : i % p.1 ≠ a p % p.1 := by
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hU_p
              rcases hU_p with h1 | h2
              · exact absurd (fastLt_iff.mpr hlt) (by rw [h1]; decide)
              · exact fastEq_eq_false_iff.mp h2
            exact lemmaX_col_zero_of_not_class hval
              (Finset.mem_range.mp (Finset.mem_filter.mp hiAct).1) p hne
          · exact lemmaX_col_zero_of_card_le_one hval hcol p (by omega) i hiAct
      have hcard_le : (survList k res A U).length ≤ bound := by
        rw [← List.toFinset_card_of_nodup hsurv_nodup]
        have h1 := Finset.card_le_card hsub
        have h2 := hnu Sfin hSfin_sub (by omega)
        rw [hSfin_card] at h2
        exact le_trans h1 h2
      omega
    cases onlyP2 with
    | true =>
      cases hlook2 : assignedLookup 2 asgn with
      | none => rw [hlook2] at hrest; simp at hrest
      | some r2 =>
        rw [hlook2] at hrest
        rcases hasgn 2 r2 (assignedLookup_some_mem hlook2) with ⟨h2mem, hr2_eq⟩
        apply hkill ((List.range k).filter (fun i => fastEq (i % 2) r2 && notKilledAssigned k asgn S i))
          (List.nodup_range.filter _) _ hrest
        intro i hi
        rcases List.mem_filter.mp hi with ⟨hi_r, hi_c⟩
        rw [Bool.and_eq_true, fastEq_iff] at hi_c
        refine ⟨?_, hi_c.2⟩
        rw [lemmaXActiveSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨List.mem_range.mp hi_r, Or.inr (Or.inr ⟨⟨2, h2mem⟩, hi_c.1.trans hr2_eq.symm⟩)⟩
    | false =>
      apply hkill ((List.range k).filter (fun i => isActiveAssigned k asgn i && notKilledAssigned k asgn S i))
        (List.nodup_range.filter _) _ hrest
      intro i hi
      rcases List.mem_filter.mp hi with ⟨hi_r, hi_c⟩
      rw [Bool.and_eq_true] at hi_c
      refine ⟨?_, hi_c.2⟩
      rw [lemmaXActiveSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨List.mem_range.mp hi_r, ?_⟩
      unfold isActiveAssigned at hi_c
      simp only [Bool.or_eq_true, fastEq_iff, List.any_eq_true] at hi_c
      rcases hi_c.1 with (rfl | rfl) | ⟨⟨p, r⟩, hpr_mem, hmod⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases hasgn p r hpr_mem with ⟨hp_mem, hr_eq⟩
        exact Or.inr (Or.inr ⟨⟨p, hp_mem⟩, hmod.trans hr_eq.symm⟩)
termination_by cert => sizeOf cert
decreasing_by
  have h1 : sizeOf children[r] < sizeOf children := List.sizeOf_lt_of_mem (List.getElem_mem hr_lt)
  dsimp only [r] at h1
  simp only [Stage1Cert.B.sizeOf_spec]
  omega

/-! ## 3. Compact `Stage1Cert` Witnesses (`753` Stage-1 + `847` Stage-2 = `1,600` Nodes Covering 78 Spans!) -/

def certX1_k8_nu17 : Stage1Cert := (.B 2 [(.B 3 [(.B 5 [(.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.B 7 [(.C [2, 3, 5, 7] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 3] false .L), (.B 7 [(.C [2, 3, 5, 7] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2] false .L), (.C [2, 3] false .L), (.C [2] false .L), (.C [2, 3] false .L)]), (.B 7 [(.C [2, 3, 5, 7] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2] false .L), (.C [2, 3] false .L), (.C [2] false .L), (.C [2, 3] false .L)]), (.C [2] false .L), (.C [2, 3] false .L)]), (.B 5 [(.B 7 [(.C [2, 3, 5, 7] false .L), (.C [] false .L), (.C [2] false .L), (.C [] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2] false .L)]), (.C [2, 3, 5] false .L), (.B 7 [(.C [2, 3, 5, 7] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2] false .L)]), (.C [2] false .L), (.C [2, 3] false .L)])]), (.B 3 [(.B 5 [(.B 7 [(.C [2, 3, 5, 7] false .L), (.C [2, 3] false .L), (.C [2] false .L), (.C [2, 3] false .L), (.C [2] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.B 7 [(.C [2, 3, 5, 7] false .L), (.C [2, 3] false .L), (.C [2] false .L), (.C [2, 3] false .L), (.C [2] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2] false .L)]), (.B 5 [(.B 7 [(.C [2, 3, 5, 7] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.B 5 [(.B 7 [(.C [2, 3, 5, 7] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2] false .L)]), (.C [2, 3, 5] false .L), (.B 7 [(.C [2, 3, 5, 7] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2] false .L), (.C [] false .L), (.C [2] false .L), (.C [] false .L)]), (.C [2, 3] false .L), (.C [2] false .L)])])])

def certsX1_9_to_25 : List (ℕ × Stage1Cert) := [
  (9, (.B 2 [(.B 3 [(.B 5 [(.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)])]), (.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2, 3, 5] false .L), (.C [2] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2] false .L)])])])),
  (10, (.B 2 [(.B 3 [(.B 5 [(.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L)]), (.C [2, 3] false .L), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2, 3] false .L)])]), (.B 3 [(.B 5 [(.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 3] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L)]), (.C [2, 3] false .L)])])),
  (11, (.B 2 [(.B 3 [(.C [2, 3] false .L), (.C [2, 3] false .L), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2] false .L), (.C [2] false .L), (.C [2, 3] false .L)])]), (.B 3 [(.C [2, 3] false (.S 5 3 [(0, .L)] .L)), (.C [2, 3] false (.S 5 3 [(0, .L)] .L)), (.C [2, 3] false .L)])])),
  (12, (.B 2 [(.B 3 [(.B 5 [(.C [2, 3] false .L), (.C [2] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 3, 5] false (.S 7 2 [(4, .L)] .L)), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L)])]), (.B 3 [(.B 5 [(.C [2, 3] false .L), (.C [2, 3, 5] false (.S 7 2 [(0, .L)] .L)), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L)])])])),
  (13, (.B 2 [(.B 3 [(.C [2, 3] false .L), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2] false .L), (.C [2, 3] false .L)])]), (.B 3 [(.B 5 [(.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)])])])),
  (14, (.B 2 [(.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 11 2 [(2, .L)] .L)), (.C [2, 3, 5] false (.S 11 2 [(2, .L)] .L))]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 13 2 [(0, (.S 7 2 [(1, .L)] .L))] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false (.S 13 2 [(0, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)])]), (.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 13 2 [(0, (.S 7 2 [(5, .L)] .L))] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false (.S 11 2 [(0, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 11 2 [(0, .L)] .L))]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 13 2 [(0, .L)] .L)), (.C [2, 3, 5] false .L)])])])),
  (15, (.B 2 [(.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 7 3 [(0, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L)])]), (.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 7 3 [(0, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false (.S 7 3 [(0, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 7 3 [(0, .L)] .L))]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 7 3 [(0, .L)] .L)), (.C [2, 3, 5] false .L)])])])),
  (16, (.B 2 [(.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L)])]), (.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)])])])),
  (17, (.B 2 [(.B 3 [(.C [2, 3] false (.S 7 3 [(2, (.S 5 3 [(0, (.S 11 2 [(3, .L)] .L))] .L))] (.S 5 3 [(0, (.S 11 2 [(3, .L)] .L)), (4, .L)] .L))), (.C [2, 3] false (.S 7 3 [(0, (.S 5 3 [(1, (.S 11 2 [(2, .L)] .L))] .L))] (.S 5 3 [(1, (.S 11 2 [(2, .L)] .L)), (2, .L)] .L))), (.C [2, 3] false (.S 5 3 [(0, .L), (1, .L)] .L))]), (.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 5] false .L), (.C [2, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L)])])])),
  (18, (.B 2 [(.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 17 2 [(0, (.S 7 3 [(2, .L)] .L))] .L))]), (.B 5 [(.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 7 3 [(0, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 7 3 [(0, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3] false (.S 17 2 [(0, (.S 11 2 [(5, .L)] .L))] .L))])]), (.B 3 [(.B 5 [(.C [2, 3, 5] false (.S 7 3 [(3, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false (.S 17 2 [(0, (.S 11 2 [(1, .L)] .L))] .L)), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false (.S 7 3 [(3, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 17 2 [(0, (.S 7 3 [(1, .L)] .L))] .L)), (.C [2, 3, 5] false .L)])])])),
  (19, (.B 2 [(.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3] false .L), (.C [2, 3] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)])]), (.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)])])])),
  (20, (.B 2 [(.B 3 [(.B 5 [(.C [2, 3, 5] false (.S 17 2 [(2, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 7 3 [(2, .L)] .L)), (.C [2, 3, 5] false (.S 7 3 [(2, (.S 13 2 [(6, .L)] .L))] (.S 17 2 [(2, .L)] .L)))]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 19 2 [(0, (.S 7 3 [(4, .L)] .L))] .L)), (.C [2, 3, 5] false (.S 7 3 [(0, .L)] .L)), (.C [2, 3, 5] false (.S 7 3 [(0, .L)] .L)), (.C [2, 3] false (.S 13 2 [(0, (.S 17 2 [(1, .L)] .L))] (.S 17 2 [(1, (.S 11 2 [(2, (.S 7 2 [(0, .L)] .L))] .L))] .L)))]), (.B 5 [(.C [2, 3, 5] false (.S 19 2 [(0, .L)] .L)), (.C [2, 3, 5] false (.S 19 2 [(0, (.S 7 3 [(4, .L)] .L))] .L)), (.C [2, 3, 5] false (.S 19 2 [(0, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 19 2 [(0, .L)] .L))])]), (.B 3 [(.B 5 [(.C [2, 3] false (.S 13 2 [(6, (.S 17 2 [(1, .L)] .L))] (.S 17 2 [(1, (.S 11 2 [(6, (.S 7 2 [(5, .L)] .L))] .L))] .L))), (.C [2, 3, 5] false (.S 7 3 [(5, .L)] .L)), (.C [2, 3, 5] false (.S 7 3 [(5, .L)] .L)), (.C [2, 3, 5] false (.S 19 2 [(0, (.S 7 3 [(1, .L)] .L))] .L)), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false (.S 7 3 [(3, (.S 13 2 [(0, .L)] .L))] (.S 17 2 [(0, .L)] .L))), (.C [2, 3, 5] false (.S 7 3 [(3, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 17 2 [(0, .L)] .L))]), (.B 5 [(.C [2, 3, 5] false (.S 19 2 [(0, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false (.S 19 2 [(0, .L)] .L)), (.C [2, 3, 5] false (.S 19 2 [(0, (.S 7 3 [(1, .L)] .L))] .L)), (.C [2, 3, 5] false (.S 19 2 [(0, .L)] .L))])])])),
  (21, (.B 2 [(.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] true .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] true .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)])]), (.B 3 [(.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false (.S 7 3 [(3, .L)] .L)), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)]), (.B 5 [(.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L), (.C [2, 3, 5] false .L)])])])),
  (22, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (23, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (24, (.B 2 [(.C [2, 3, 5] true (.S 11 2 [(0, .L)] .L)), (.C [2, 3, 5] true (.S 11 2 [(1, .L)] .L))])),
  (25, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true (.S 11 2 [(1, .L)] .L))]))
]

def certsX1_26_to_85 : List (ℕ × Stage1Cert) := [
  (26, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (27, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (28, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (29, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (30, (.B 2 [(.C [2, 3, 5] true (.S 7 3 [(0, .L)] .L)), (.C [2, 3, 5] true (.S 7 3 [(1, .L)] .L))])),
  (31, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true (.S 7 3 [(1, .L)] .L))])),
  (32, (.B 2 [(.C [2, 3, 5] true (.S 31 1 [(0, (.S 7 3 [(2, .L)] .L))] .L)), (.C [2, 3, 5] true (.S 31 1 [(0, (.S 7 3 [(1, .L)] .L))] .L))])),
  (33, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true (.S 7 3 [(1, (.S 13 2 [(5, .L)] .L)), (3, (.S 13 2 [(1, .L)] .L))] .L))])),
  (34, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (35, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (36, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (37, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (38, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (39, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (40, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (41, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (42, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (43, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (44, (.B 2 [(.C [2, 3, 5] true (.S 7 4 [(0, .L)] .L)), (.C [2, 3, 5] true (.S 7 4 [(1, .L)] .L))])),
  (45, (.B 2 [(.C [2, 3, 5] true (.S 11 3 [(0, .L)] .L)), (.C [2, 3, 5] true (.S 7 4 [(1, .L)] .L))])),
  (46, (.B 2 [(.C [2, 3, 5] true (.S 11 3 [(0, .L)] .L)), (.C [2, 3, 5] true (.S 11 3 [(1, .L)] .L))])),
  (47, (.B 2 [(.C [2, 3, 5] true (.S 23 2 [(0, .L)] .L)), (.C [2, 3, 5] true (.S 11 3 [(1, .L)] .L))])),
  (48, (.B 2 [(.C [2, 3, 5] true (.S 23 2 [(0, .L)] (.S 47 1 [(0, (.S 11 3 [(2, .L)] .L))] .L))), (.C [2, 3, 5] true (.S 23 2 [(1, .L)] (.S 47 1 [(0, (.S 11 3 [(1, .L)] .L))] .L)))])),
  (49, (.B 2 [(.C [2, 3, 5] true (.S 23 2 [(0, (.S 11 3 [(4, .L)] .L)), (2, (.S 11 3 [(0, .L)] .L))] .L)), (.C [2, 3, 5] true (.S 23 2 [(1, .L)] (.S 11 3 [(1, (.S 7 4 [(5, .L)] .L)), (3, (.S 7 4 [(1, .L)] .L))] .L)))])),
  (50, (.B 2 [(.C [2, 3, 5] true (.S 23 2 [(0, (.S 11 3 [(4, (.S 7 4 [(2, .L)] .L))] .L)), (2, (.S 11 3 [(0, .L)] .L))] .L)), (.C [2, 3, 5] true (.S 23 2 [(1, (.S 11 3 [(5, .L)] .L)), (3, (.S 11 3 [(1, (.S 7 4 [(5, .L)] .L))] .L))] .L))])),
  (51, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true (.S 23 2 [(1, (.S 11 3 [(5, (.S 7 4 [(3, .L)] .L))] .L)), (3, (.S 11 3 [(1, (.S 7 4 [(5, .L)] .L))] .L))] .L))])),
  (52, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (53, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (54, (.B 2 [(.C [2, 3, 5] true (.S 13 3 [(0, .L)] .L)), (.C [2, 3, 5] true (.S 13 3 [(1, .L)] .L))])),
  (55, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true (.S 13 3 [(1, .L)] .L))])),
  (56, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (57, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (58, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (59, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (60, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (61, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (62, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (63, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (64, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (65, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (66, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (67, (.B 2 [(.C [2, 3, 5] true .L), (.C [2, 3, 5] true .L)])),
  (68, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (69, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (70, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (71, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (72, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (73, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (74, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (75, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (76, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (77, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (78, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (79, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (80, (.B 2 [(.C [2, 3, 5, 7] true (.S 13 4 [(0, .L)] .L)), (.C [2, 3, 5, 7] true (.S 13 4 [(1, .L)] .L))])),
  (81, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true (.S 13 4 [(1, .L)] .L))])),
  (82, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (83, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true .L)])),
  (84, (.B 2 [(.C [2, 3, 5, 7] true (.S 41 2 [(0, .L)] .L)), (.C [2, 3, 5, 7] true (.S 41 2 [(1, .L)] .L))])),
  (85, (.B 2 [(.C [2, 3, 5, 7] true .L), (.C [2, 3, 5, 7] true (.S 41 2 [(1, .L)] .L))]))
]

private def checkCertList (nuList : List ℕ) (k0 : ℕ) : List (ℕ × Stage1Cert) → Bool
  | [] => true
  | (k, c) :: rest =>
    fastEq k k0 && checkStage1 k nuList [] c && checkCertList nuList (k0 + 1) rest

private theorem checkCertList_sound {nuList : List ℕ} :
    ∀ (k0 : ℕ) (cs : List (ℕ × Stage1Cert)),
      checkCertList nuList k0 cs = true →
      ∀ k, k0 ≤ k → k < k0 + cs.length →
        ∃ c, checkStage1 k nuList [] c = true
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | k0, (k1, c1) :: rest, h, k, hlo, hhi => by
    unfold checkCertList at h
    simp only [Bool.and_eq_true, fastEq_iff] at h
    rcases h with ⟨⟨rfl, hc1⟩, hrest⟩
    by_cases heq : k = k1
    · subst heq; exact ⟨c1, hc1⟩
    · exact checkCertList_sound (k1 + 1) rest hrest k (by omega) (by simp at hhi; omega)

private theorem checkCertList_append (nuList : List ℕ) :
    ∀ (k0 : ℕ) (L1 L2 : List (ℕ × Stage1Cert)),
      checkCertList nuList k0 L1 = true →
      checkCertList nuList (k0 + L1.length) L2 = true →
      checkCertList nuList k0 (L1 ++ L2) = true
  | k0, [], L2, _, h2 => by simpa using h2
  | k0, (k1, c1) :: rest, L2, h1, h2 => by
    rw [List.cons_append]
    unfold checkCertList at h1 ⊢
    simp only [Bool.and_eq_true, fastEq_iff] at h1 ⊢
    rcases h1 with ⟨⟨rfl, hc1⟩, hrest⟩
    refine ⟨⟨rfl, hc1⟩, ?_⟩
    have hadd : k1 + ((k1, c1) :: rest).length = (k1 + 1) + rest.length := by simp; omega
    rw [hadd] at h2
    exact checkCertList_append nuList (k1 + 1) rest L2 hrest h2

private theorem verify_k8_nu17 :
    checkStage1 8 [1, 2, 3, 4, 5] [] certX1_k8_nu17 = true := by decide

private theorem verify_9_to_25 :
    checkCertList [1, 2, 3, 4] 9 certsX1_9_to_25 = true := by decide

private theorem verify_26_to_85_p1 :
    checkCertList [1, 2, 3, 4, 8] 26 (certsX1_26_to_85.take 10) = true := by decide

private theorem verify_26_to_85_p2 :
    checkCertList [1, 2, 3, 4, 8] 36 ((certsX1_26_to_85.drop 10).take 10) = true := by decide

private theorem verify_26_to_85_p3 :
    checkCertList [1, 2, 3, 4, 8] 46 ((certsX1_26_to_85.drop 20).take 10) = true := by decide

private theorem verify_26_to_85_p4 :
    checkCertList [1, 2, 3, 4, 8] 56 ((certsX1_26_to_85.drop 30).take 10) = true := by decide

private theorem verify_26_to_85_p5a1 :
    checkCertList [1, 2, 3, 4, 8] 66 ((certsX1_26_to_85.drop 40).take 2) = true := by decide

private theorem verify_26_to_85_k68 :
    checkCertList [1, 2, 3, 4, 8] 68 ((certsX1_26_to_85.drop 42).take 1) = true := by decide

private theorem verify_26_to_85_k69 :
    checkCertList [1, 2, 3, 4, 8] 69 ((certsX1_26_to_85.drop 43).take 1) = true := by decide

private theorem verify_26_to_85_k70 :
    checkCertList [1, 2, 3, 4, 8] 70 ((certsX1_26_to_85.drop 44).take 1) = true := by decide

private theorem verify_26_to_85_p5b :
    checkCertList [1, 2, 3, 4, 8] 71 ((certsX1_26_to_85.drop 45).take 5) = true := by decide

private theorem verify_26_to_85_p6a :
    checkCertList [1, 2, 3, 4, 8] 76 ((certsX1_26_to_85.drop 50).take 2) = true := by decide

private theorem verify_26_to_85_p6b :
    checkCertList [1, 2, 3, 4, 8] 78 ((certsX1_26_to_85.drop 52).take 2) = true := by decide

private theorem verify_26_to_85_k80 :
    checkCertList [1, 2, 3, 4, 8] 80 ((certsX1_26_to_85.drop 54).take 1) = true := by decide

private theorem verify_26_to_85_k81 :
    checkCertList [1, 2, 3, 4, 8] 81 ((certsX1_26_to_85.drop 55).take 1) = true := by decide

private theorem verify_26_to_85_p6c :
    checkCertList [1, 2, 3, 4, 8] 82 ((certsX1_26_to_85.drop 56).take 2) = true := by decide

private theorem verify_26_to_85_k84 :
    checkCertList [1, 2, 3, 4, 8] 84 ((certsX1_26_to_85.drop 58).take 1) = true := by decide

private theorem verify_26_to_85_k85 :
    checkCertList [1, 2, 3, 4, 8] 85 (certsX1_26_to_85.drop 59) = true := by decide

private theorem verify_26_to_85_p6 :
    checkCertList [1, 2, 3, 4, 8] 76 (certsX1_26_to_85.drop 50) = true := by
  have h84 : checkCertList [1, 2, 3, 4, 8] 84 (certsX1_26_to_85.drop 58) = true := by
    rw [← List.take_append_drop 1 (certsX1_26_to_85.drop 58)]
    refine checkCertList_append _ 84 _ _ verify_26_to_85_k84 ?_
    have hlen : ((certsX1_26_to_85.drop 58).take 1).length = 1 := by decide
    rw [hlen, List.drop_drop]
    exact verify_26_to_85_k85
  have h82 : checkCertList [1, 2, 3, 4, 8] 82 (certsX1_26_to_85.drop 56) = true := by
    rw [← List.take_append_drop 2 (certsX1_26_to_85.drop 56)]
    refine checkCertList_append _ 82 _ _ verify_26_to_85_p6c ?_
    have hlen : ((certsX1_26_to_85.drop 56).take 2).length = 2 := by decide
    rw [hlen, List.drop_drop]
    exact h84
  have h81 : checkCertList [1, 2, 3, 4, 8] 81 (certsX1_26_to_85.drop 55) = true := by
    rw [← List.take_append_drop 1 (certsX1_26_to_85.drop 55)]
    refine checkCertList_append _ 81 _ _ verify_26_to_85_k81 ?_
    have hlen : ((certsX1_26_to_85.drop 55).take 1).length = 1 := by decide
    rw [hlen, List.drop_drop]
    exact h82
  have h80 : checkCertList [1, 2, 3, 4, 8] 80 (certsX1_26_to_85.drop 54) = true := by
    rw [← List.take_append_drop 1 (certsX1_26_to_85.drop 54)]
    refine checkCertList_append _ 80 _ _ verify_26_to_85_k80 ?_
    have hlen : ((certsX1_26_to_85.drop 54).take 1).length = 1 := by decide
    rw [hlen, List.drop_drop]
    exact h81
  have h78 : checkCertList [1, 2, 3, 4, 8] 78 (certsX1_26_to_85.drop 52) = true := by
    rw [← List.take_append_drop 2 (certsX1_26_to_85.drop 52)]
    refine checkCertList_append _ 78 _ _ verify_26_to_85_p6b ?_
    have hlen : ((certsX1_26_to_85.drop 52).take 2).length = 2 := by decide
    rw [hlen, List.drop_drop]
    exact h80
  rw [← List.take_append_drop 2 (certsX1_26_to_85.drop 50)]
  refine checkCertList_append _ 76 _ _ verify_26_to_85_p6a ?_
  have hlen : ((certsX1_26_to_85.drop 50).take 2).length = 2 := by decide
  rw [hlen, List.drop_drop]
  exact h78

private theorem verify_26_to_85 :
    checkCertList [1, 2, 3, 4, 8] 26 certsX1_26_to_85 = true := by
  have h5b : checkCertList [1, 2, 3, 4, 8] 71 (certsX1_26_to_85.drop 45) = true := by
    rw [← List.take_append_drop 5 (certsX1_26_to_85.drop 45)]
    refine checkCertList_append _ 71 _ _ verify_26_to_85_p5b ?_
    have hlen : ((certsX1_26_to_85.drop 45).take 5).length = 5 := by decide
    rw [hlen, List.drop_drop]
    exact verify_26_to_85_p6
  have h70 : checkCertList [1, 2, 3, 4, 8] 70 (certsX1_26_to_85.drop 44) = true := by
    rw [← List.take_append_drop 1 (certsX1_26_to_85.drop 44)]
    refine checkCertList_append _ 70 _ _ verify_26_to_85_k70 ?_
    have hlen : ((certsX1_26_to_85.drop 44).take 1).length = 1 := by decide
    rw [hlen, List.drop_drop]
    exact h5b
  have h69 : checkCertList [1, 2, 3, 4, 8] 69 (certsX1_26_to_85.drop 43) = true := by
    rw [← List.take_append_drop 1 (certsX1_26_to_85.drop 43)]
    refine checkCertList_append _ 69 _ _ verify_26_to_85_k69 ?_
    have hlen : ((certsX1_26_to_85.drop 43).take 1).length = 1 := by decide
    rw [hlen, List.drop_drop]
    exact h70
  have h5a2 : checkCertList [1, 2, 3, 4, 8] 68 (certsX1_26_to_85.drop 42) = true := by
    rw [← List.take_append_drop 1 (certsX1_26_to_85.drop 42)]
    refine checkCertList_append _ 68 _ _ verify_26_to_85_k68 ?_
    have hlen : ((certsX1_26_to_85.drop 42).take 1).length = 1 := by decide
    rw [hlen, List.drop_drop]
    exact h69
  have h56 : checkCertList [1, 2, 3, 4, 8] 66 (certsX1_26_to_85.drop 40) = true := by
    rw [← List.take_append_drop 2 (certsX1_26_to_85.drop 40)]
    refine checkCertList_append _ 66 _ _ verify_26_to_85_p5a1 ?_
    have hlen : ((certsX1_26_to_85.drop 40).take 2).length = 2 := by decide
    rw [hlen, List.drop_drop]
    exact h5a2
  have h46 : checkCertList [1, 2, 3, 4, 8] 56 (certsX1_26_to_85.drop 30) = true := by
    rw [← List.take_append_drop 10 (certsX1_26_to_85.drop 30)]
    refine checkCertList_append _ 56 _ _ verify_26_to_85_p4 ?_
    have hlen : ((certsX1_26_to_85.drop 30).take 10).length = 10 := by decide
    rw [hlen, List.drop_drop]
    exact h56
  have h36 : checkCertList [1, 2, 3, 4, 8] 46 (certsX1_26_to_85.drop 20) = true := by
    rw [← List.take_append_drop 10 (certsX1_26_to_85.drop 20)]
    refine checkCertList_append _ 46 _ _ verify_26_to_85_p3 ?_
    have hlen : ((certsX1_26_to_85.drop 20).take 10).length = 10 := by decide
    rw [hlen, List.drop_drop]
    exact h46
  have h26 : checkCertList [1, 2, 3, 4, 8] 36 (certsX1_26_to_85.drop 10) = true := by
    rw [← List.take_append_drop 10 (certsX1_26_to_85.drop 10)]
    refine checkCertList_append _ 36 _ _ verify_26_to_85_p2 ?_
    have hlen : ((certsX1_26_to_85.drop 10).take 10).length = 10 := by decide
    rw [hlen, List.drop_drop]
    exact h36
  rw [← List.take_append_drop 10 certsX1_26_to_85]
  refine checkCertList_append _ 26 _ _ verify_26_to_85_p1 ?_
  have hlen : (certsX1_26_to_85.take 10).length = 10 := by decide
  rw [hlen]
  exact h26

/-- **100% Unconditional Exclusion of ALL Spans `9 ≤ k ≤ 25` for EVERY Exponent `l ≥ 4`**
(`lemmaX_infeasible_ge_four_9_to_25`): uses only `j ≤ 3` (`[1, 2, 3, 4]`), so it holds
uniformly for `l = 4` AND every `l ≥ 5` (including all primes `q ≥ 5`, unbounded!). -/
theorem lemmaX_infeasible_ge_four_9_to_25 {l k : ℕ} (hl : 4 ≤ l) (hk9 : 9 ≤ k) (hk25 : k ≤ 25) :
    ¬ LemmaXLocallyFeasible l k := by
  rintro ⟨a, c, _, hval, hcol, hX1, hX2, _⟩
  have hlen : certsX1_9_to_25.length = 17 := by decide
  rcases checkCertList_sound 9 certsX1_9_to_25 verify_9_to_25 k hk9 (by omega) with ⟨cert, hok⟩
  refine checkStage1_sound (by omega) [1, 2, 3, 4] hval hcol ?_ cert [] (fun _ _ h => absurd h List.not_mem_nil) hok
  intro S hS hSc
  have hlt4 : S.card < 4 := by simpa using hSc
  have hle_nu := hX1 S hS
  interval_cases hc : S.card
  · rw [nu_zero (by omega)] at hle_nu; simpa using hle_nu
  · rw [nu_one (by omega)] at hle_nu; simpa using hle_nu
  · rw [nu_two (by omega)] at hle_nu; simpa using hle_nu
  · rcases eq_or_lt_of_le hl with rfl | hl5
    · simpa using lemmaX_four_card_le_four_of_card_three hX2 hS hc
    · simpa using le_trans hle_nu (nu_three_le_four_of_five_le hl5)

/-- **100% Unconditional Exclusion of `l = 4` on ALL Spans `26 ≤ k ≤ 85`**. -/
theorem lemmaX_infeasible_four_26_to_85 {k : ℕ} (hk26 : 26 ≤ k) (hk85 : k ≤ 85) :
    ¬ LemmaXLocallyFeasible 4 k := by
  rintro ⟨a, c, _, hval, hcol, hX1, hX2, _⟩
  have hlen : certsX1_26_to_85.length = 60 := by decide
  rcases checkCertList_sound 26 certsX1_26_to_85 verify_26_to_85 k hk26 (by omega) with ⟨cert, hok⟩
  refine checkStage1_sound (by omega) [1, 2, 3, 4, 8] hval hcol ?_ cert []
    (fun _ _ h => absurd h List.not_mem_nil) hok
  intro S hS hSc
  have hlt5 : S.card < 5 := by simpa using hSc
  have hle_nu := hX1 S hS
  have hnu44 : nu 4 4 ≤ 8 := nu_le_of_fastBeta_gt (by decide) (by decide) (by decide)
  interval_cases hc : S.card
  · rw [nu_zero (by decide)] at hle_nu; simpa using hle_nu
  · rw [nu_one (by decide)] at hle_nu; simpa using hle_nu
  · rw [nu_two (by decide)] at hle_nu; simpa using hle_nu
  · simpa using lemmaX_four_card_le_four_of_card_three hX2 hS hc
  · simpa using le_trans hle_nu hnu44

private def primes17To109 : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private theorem primes17To109_nu4_le_5 :
    primes17To109.all (fun q => fastLt (q ^ 4) (fastBeta q 6)) = true := by decide

private theorem mem_primes17To109 {q : ℕ} (hq : Nat.Prime q) (h17 : 17 ≤ q) (h109 : q ≤ 109) :
    q ∈ primes17To109 := by
  have hok : allRangeFuel 7 17 93 (fun n => !isPrimeFast2200 n || listMemNat n primes17To109) = true := by
    decide
  have h := allRangeFuel_sound _ 7 17 93 hok (q - 17) (by omega)
  have heq : 17 + (q - 17) = q := by omega
  rw [heq] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', listMemNat_iff] at h
  rcases h with hnp | hmem
  · exact absurd ((isPrimeFast2200_iff (by omega)).mpr hq) (by rw [hnp]; decide)
  · exact hmem

/-- **100% Unconditional Exclusion of `k = 8` for ALL 23 Primes `17 ≤ q ≤ 109`**. -/
theorem lemmaX_infeasible_primes_17_to_109_8 {q : ℕ} (hq : Nat.Prime q)
    (h17 : 17 ≤ q) (h109 : q ≤ 109) : ¬ LemmaXLocallyFeasible q 8 := by
  rintro ⟨a, c, _, hval, hcol, hX1, _, _⟩
  have hq_mem : q ∈ primes17To109 := mem_primes17To109 hq h17 h109
  have hbeta := List.all_eq_true.mp primes17To109_nu4_le_5 q hq_mem
  have hnu4 : nu q 4 ≤ 5 := nu_le_of_fastBeta_gt (by omega) (by omega) hbeta
  refine checkStage1_sound (by decide) [1, 2, 3, 4, 5] hval hcol ?_ certX1_k8_nu17 []
    (fun _ _ h => absurd h List.not_mem_nil) verify_k8_nu17
  intro S hS hSc
  have hlt5 : S.card < 5 := by simpa using hSc
  have hle_nu := hX1 S hS
  interval_cases hc : S.card
  · rw [nu_zero (by omega)] at hle_nu; simpa using hle_nu
  · rw [nu_one (by omega)] at hle_nu; simpa using hle_nu
  · rw [nu_two (by omega)] at hle_nu; simpa using hle_nu
  · simpa using le_trans hle_nu (nu_three_le_four_of_five_le (by omega))
  · simpa using le_trans hle_nu hnu4

/-! ## 4. Pure-Kernel Euler-Criterion `(X3)` Sieve (`k = 6` for `5 ≤ q ≤ 109` & `k = 8` for `l ∈ {4,5,7,11,13}`) -/

/-- Euler's criterion in `ZMod qp`: if `qp` is prime, `g ∣ l`, `g ∣ qp - 1`, `e = (qp - 1) / g`,
and `x = A * u ^ l` with `x ≠ 0`, then `x ^ e = A ^ e` in `ZMod qp`. -/
theorem euler_pow_eq_of_eq_mul_pow {qp l g : ℕ} (hqp : Nat.Prime qp)
    (hgl : g ∣ l) (hgq : g ∣ qp - 1) {x A u : ZMod qp}
    (hx0 : x ≠ 0) (heq : x = A * u ^ l) :
    x ^ ((qp - 1) / g) = A ^ ((qp - 1) / g) := by
  by_cases hl0 : l = 0
  · subst hl0; simp at heq; rw [heq]
  · have : Fact (Nat.Prime qp) := ⟨hqp⟩
    have hu0 : u ≠ 0 := by
      intro h0; subst h0
      rw [zero_pow hl0, mul_zero] at heq
      exact hx0 heq
    rcases hgl with ⟨t, rfl⟩
    rw [heq, mul_pow, ← pow_mul]
    have hexp : g * t * ((qp - 1) / g) = (qp - 1) * t := by
      have hmul : g * ((qp - 1) / g) = qp - 1 := Nat.mul_div_cancel' hgq
      calc
        g * t * ((qp - 1) / g) = (g * ((qp - 1) / g)) * t := by ring
        _ = (qp - 1) * t := by rw [hmul]
    rw [hexp, pow_mul, ZMod.pow_card_sub_one_eq_one hu0, one_pow, mul_one]

/-- Fast structural binary modular exponentiation `(a ^ e) % m` (fuel `11` covers every `e < 2048`,
kernel-reducible under `decide` with depth `≤ 11`). -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if fastZero e then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if fastZero (e % 2) then sq else (sq * (a % m)) % m

def powModNat (a e m : ℕ) : ℕ :=
  powModFuel 11 a e m

private theorem powModFuel_cast :
    ∀ (fuel a e m : ℕ), e < 2 ^ fuel →
      ((powModFuel fuel a e m : ℕ) : ZMod m) = ((a : ℕ) : ZMod m) ^ e
  | 0, a, e, m, hlt => by
    have he0 : e = 0 := by simp at hlt; omega
    subst he0; simp [powModFuel]
  | fuel + 1, a, e, m, hlt => by
    unfold powModFuel
    by_cases he0 : fastZero e
    · rw [he0]; simp only [↓reduceIte]
      have h0 : e = 0 := fastZero_iff.mp he0
      subst h0; simp
    · rw [Bool.eq_false_iff.mpr he0]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have ih := powModFuel_cast fuel a (e / 2) m hhalf_lt
      by_cases hpar : fastZero (e % 2)
      · rw [hpar]; simp only [↓reduceIte]
        have hmod0 : e % 2 = 0 := fastZero_iff.mp hpar
        rw [ZMod.natCast_mod, Nat.cast_mul, ih, ← pow_add]
        congr 1; omega
      · rw [Bool.eq_false_iff.mpr hpar]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hmod1 : e % 2 ≠ 0 := fastZero_eq_false_iff.mp (Bool.eq_false_iff.mpr hpar)
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ih,
            ← pow_add, ← pow_succ]
        congr 1; omega

theorem powModNat_cast (a e m : ℕ) (he : e < 2048) :
    ((powModNat a e m : ℕ) : ZMod m) = ((a : ℕ) : ZMod m) ^ e :=
  powModFuel_cast 11 a e m he

private theorem powModFuel_lt :
    ∀ (fuel a e m : ℕ), 0 < m → powModFuel fuel a e m < m
  | 0, _, _, m, hm => Nat.mod_lt _ hm
  | fuel + 1, a, e, m, hm => by
    unfold powModFuel
    split_ifs <;> exact Nat.mod_lt _ hm

private theorem powModNat_lt {a e m : ℕ} (hm : 0 < m) : powModNat a e m < m :=
  powModFuel_lt 11 a e m hm

/-- Exact `p`-adic valuation of `|i - a|` for small `|i - a| < p ^ T` (`T ≤ 4`, fuel `4`). -/
def vpFuel (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if fastZero n then 0 else if fastZero (n % p) then 1 + vpFuel p fuel (n / p) else 0

private theorem vpFuel_eq_factorization {p : ℕ} (hp : Nat.Prime p) :
    ∀ (fuel n : ℕ), 0 < n → n < p ^ fuel → vpFuel p fuel n = n.factorization p
  | 0, n, hn, hlt => by simp at hlt; omega
  | fuel + 1, n, hn, hlt => by
    unfold vpFuel
    have hn0 : fastZero n = false := fastZero_eq_false_iff.mpr (by omega)
    rw [hn0]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hdvd : fastZero (n % p)
    · rw [hdvd]; simp only [↓reduceIte]
      have hmod0 : n % p = 0 := fastZero_iff.mp hdvd
      have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod0
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpdvd) hp.pos
      have hdiv_lt : n / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]
        exact hlt
      rw [vpFuel_eq_factorization hp fuel (n / p) hdiv_pos hdiv_lt]
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
      conv_rhs => rw [← hmul]
      rw [Nat.factorization_mul hp.ne_zero hdiv_pos.ne', Finsupp.add_apply,
          hp.factorization_self]
    · rw [Bool.eq_false_iff.mpr hdvd]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hndvd : ¬ (p ∣ n) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        exact fastZero_eq_false_iff.mp (Bool.eq_false_iff.mpr hdvd)
      exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm

def natAbsDiff (i a : ℕ) : ℕ := if fastLe a i then i - a else a - i

theorem natAbsDiff_eq (i a : ℕ) : natAbsDiff i a = Int.natAbs ((i : ℤ) - (a : ℤ)) := by
  unfold natAbsDiff
  by_cases h : fastLe a i
  · rw [h]; simp only [↓reduceIte]; have := fastLe_iff.mp h; omega
  · rw [Bool.eq_false_iff.mpr h]; simp only [Bool.false_eq_true, ↓reduceIte]
    have : ¬ a ≤ i := fun hle => h (fastLe_iff.mpr hle)
    omega

/-- Compute the class vector `c_p(i) ∈ {0..l-1}` along `I` from deep offset `a` (`a < p ^ T`),
returning `none` if `a ∉ I` and the `w_p` sum does not vanish mod `l`. -/
def liftCol (l p a : ℕ) (I : List ℕ) : Option (List ℕ) :=
  let sumOthers := I.foldl (fun acc i =>
    if fastEq i a then acc else (acc + vpFuel p 4 (natAbsDiff i a)) % l) 0
  if listMemNat a I then
    let deepVal := (l - sumOthers) % l
    some (I.map (fun i => if fastEq i a then deepVal else vpFuel p 4 (natAbsDiff i a) % l))
  else if fastZero sumOthers then
    some (I.map (fun i => vpFuel p 4 (natAbsDiff i a) % l))
  else
    none

private theorem foldl_add_mod (l : ℕ) (f : ℕ → ℕ) (L : List ℕ) :
    ∀ acc : ℕ,
      ((L.foldl (fun a x => (a + f x) % l) acc : ℕ) : ZMod l) =
      (acc : ZMod l) + (L.map (fun x => (f x : ZMod l))).sum := by
  induction L with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ZMod.natCast_mod, Nat.cast_add]
    ring

/-- Soundness of `liftCol`: for any `(a, c)` witnessing `LemmaXLocallyFeasible l k` (`k ≤ p^4`,
`a p < p^4`) and duplicate-free list `I` matching `lemmaXActiveSet k a`, `liftCol l p (a p) I`
equals `some (I.map (fun i => (c i p).val))`! -/
private theorem liftCol_eq_actual {l k : ℕ} (hl : 1 ≤ l)
    {a : primesBelowFinset k → ℕ} {c : ℕ → primesBelowFinset k → ZMod l}
    (hval : ∀ i ∈ Finset.range k, ∀ p : primesBelowFinset k, i ≠ a p →
      c i p = ((Int.natAbs ((i : ℤ) - (a p : ℤ))).factorization p.1 : ZMod l))
    (hcol : ∀ p : primesBelowFinset k, ∑ i ∈ lemmaXActiveSet k a, c i p = 0)
    (p : primesBelowFinset k) (hp4 : k ≤ p.1 ^ 4) (ha4 : a p < p.1 ^ 4)
    {I : List ℕ} (hI_nodup : I.Nodup) (hI_eq : I.toFinset = lemmaXActiveSet k a) :
    liftCol l p.1 (a p) I = some (I.map (fun i => (c i p).val)) := by
  have : NeZero l := ⟨by omega⟩
  have hp : Nat.Prime p.1 := (mem_primesBelowFinset.mp p.2).2
  have hi_lt : ∀ i ∈ I, i < k := fun i hi =>
    Finset.mem_range.mp (Finset.mem_filter.mp (hI_eq ▸ List.mem_toFinset.mpr hi)).1
  have hvp_eq : ∀ i ∈ I, i ≠ a p →
      ((vpFuel p.1 4 (natAbsDiff i (a p)) : ℕ) : ZMod l) = c i p := by
    intro i hi hne
    have hdiff_pos : 0 < natAbsDiff i (a p) := by rw [natAbsDiff_eq]; exact Int.natAbs_pos.mpr (by omega)
    have hdiff_lt : natAbsDiff i (a p) < p.1 ^ 4 := by
      have hik := hi_lt i hi
      rw [natAbsDiff_eq]; omega
    rw [vpFuel_eq_factorization hp 4 _ hdiff_pos hdiff_lt, natAbsDiff_eq,
      ← hval i (Finset.mem_range.mpr (hi_lt i hi)) p hne]
  have hsum_I : (I.map (fun i => c i p)).sum = 0 := by
    have h1 := hcol p
    rw [← hI_eq, List.sum_toFinset _ hI_nodup] at h1
    exact h1
  let f : ℕ → ℕ := fun i => if fastEq i (a p) then 0 else vpFuel p.1 4 (natAbsDiff i (a p))
  have hfold_eq : I.foldl (fun acc i =>
      if fastEq i (a p) then acc else (acc + vpFuel p.1 4 (natAbsDiff i (a p))) % l) 0 =
      I.foldl (fun acc i => (acc + f i) % l) 0 % l := by
    have hgen : ∀ (L : List ℕ) (acc : ℕ),
        L.foldl (fun acc i => if fastEq i (a p) then acc else (acc + vpFuel p.1 4 (natAbsDiff i (a p))) % l) (acc % l) =
        L.foldl (fun acc i => (acc + f i) % l) acc % l := by
      intro L
      induction L with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, f]
        by_cases hxa : fastEq x (a p)
        · rw [hxa]; simp only [↓reduceIte, add_zero]
          have h2 := ih (acc % l)
          rw [Nat.mod_mod] at h2
          exact h2
        · rw [Bool.eq_false_iff.mpr hxa]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hmod : (acc % l + vpFuel p.1 4 (natAbsDiff x (a p))) % l =
              (acc + vpFuel p.1 4 (natAbsDiff x (a p))) % l := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hmod]
          have h2 := ih ((acc + vpFuel p.1 4 (natAbsDiff x (a p))) % l)
          rw [Nat.mod_mod] at h2
          exact h2
    simpa [Nat.zero_mod] using hgen I 0
  let sumOthers := I.foldl (fun acc i =>
    if fastEq i (a p) then acc else (acc + vpFuel p.1 4 (natAbsDiff i (a p))) % l) 0
  have hsumO_cast : (sumOthers : ZMod l) =
      (I.map (fun i => if fastEq i (a p) then (0 : ZMod l) else c i p)).sum := by
    have h1 : (sumOthers : ZMod l) = (I.map (fun x => (f x : ZMod l))).sum := by
      dsimp only [sumOthers]
      rw [hfold_eq, ZMod.natCast_mod, foldl_add_mod]
      simp
    rw [h1]
    congr 1
    refine List.map_congr_left (fun i hi => ?_)
    dsimp only [f]
    by_cases hia : fastEq i (a p)
    · simp [hia]
    · have hne : i ≠ a p := fastEq_eq_false_iff.mp (Bool.eq_false_iff.mpr hia)
      simp only [Bool.eq_false_iff.mpr hia, Bool.false_eq_true, ↓reduceIte]
      exact hvp_eq i hi hne
  have hsumO_lt : sumOthers < l := by
    dsimp only [sumOthers]
    rw [hfold_eq]
    exact Nat.mod_lt _ (by omega)
  unfold liftCol
  change (if listMemNat (a p) I then _ else if fastZero sumOthers then _ else none) = _
  by_cases haI : a p ∈ I
  · rw [listMemNat_iff.mpr haI]; simp only [↓reduceIte, Option.some.injEq]
    -- Show sumOthers + c (a p) p = 0 in ZMod l!
    have hsplit_sum : (I.map (fun i => c i p)).sum =
        c (a p) p + (I.map (fun i => if fastEq i (a p) then (0 : ZMod l) else c i p)).sum := by
      have hgen : ∀ (L : List ℕ), L.Nodup → a p ∈ L →
          (L.map (fun i => c i p)).sum =
          c (a p) p + (L.map (fun i => if fastEq i (a p) then (0 : ZMod l) else c i p)).sum := by
        intro L hnd hmem
        induction L with
        | nil => simp at hmem
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          rcases List.mem_cons.mp hmem with hxa | hxs
          · have hrest : (xs.map (fun i => if fastEq i (a p) then (0 : ZMod l) else c i p)).sum =
                (xs.map (fun i => c i p)).sum := by
              congr 1
              refine List.map_congr_left (fun y hy => ?_)
              have hne : y ≠ a p := fun h => hnd.1 (hxa ▸ h ▸ hy)
              simp [fastEq_eq_false_iff.mpr hne]
            have hxx : fastEq x (a p) = true := fastEq_iff.mpr hxa.symm
            simp only [List.map_cons, List.sum_cons, hxx, ↓reduceIte, zero_add, hrest]
            rw [hxa]
          · have hne : x ≠ a p := fun h => hnd.1 (h ▸ hxs)
            have hxf : fastEq x (a p) = false := fastEq_eq_false_iff.mpr hne
            simp only [List.map_cons, List.sum_cons, hxf, Bool.false_eq_true, ↓reduceIte,
              ih hnd.2 hxs]
            ring
      exact hgen I hI_nodup haI
    have hc_deep : c (a p) p = (((l - sumOthers) % l : ℕ) : ZMod l) := by
      rw [hsum_I, ← hsumO_cast] at hsplit_sum
      have hneg : c (a p) p = -(sumOthers : ZMod l) := eq_neg_of_add_eq_zero_left hsplit_sum.symm
      rw [hneg, ZMod.natCast_mod]
      have hadd : (sumOthers : ZMod l) + ((l - sumOthers : ℕ) : ZMod l) = 0 := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (by omega), ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_right hadd).symm
    refine List.map_congr_left (fun i hi => ?_)
    by_cases hia : fastEq i (a p)
    · rw [hia]; simp only [↓reduceIte]
      have heq := fastEq_iff.mp hia
      subst heq
      rw [hc_deep, ZMod.val_natCast, Nat.mod_mod]
    · rw [Bool.eq_false_iff.mpr hia]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : i ≠ a p := fastEq_eq_false_iff.mp (Bool.eq_false_iff.mpr hia)
      rw [← hvp_eq i hi hne, ZMod.val_natCast]
  · have hmemF : listMemNat (a p) I = false :=
      Bool.eq_false_iff.mpr (fun ht => haI (listMemNat_iff.mp ht))
    rw [hmemF]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsumO_z : (sumOthers : ZMod l) = 0 := by
      rw [hsumO_cast, ← hsum_I]
      congr 1
      refine List.map_congr_left (fun i hi => ?_)
      have hne : i ≠ a p := fun h => haI (h ▸ hi)
      simp [fastEq_eq_false_iff.mpr hne]
    have hsumO_0 : sumOthers = 0 := by
      have hdvd := (ZMod.natCast_eq_zero_iff sumOthers l).mp hsumO_z
      exact Nat.eq_zero_of_dvd_of_lt hdvd hsumO_lt
    rw [fastZero_iff.mpr hsumO_0]; simp only [↓reduceIte, Option.some.injEq]
    refine List.map_congr_left (fun i hi => ?_)
    have hne : i ≠ a p := fun h => haI (h ▸ hi)
    rw [← hvp_eq i hi hne, ZMod.val_natCast]

/-- Check if residue `M mod qp` is killed by Euler's criterion `(M + i)^e ≠ A_i^e (mod qp)`
for at least one position `i` in `IA` (`(i, A_i^e mod qp)` pairs). -/
def eulerKillsM (qp e M : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (i, Ae) :: rest =>
    let v := (M + i) % qp
    (!fastZero v && !fastEq (powModNat v e qp) Ae) || eulerKillsM qp e M rest

private theorem eulerKillsM_sound {qp l g : ℕ} (hqp : Nat.Prime qp) (hqp2048 : qp ≤ 2048)
    (hgl : g ∣ l) (hgq : g ∣ qp - 1) (M : ℕ) :
    ∀ {IA : List (ℕ × ℕ)},
      eulerKillsM qp ((qp - 1) / g) M IA = true →
      (∀ ia ∈ IA, ∃ A : ℕ, ia.2 = powModNat A ((qp - 1) / g) qp ∧
        ∃ u : ZMod qp, (M : ZMod qp) + (ia.1 : ZMod qp) = (A : ZMod qp) * u ^ l) →
      False
  | [], h, _ => by simp [eulerKillsM] at h
  | (i, Ae) :: rest, h, hall => by
    unfold eulerKillsM at h
    rw [Bool.or_eq_true] at h
    rcases h with hhead | htail
    · rw [Bool.and_eq_true] at hhead
      have hv0 : (M + i) % qp ≠ 0 := fastZero_eq_false_iff.mp (by simpa using hhead.1)
      have hne : powModNat ((M + i) % qp) ((qp - 1) / g) qp ≠ Ae :=
        fastEq_eq_false_iff.mp (by simpa using hhead.2)
      rcases hall (i, Ae) List.mem_cons_self with ⟨A, hAe, u, hu⟩
      dsimp only at hAe hu
      have hx0 : ((M : ZMod qp) + (i : ZMod qp)) ≠ 0 := by
        intro hz
        have hz' : ((M + i : ℕ) : ZMod qp) = 0 := by simpa [Nat.cast_add] using hz
        exact hv0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ qp).mp hz'))
      have heul := euler_pow_eq_of_eq_mul_pow hqp hgl hgq hx0 hu
      have he_lt : (qp - 1) / g < 2048 := lt_of_le_of_lt (Nat.div_le_self _ _) (by have := hqp.two_le; omega)
      have hlhs : (((powModNat ((M + i) % qp) ((qp - 1) / g) qp : ℕ) : ZMod qp)) =
          ((M : ZMod qp) + (i : ZMod qp)) ^ ((qp - 1) / g) := by
        rw [powModNat_cast _ _ _ he_lt, ZMod.natCast_mod, Nat.cast_add]
      have hrhs : ((Ae : ℕ) : ZMod qp) = ((A : ℕ) : ZMod qp) ^ ((qp - 1) / g) := by
        rw [hAe, powModNat_cast _ _ _ he_lt]
      have hcast_eq : ((powModNat ((M + i) % qp) ((qp - 1) / g) qp : ℕ) : ZMod qp) =
          ((Ae : ℕ) : ZMod qp) := by
        rw [hlhs, hrhs, heul]
      have hlt1 : powModNat ((M + i) % qp) ((qp - 1) / g) qp < qp := powModNat_lt hqp.pos
      have hlt2 : Ae < qp := hAe ▸ powModNat_lt hqp.pos
      have : NeZero qp := ⟨hqp.ne_zero⟩
      have hval := congr_arg ZMod.val hcast_eq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact hne hval
    · exact eulerKillsM_sound hqp hqp2048 hgl hgq M htail (fun ia hia => hall ia (List.mem_cons_of_mem _ hia))

def allMKilledAux (qp e : ℕ) (IA : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  allRangeFuel 11 0 n (fun M => eulerKillsM qp e M IA)

private theorem allMKilledAux_sound {qp e : ℕ} {IA : List (ℕ × ℕ)} :
    ∀ (n : ℕ), allMKilledAux qp e IA n = true → ∀ M < n, eulerKillsM qp e M IA = true := by
  intro n h M hM
  have h1 := allRangeFuel_sound (fun M => eulerKillsM qp e M IA) 11 0 n h M hM
  simpa using h1

/-- **Pure-Algebraic Residue Classification at `k = 6` for Primes `q ≥ 5`**:
Any `LemmaXLocallyFeasible q 6` (`q ≥ 5`) forces `a 5 % 5 = 0` and
`(a 2 % 2, a 3 % 3) ∈ {(0, 2), (1, 0)}`, hence `I = {0, 2, 4, 5}` or `I = {0, 1, 3, 5}`! -/
theorem lemmaX_k6_prime_residues {q : ℕ} (hq5 : 5 ≤ q)
    {a : primesBelowFinset 6 → ℕ} {c : ℕ → primesBelowFinset 6 → ZMod q}
    (hval : ∀ i ∈ Finset.range 6, ∀ p : primesBelowFinset 6, i ≠ a p →
      c i p = ((Int.natAbs ((i : ℤ) - (a p : ℤ))).factorization p.1 : ZMod q))
    (hcol : ∀ p : primesBelowFinset 6, ∑ i ∈ lemmaXActiveSet 6 a, c i p = 0)
    (hX1 : ∀ S ⊆ primesBelowFinset 6,
      ((lemmaXActiveSet 6 a).filter
        (fun i => ∀ p : primesBelowFinset 6, p.1 ∉ S → c i p = 0)).card ≤ nu q S.card) :
    let h2 : 2 ∈ primesBelowFinset 6 := by decide
    let h3 : 3 ∈ primesBelowFinset 6 := by decide
    let h5 : 5 ∈ primesBelowFinset 6 := by decide
    a ⟨5, h5⟩ % 5 = 0 ∧
      ((a ⟨2, h2⟩ % 2 = 0 ∧ a ⟨3, h3⟩ % 3 = 2) ∨
       (a ⟨2, h2⟩ % 2 = 1 ∧ a ⟨3, h3⟩ % 3 = 0)) := by
  have h2 : 2 ∈ primesBelowFinset 6 := by decide
  have h3 : 3 ∈ primesBelowFinset 6 := by decide
  have h5 : 5 ∈ primesBelowFinset 6 := by decide
  let r2 := a ⟨2, h2⟩ % 2
  let r3 := a ⟨3, h3⟩ % 3
  let r5 := a ⟨5, h5⟩ % 5
  have hr2 : r2 < 2 := Nat.mod_lt _ (by decide)
  have hr3 : r3 < 3 := Nat.mod_lt _ (by decide)
  have hr5 : r5 < 5 := Nat.mod_lt _ (by decide)
  have hI_le4 : (lemmaXActiveSet 6 a).card ≤ 4 := by
    have h := hX1 (primesBelowFinset 6) (Finset.Subset.refl _)
    have hfilt : (lemmaXActiveSet 6 a).filter
        (fun i => ∀ p : primesBelowFinset 6, p.1 ∉ primesBelowFinset 6 → c i p = 0) =
        lemmaXActiveSet 6 a := by
      apply Finset.filter_true_of_mem
      intro _ _ p hp; exact absurd p.2 hp
    have hc3 : (primesBelowFinset 6).card = 3 := by decide
    rw [hfilt, hc3] at h
    exact le_trans h (nu_three_le_four_of_five_le hq5)
  have hI_sub : (Finset.range 6).filter (fun i => i = 0 ∨ i = 5 ∨ i % 2 = r2 ∨ i % 3 = r3) ⊆
      lemmaXActiveSet 6 a := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hir, hc⟩
    rw [lemmaXActiveSet, Finset.mem_filter]
    refine ⟨hir, ?_⟩
    rcases hc with rfl | rfl | h2' | h3'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨⟨2, h2⟩, h2'⟩)
    · exact Or.inr (Or.inr ⟨⟨3, h3⟩, h3'⟩)
  have hcard_ge4 : 4 ≤ ((Finset.range 6).filter
      (fun i => i = 0 ∨ i = 5 ∨ i % 2 = r2 ∨ i % 3 = r3)).card := by
    have h : ∀ u < 2, ∀ v < 3,
        4 ≤ ((Finset.range 6).filter (fun i => i = 0 ∨ i = 5 ∨ i % 2 = u ∨ i % 3 = v)).card := by
      decide
    exact h r2 hr2 r3 hr3
  have hr5_eq0 : r5 = 0 := by
    by_contra hne0
    have h5_ge : 6 ≤ a ⟨5, h5⟩ % 5 + 5 := by dsimp [r5] at hne0; omega
    have h5_zero : ∀ i ∈ lemmaXActiveSet 6 a, c i ⟨5, h5⟩ = 0 :=
      lemmaX_col_zero_of_card_le_one hval hcol ⟨5, h5⟩ h5_ge
    have hS23 : ({2, 3} : Finset ℕ) ⊆ primesBelowFinset 6 := by decide
    have h3le := hX1 {2, 3} hS23
    have hfilt : (lemmaXActiveSet 6 a).filter
        (fun i => ∀ p : primesBelowFinset 6, p.1 ∉ ({2, 3} : Finset ℕ) → c i p = 0) =
        lemmaXActiveSet 6 a := by
      apply Finset.filter_true_of_mem
      intro i hi p hp
      have hp5 : p = ⟨5, h5⟩ := by
        apply Subtype.ext
        have hpm := mem_primesBelowFinset.mp p.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rcases hpm with ⟨hlt, hpr⟩
        interval_cases p.1
        · exact absurd hpr (by decide)
        · exact absurd hpr (by decide)
        · exact absurd rfl hp.1
        · exact absurd rfl hp.2
        · exact absurd hpr (by decide)
        · rfl
      rw [hp5]; exact h5_zero i hi
    rw [hfilt, (by decide : ({2, 3} : Finset ℕ).card = 2), nu_two (by omega)] at h3le
    have := Finset.card_le_card hI_sub
    omega
  refine ⟨hr5_eq0, ?_⟩
  have hle4_23 : ((Finset.range 6).filter
      (fun i => i = 0 ∨ i = 5 ∨ i % 2 = r2 ∨ i % 3 = r3)).card ≤ 4 :=
    le_trans (Finset.card_le_card hI_sub) hI_le4
  have hcases : ∀ u < 2, ∀ v < 3,
      ((Finset.range 6).filter (fun i => i = 0 ∨ i = 5 ∨ i % 2 = u ∨ i % 3 = v)).card ≤ 4 →
      (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 0) := by
    decide
  exact hcases r2 hr2 r3 hr3 hle4_23

/-- Build `(i, A_i ^ e mod qp)` pairs for `k = 6` (`primes = [2, 3, 5]`) and verify Euler's criterion. -/
def buildIA3 (qp e : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → List (ℕ × ℕ)
  | i :: is, c2 :: c2s, c3 :: c3s, c5 :: c5s =>
    let A := (((powModNat 2 c2 qp * powModNat 3 c3 qp) % qp) * powModNat 5 c5 qp) % qp
    (i, powModNat A e qp) :: buildIA3 qp e is c2s c3s c5s
  | _, _, _, _ => []

def checkK6Lift (q : ℕ) (I : List ℕ) (sievePrimes : List ℕ) (a2 a3 a5 : ℕ) : Bool :=
  match liftCol q 2 a2 I, liftCol q 3 a3 I, liftCol q 5 a5 I with
  | some c2, some c3, some c5 =>
    sievePrimes.any (fun qp =>
      let e := (qp - 1) / q
      allMKilledAux qp e (buildIA3 qp e I c2 c3 c5) qp)
  | _, _, _ => true

def checkK6Side (q r2 r3 : ℕ) (I : List ℕ) (sievePrimes : List ℕ) : Bool :=
  let a2s := [r2, r2 + 2, r2 + 4, r2 + 6]
  let a3s := [r3, r3 + 3, r3 + 6]
  let a5s := [0, 5, 10, 15, 20]
  a2s.all (fun a2 => a3s.all (fun a3 => a5s.all (fun a5 =>
    checkK6Lift q I sievePrimes a2 a3 a5)))

def checkK6Prime (q : ℕ) (sievePrimes : List ℕ) : Bool :=
  sievePrimes.all (fun qp => fastLe qp 2048 && isPrimeFast2200 qp && fastZero ((qp - 1) % q)) &&
  checkK6Side q 0 2 [0, 2, 4, 5] sievePrimes &&
  checkK6Side q 1 0 [0, 1, 3, 5] sievePrimes

private def k6PrimeSpecs : List (ℕ × List ℕ) :=
  [(5, [11]), (7, [29]), (11, [23, 67]), (13, [53]), (17, [103]), (19, [191]),
   (23, [47]), (29, [59]), (31, [311]), (37, [149]), (41, [83]), (43, [173]),
   (47, [283]), (53, [107]), (59, [709]), (61, [367]), (67, [269]), (71, [569]),
   (73, [293]), (79, [317]), (83, [167]), (89, [179]), (97, [389]), (101, [607]),
   (103, [619]), (107, [643]), (109, [1091])]

private theorem verify_k6_primes_p1 :
    (k6PrimeSpecs.take 7).all (fun p => checkK6Prime p.1 p.2) = true := by decide

private theorem verify_k6_primes_p2 :
    ((k6PrimeSpecs.drop 7).take 7).all (fun p => checkK6Prime p.1 p.2) = true := by decide

private theorem verify_k6_primes_q59 :
    checkK6Prime 59 [709] = true := by decide

private theorem verify_k6_primes_q61_67 :
    ([(61, [367]), (67, [269])] : List (ℕ × List ℕ)).all (fun p => checkK6Prime p.1 p.2) = true := by decide

private theorem verify_k6_primes_q71 :
    checkK6Prime 71 [569] = true := by decide

private theorem verify_k6_primes_q73_79_83_89 :
    ([(73, [293]), (79, [317]), (83, [167]), (89, [179])] : List (ℕ × List ℕ)).all
      (fun p => checkK6Prime p.1 p.2) = true := by decide

private theorem verify_k6_primes_q97 :
    checkK6Prime 97 [389] = true := by decide

private theorem verify_k6_primes_q101 :
    checkK6Prime 101 [607] = true := by decide

private theorem verify_k6_primes_q103 :
    checkK6Prime 103 [619] = true := by decide

private theorem verify_k6_primes_q107 :
    checkK6Prime 107 [643] = true := by decide

private theorem verify_k6_primes_q109a :
    ([1091] : List ℕ).all (fun qp => fastLe qp 2048 && isPrimeFast2200 qp && fastZero ((qp - 1) % 109)) = true := by
  decide

private theorem verify_k6_primes_q109b :
    checkK6Side 109 0 2 [0, 2, 4, 5] [1091] = true := by decide

private theorem verify_k6_primes_q109c :
    checkK6Side 109 1 0 [0, 1, 3, 5] [1091] = true := by decide

private theorem verify_k6_primes_q109 :
    checkK6Prime 109 [1091] = true := by
  unfold checkK6Prime
  rw [verify_k6_primes_q109a, verify_k6_primes_q109b, verify_k6_primes_q109c]
  rfl

private theorem verify_k6_primes_a :
    (k6PrimeSpecs.take 14).all (fun p => checkK6Prime p.1 p.2) = true := by
  have hsplit : k6PrimeSpecs.take 14 = k6PrimeSpecs.take 7 ++ (k6PrimeSpecs.drop 7).take 7 := by
    decide
  rw [hsplit, List.all_append, verify_k6_primes_p1, verify_k6_primes_p2]; rfl

private theorem verify_k6_primes_b :
    (k6PrimeSpecs.drop 14).all (fun p => checkK6Prime p.1 p.2) = true := by
  have hsplit : k6PrimeSpecs.drop 14 =
      [(59, [709])] ++ [(61, [367]), (67, [269])] ++ [(71, [569])] ++
      [(73, [293]), (79, [317]), (83, [167]), (89, [179])] ++
      [(97, [389])] ++ [(101, [607])] ++ [(103, [619])] ++ [(107, [643])] ++ [(109, [1091])] := by
    decide
  rw [hsplit]
  simp only [List.all_append, verify_k6_primes_q61_67, verify_k6_primes_q73_79_83_89]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    verify_k6_primes_q59, verify_k6_primes_q71,
    verify_k6_primes_q97, verify_k6_primes_q101,
    verify_k6_primes_q103, verify_k6_primes_q107, verify_k6_primes_q109]

private theorem buildIA3_spec {q qp e : ℕ} (hq2048 : q ≤ 2048) (hq_pos : 0 < q) {I : List ℕ}
    {c : ℕ → primesBelowFinset 6 → ZMod q}
    (h2 : 2 ∈ primesBelowFinset 6) (h3 : 3 ∈ primesBelowFinset 6) (h5 : 5 ∈ primesBelowFinset 6)
    {M : ZMod qp}
    (hX3 : ∀ i ∈ I, ∃ u : ZMod qp,
      M + (i : ZMod qp) =
        (∏ p ∈ (primesBelowFinset 6).attach, (p.1 : ZMod qp) ^ (c i p).val) * u ^ q) :
    ∀ ia ∈ buildIA3 qp e I (I.map (fun i => (c i ⟨2, h2⟩).val))
        (I.map (fun i => (c i ⟨3, h3⟩).val)) (I.map (fun i => (c i ⟨5, h5⟩).val)),
      ∃ A : ℕ, ia.2 = powModNat A e qp ∧
        ∃ u : ZMod qp, M + (ia.1 : ZMod qp) = (A : ZMod qp) * u ^ q := by
  have : NeZero q := ⟨by omega⟩
  have hprod_eq : ∀ i : ℕ,
      (∏ p ∈ (primesBelowFinset 6).attach, (p.1 : ZMod qp) ^ (c i p).val) =
      (((((powModNat 2 (c i ⟨2, h2⟩).val qp * powModNat 3 (c i ⟨3, h3⟩).val qp) % qp) *
        powModNat 5 (c i ⟨5, h5⟩).val qp) % qp : ℕ) : ZMod qp) := by
    intro i
    have hset : primesBelowFinset 6 = {2, 3, 5} := by decide
    have hattach : (primesBelowFinset 6).attach = {⟨2, h2⟩, ⟨3, h3⟩, ⟨5, h5⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
      have hx' : x ∈ ({2, 3, 5} : Finset ℕ) := hset ▸ hx
      simpa using hx'
    have hv2 : (c i ⟨2, h2⟩).val < 2048 := lt_of_lt_of_le (ZMod.val_lt _) hq2048
    have hv3 : (c i ⟨3, h3⟩).val < 2048 := lt_of_lt_of_le (ZMod.val_lt _) hq2048
    have hv5 : (c i ⟨5, h5⟩).val < 2048 := lt_of_lt_of_le (ZMod.val_lt _) hq2048
    rw [hattach, Finset.prod_insert (by simp), Finset.prod_pair (by simp)]
    simp only [ZMod.natCast_mod, Nat.cast_mul, powModNat_cast _ _ _ hv2,
      powModNat_cast _ _ _ hv3, powModNat_cast _ _ _ hv5]
    ring
  induction I with
  | nil => intro _ h; simp [buildIA3] at h
  | cons i is ih =>
    intro ia hia
    simp only [List.map_cons, buildIA3, List.mem_cons] at hia
    rcases hia with rfl | htail
    · rcases hX3 i List.mem_cons_self with ⟨u, hu⟩
      rw [hprod_eq i] at hu
      exact ⟨_, rfl, u, hu⟩
    · exact ih (fun j hj => hX3 j (List.mem_cons_of_mem i hj)) ia htail

private theorem checkK6Prime_sound {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hq2048 : q ≤ 2048)
    {sievePrimes : List ℕ} (hok : checkK6Prime q sievePrimes = true) :
    ¬ LemmaXLocallyFeasible q 6 := by
  rintro ⟨a, c, ha_lt, hval, hcol, hX1, _, hX3⟩
  unfold checkK6Prime at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hsp_ok, hsideA⟩, hsideB⟩
  have h2 : 2 ∈ primesBelowFinset 6 := by decide
  have h3 : 3 ∈ primesBelowFinset 6 := by decide
  have h5 : 5 ∈ primesBelowFinset 6 := by decide
  have hres := lemmaX_k6_prime_residues hq5 hval hcol hX1
  have ha2_lt : a ⟨2, h2⟩ < 8 := by
    have h := ha_lt ⟨2, h2⟩
    have hpow : 2 ^ lemmaXTpow 2 6 = 8 := by decide
    simpa [hpow] using h
  have ha3_lt : a ⟨3, h3⟩ < 9 := by
    have h := ha_lt ⟨3, h3⟩
    have hpow : 3 ^ lemmaXTpow 3 6 = 9 := by decide
    simpa [hpow] using h
  have ha5_lt : a ⟨5, h5⟩ < 25 := by
    have h := ha_lt ⟨5, h5⟩
    have hpow : 5 ^ lemmaXTpow 5 6 = 25 := by decide
    simpa [hpow] using h
  have ha5_mem : a ⟨5, h5⟩ ∈ [0, 5, 10, 15, 20] := by
    have h5mod : a ⟨5, h5⟩ % 5 = 0 := hres.1
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hkill_side : ∀ (r2 r3 : ℕ) (I : List ℕ),
      a ⟨2, h2⟩ % 2 = r2 → a ⟨3, h3⟩ % 3 = r3 →
      I.Nodup → I.toFinset = lemmaXActiveSet 6 a →
      checkK6Side q r2 r3 I sievePrimes = true → False := by
    intro r2 r3 I hr2 hr3 hInd hIeq hside
    have ha2_mem : a ⟨2, h2⟩ ∈ [r2, r2 + 2, r2 + 4, r2 + 6] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have ha3_mem : a ⟨3, h3⟩ ∈ [r3, r3 + 3, r3 + 6] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hlift_ok : checkK6Lift q I sievePrimes (a ⟨2, h2⟩) (a ⟨3, h3⟩) (a ⟨5, h5⟩) = true := by
      unfold checkK6Side at hside
      exact List.all_eq_true.mp
        (List.all_eq_true.mp (List.all_eq_true.mp hside _ ha2_mem) _ ha3_mem) _ ha5_mem
    unfold checkK6Lift at hlift_ok
    have hp24 : (6 : ℕ) ≤ 2 ^ 4 := by decide
    have hp34 : (6 : ℕ) ≤ 3 ^ 4 := by decide
    have hp54 : (6 : ℕ) ≤ 5 ^ 4 := by decide
    have ha2_4 : a ⟨2, h2⟩ < 2 ^ 4 := by omega
    have ha3_4 : a ⟨3, h3⟩ < 3 ^ 4 := by omega
    have ha5_4 : a ⟨5, h5⟩ < 5 ^ 4 := by omega
    rw [liftCol_eq_actual (by omega) hval hcol ⟨2, h2⟩ hp24 ha2_4 hInd hIeq,
        liftCol_eq_actual (by omega) hval hcol ⟨3, h3⟩ hp34 ha3_4 hInd hIeq,
        liftCol_eq_actual (by omega) hval hcol ⟨5, h5⟩ hp54 ha5_4 hInd hIeq] at hlift_ok
    dsimp only at hlift_ok
    rcases List.any_eq_true.mp hlift_ok with ⟨qp, hqp_mem, hkillM⟩
    have hqp_spec := List.all_eq_true.mp hsp_ok qp hqp_mem
    simp only [Bool.and_eq_true, fastLe_iff, fastZero_iff] at hqp_spec
    have hqp_prime : Nat.Prime qp := (isPrimeFast2200_iff (by omega)).mp hqp_spec.1.2
    have hq_dvd : q ∣ qp - 1 := Nat.dvd_of_mod_eq_zero hqp_spec.2
    have : NeZero qp := ⟨hqp_prime.ne_zero⟩
    rcases hX3 qp hqp_prime with ⟨M, _, hM_spec⟩
    have hkill_val := allMKilledAux_sound qp hkillM M.val (ZMod.val_lt M)
    apply eulerKillsM_sound hqp_prime hqp_spec.1.1 (dvd_refl q) hq_dvd M.val hkill_val
    refine buildIA3_spec hq2048 hq.pos h2 h3 h5 (fun i hi => ?_)
    rw [ZMod.natCast_zmod_val]
    exact hM_spec i (hIeq ▸ List.mem_toFinset.mpr hi)
  rcases hres.2 with ⟨hr2, hr3⟩ | ⟨hr2, hr3⟩
  · have hIeq : ([0, 2, 4, 5] : List ℕ).toFinset = lemmaXActiveSet 6 a := by
      ext i
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        lemmaXActiveSet, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨by decide, Or.inl rfl⟩
        · exact ⟨by decide, Or.inr (Or.inr ⟨⟨2, h2⟩, by dsimp; omega⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inr ⟨⟨2, h2⟩, by dsimp; omega⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
      · rintro ⟨hi6, hcond⟩
        rcases hcond with rfl | rfl | ⟨p, hp⟩
        · left; rfl
        · right; right; right; rfl
        · have hpm := mem_primesBelowFinset.mp p.2
          have hplt : p.1 < 6 := hpm.1
          have h5mod : a ⟨5, h5⟩ % 5 = 0 := hres.1
          interval_cases p1 : p.1
          · exact absurd hpm.2 (by decide)
          · exact absurd hpm.2 (by decide)
          · have hp_eq : p = ⟨2, h2⟩ := Subtype.ext p1
            rw [hp_eq] at hp; omega
          · have hp_eq : p = ⟨3, h3⟩ := Subtype.ext p1
            rw [hp_eq] at hp; omega
          · exact absurd hpm.2 (by decide)
          · have hp_eq : p = ⟨5, h5⟩ := Subtype.ext p1
            rw [hp_eq] at hp; omega
    exact hkill_side 0 2 [0, 2, 4, 5] hr2 hr3 (by decide) hIeq hsideA
  · have hIeq : ([0, 1, 3, 5] : List ℕ).toFinset = lemmaXActiveSet 6 a := by
      ext i
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        lemmaXActiveSet, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨by decide, Or.inl rfl⟩
        · exact ⟨by decide, Or.inr (Or.inr ⟨⟨2, h2⟩, by dsimp; omega⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inr ⟨⟨2, h2⟩, by dsimp; omega⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
      · rintro ⟨hi6, hcond⟩
        rcases hcond with rfl | rfl | ⟨p, hp⟩
        · left; rfl
        · right; right; right; rfl
        · have hpm := mem_primesBelowFinset.mp p.2
          have hplt : p.1 < 6 := hpm.1
          have h5mod : a ⟨5, h5⟩ % 5 = 0 := hres.1
          interval_cases p1 : p.1
          · exact absurd hpm.2 (by decide)
          · exact absurd hpm.2 (by decide)
          · have hp_eq : p = ⟨2, h2⟩ := Subtype.ext p1
            rw [hp_eq] at hp; omega
          · have hp_eq : p = ⟨3, h3⟩ := Subtype.ext p1
            rw [hp_eq] at hp; omega
          · exact absurd hpm.2 (by decide)
          · have hp_eq : p = ⟨5, h5⟩ := Subtype.ext p1
            rw [hp_eq] at hp; omega
    exact hkill_side 1 0 [0, 1, 3, 5] hr2 hr3 (by decide) hIeq hsideB

/-- **100% Unconditional Exclusion of `k = 6` for ALL 27 Primes `5 ≤ q ≤ 109`**. -/
theorem lemmaX_infeasible_primes_6 {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hq109 : q ≤ 109) :
    ¬ LemmaXLocallyFeasible q 6 := by
  have hall_ok : k6PrimeSpecs.all (fun p => checkK6Prime p.1 p.2) = true := by
    rw [← List.take_append_drop 14 k6PrimeSpecs, List.all_append,
      verify_k6_primes_a, verify_k6_primes_b]
    rfl
  have hcover : allRangeFuel 7 5 105
      (fun n => !isPrimeFast2200 n || listMemNat n (k6PrimeSpecs.map Prod.fst)) = true := by
    decide
  have h := allRangeFuel_sound _ 7 5 105 hcover (q - 5) (by omega)
  have heq : 5 + (q - 5) = q := by omega
  rw [heq] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', listMemNat_iff] at h
  have hmem_fst : q ∈ k6PrimeSpecs.map Prod.fst := by
    rcases h with hnp | hmem
    · exact absurd ((isPrimeFast2200_iff (by omega)).mpr hq) (by rw [hnp]; decide)
    · exact hmem
  rcases List.mem_map.mp hmem_fst with ⟨⟨q', sp⟩, hmem, hqq'⟩
  dsimp only at hqq'
  subst hqq'
  exact checkK6Prime_sound hq hq5 (by omega) (List.all_eq_true.mp hall_ok (q', sp) hmem)

/-! ### `k = 8` Pure-Kernel `(X1)` + Euler Sieve (`l ∈ {4, 5, 7, 11, 13}`) -/

def buildIA4 (qp e : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List (ℕ × ℕ)
  | i :: is, c2 :: c2s, c3 :: c3s, c5 :: c5s, c7 :: c7s =>
    let A := (((((powModNat 2 c2 qp * powModNat 3 c3 qp) % qp) * powModNat 5 c5 qp) % qp) *
      powModNat 7 c7 qp) % qp
    (i, powModNat A e qp) :: buildIA4 qp e is c2s c3s c5s c7s
  | _, _, _, _, _ => []

private theorem buildIA4_spec {l qp e : ℕ} (hl2048 : l ≤ 2048) (hl_pos : 0 < l) {I : List ℕ}
    {c : ℕ → primesBelowFinset 8 → ZMod l}
    (h2 : 2 ∈ primesBelowFinset 8) (h3 : 3 ∈ primesBelowFinset 8)
    (h5 : 5 ∈ primesBelowFinset 8) (h7 : 7 ∈ primesBelowFinset 8)
    {M : ZMod qp}
    (hX3 : ∀ i ∈ I, ∃ u : ZMod qp,
      M + (i : ZMod qp) =
        (∏ p ∈ (primesBelowFinset 8).attach, (p.1 : ZMod qp) ^ (c i p).val) * u ^ l) :
    ∀ ia ∈ buildIA4 qp e I
        (I.map (fun i => (c i ⟨2, h2⟩).val))
        (I.map (fun i => (c i ⟨3, h3⟩).val))
        (I.map (fun i => (c i ⟨5, h5⟩).val))
        (I.map (fun i => (c i ⟨7, h7⟩).val)),
      ∃ A : ℕ, ia.2 = powModNat A e qp ∧
        ∃ u : ZMod qp, M + (ia.1 : ZMod qp) = (A : ZMod qp) * u ^ l := by
  have : NeZero l := ⟨by omega⟩
  have hprod_eq : ∀ i : ℕ,
      (∏ p ∈ (primesBelowFinset 8).attach, (p.1 : ZMod qp) ^ (c i p).val) =
      (((((((powModNat 2 (c i ⟨2, h2⟩).val qp * powModNat 3 (c i ⟨3, h3⟩).val qp) % qp) *
        powModNat 5 (c i ⟨5, h5⟩).val qp) % qp) * powModNat 7 (c i ⟨7, h7⟩).val qp) % qp : ℕ) :
        ZMod qp) := by
    intro i
    have hset : primesBelowFinset 8 = {2, 3, 5, 7} := by decide
    have hattach : (primesBelowFinset 8).attach = {⟨2, h2⟩, ⟨3, h3⟩, ⟨5, h5⟩, ⟨7, h7⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
      have hx' : x ∈ ({2, 3, 5, 7} : Finset ℕ) := hset ▸ hx
      simpa using hx'
    have hv2 : (c i ⟨2, h2⟩).val < 2048 := lt_of_lt_of_le (ZMod.val_lt _) hl2048
    have hv3 : (c i ⟨3, h3⟩).val < 2048 := lt_of_lt_of_le (ZMod.val_lt _) hl2048
    have hv5 : (c i ⟨5, h5⟩).val < 2048 := lt_of_lt_of_le (ZMod.val_lt _) hl2048
    have hv7 : (c i ⟨7, h7⟩).val < 2048 := lt_of_lt_of_le (ZMod.val_lt _) hl2048
    rw [hattach, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_pair (by simp)]
    simp only [ZMod.natCast_mod, Nat.cast_mul, powModNat_cast _ _ _ hv2,
      powModNat_cast _ _ _ hv3, powModNat_cast _ _ _ hv5, powModNat_cast _ _ _ hv7]
    ring
  induction I with
  | nil => intro _ h; simp [buildIA4] at h
  | cons i is ih =>
    intro ia hia
    simp only [List.map_cons, buildIA4, List.mem_cons] at hia
    rcases hia with rfl | htail
    · rcases hX3 i List.mem_cons_self with ⟨u, hu⟩
      rw [hprod_eq i] at hu
      exact ⟨_, rfl, u, hu⟩
    · exact ih (fun j hj => hX3 j (List.mem_cons_of_mem i hj)) ia htail

def dedupInsertCol (col : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [col]
  | x :: xs => if x == col then x :: xs else x :: dedupInsertCol col xs

private theorem mem_dedupInsertCol {col y : List ℕ} :
    ∀ {L : List (List ℕ)}, y ∈ dedupInsertCol col L ↔ y = col ∨ y ∈ L
  | [] => by simp [dedupInsertCol]
  | x :: xs => by
    unfold dedupInsertCol
    by_cases hxc : (x == col) = true
    · rw [hxc]; simp only [↓reduceIte, List.mem_cons]
      have heq : x = col := beq_iff_eq.mp hxc
      subst heq
      constructor
      · intro h; exact Or.inr h
      · intro h
        rcases h with rfl | h'
        · exact Or.inl rfl
        · exact h'
    · rw [Bool.eq_false_iff.mpr hxc]; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        mem_dedupInsertCol]
      tauto

def collectLifts (l p : ℕ) (I : List ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | a :: rest =>
    let tail := collectLifts l p I rest
    match liftCol l p a I with
    | some col => dedupInsertCol col tail
    | none => tail

private theorem mem_collectLifts {l p : ℕ} {I : List ℕ} :
    ∀ {as : List ℕ} {a : ℕ} {col : List ℕ},
      a ∈ as → liftCol l p a I = some col → col ∈ collectLifts l p I as
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | a0 :: rest, a, col, hmem, hlift => by
    unfold collectLifts
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [hlift]; exact mem_dedupInsertCol.mpr (Or.inl rfl)
    · cases h0 : liftCol l p a0 I with
      | none => exact mem_collectLifts hrest hlift
      | some col0 => exact mem_dedupInsertCol.mpr (Or.inr (mem_collectLifts hrest hlift))

def allSubsets4 : List (List ℕ) :=
  [[], [2], [3], [5], [7], [2, 3], [2, 5], [2, 7], [3, 5], [3, 7], [5, 7],
   [2, 3, 5], [2, 3, 7], [2, 5, 7], [3, 5, 7], [2, 3, 5, 7]]

def k8X1Fails (nuList : List ℕ) (r2 r3 r5 r7 : ℕ) (I : List ℕ) : Bool :=
  let asgn : List (ℕ × ℕ) := [(2, r2), (3, r3), (5, r5), (7, r7)]
  allSubsets4.any (fun S =>
    fastLt (nuList.getD S.length 0) (I.filter (notKilledAssigned 8 asgn S)).length)

def checkK8SieveTuple (r3 r5 : ℕ) (I c2 c3 c5 c7 : List ℕ) (sieveSpecs : List (ℕ × ℕ)) : Bool :=
  sieveSpecs.any (fun (qp, g) =>
    let e := (qp - 1) / g
    let IA := buildIA4 qp e I c2 c3 c5 c7
    if fastEq qp 3 then eulerKillsM 3 e ((3 - r3) % 3) IA
    else if fastEq qp 5 then eulerKillsM 5 e ((5 - r5) % 5) IA
    else allMKilledAux qp e IA qp)

def checkK8Residue (l : ℕ) (nuList : List ℕ) (sieveSpecs : List (ℕ × ℕ))
    (r2 r3 r5 r7 : ℕ) : Bool :=
  let I := (List.range 8).filter (fun i =>
    fastEq i 0 || fastEq i 7 || fastEq (i % 2) r2 || fastEq (i % 3) r3 ||
    fastEq (i % 5) r5 || fastEq (i % 7) r7)
  if k8X1Fails nuList r2 r3 r5 r7 I then true
  else
    let c2s := collectLifts l 2 I [r2, r2 + 2, r2 + 4, r2 + 6]
    let c3s := collectLifts l 3 I [r3, r3 + 3, r3 + 6]
    let c5s := collectLifts l 5 I [r5, r5 + 5, r5 + 10, r5 + 15, r5 + 20]
    let c7s := collectLifts l 7 I [r7, r7 + 7, r7 + 14, r7 + 21, r7 + 28, r7 + 35, r7 + 42]
    c2s.all (fun c2 => c3s.all (fun c3 => c5s.all (fun c5 => c7s.all (fun c7 =>
      checkK8SieveTuple r3 r5 I c2 c3 c5 c7 sieveSpecs))))

def checkK8All (l : ℕ) (nuList : List ℕ) (sieveSpecs : List (ℕ × ℕ)) : Bool :=
  sieveSpecs.all (fun (qp, g) =>
    fastLe qp 2048 && isPrimeFast2200 qp && fastLt 0 g && fastZero (l % g) && fastZero ((qp - 1) % g)) &&
  ([0, 1] : List ℕ).all (fun r2 =>
    ([0, 1, 2] : List ℕ).all (fun r3 =>
      ([0, 1, 2, 3, 4] : List ℕ).all (fun r5 =>
        ([0, 1, 2, 3, 4, 5, 6] : List ℕ).all (fun r7 =>
          checkK8Residue l nuList sieveSpecs r2 r3 r5 r7))))

private theorem verify_k8_l4 :
    checkK8All 4 [1, 2, 3, 4, 8] [(3, 2), (5, 4)] = true := by decide

private theorem verify_k8_l5 :
    checkK8All 5 [1, 2, 3, 4, 7] [(11, 5)] = true := by decide

private theorem verify_k8_l7 :
    checkK8All 7 [1, 2, 3, 4, 6] [(29, 7)] = true := by decide

private theorem verify_k8_l11 :
    checkK8All 11 [1, 2, 3, 4, 6] [(23, 11)] = true := by decide

private theorem verify_k8_l13 :
    checkK8All 13 [1, 2, 3, 4, 6] [(53, 13)] = true := by decide

private theorem checkK8All_sound {l : ℕ} (hl : 4 ≤ l) (hl2048 : l ≤ 2048) {nuList : List ℕ}
    {sieveSpecs : List (ℕ × ℕ)} (hok : checkK8All l nuList sieveSpecs = true)
    (hnu_ok : ∀ (a : primesBelowFinset 8 → ℕ) (c : ℕ → primesBelowFinset 8 → ZMod l),
      (∀ S ⊆ primesBelowFinset 8,
        ((lemmaXActiveSet 8 a).filter
          (fun i => ∀ p : primesBelowFinset 8, p.1 ∉ S → c i p = 0)).card ≤ nu l S.card) →
      (∀ h : ℕ, 1 ≤ h → h ≤ l - 1 → ∀ A B : Multiset ℕ,
        (∀ i ∈ A, i ∈ lemmaXActiveSet 8 a) → (∀ i ∈ B, i ∈ lemmaXActiveSet 8 a) →
        A.card = h → B.card = h → (A.map c).sum = (B.map c).sum → A = B) →
      ∀ S ⊆ primesBelowFinset 8,
        ((lemmaXActiveSet 8 a).filter
          (fun i => ∀ p : primesBelowFinset 8, p.1 ∉ S → c i p = 0)).card ≤ nuList.getD S.card 0) :
    ¬ LemmaXLocallyFeasible l 8 := by
  rintro ⟨a, c, ha_lt, hval, hcol, hX1, hX2, hX3⟩
  unfold checkK8All at hok
  rw [Bool.and_eq_true] at hok
  rcases hok with ⟨hsp_ok, hall_r⟩
  have h2 : 2 ∈ primesBelowFinset 8 := by decide
  have h3 : 3 ∈ primesBelowFinset 8 := by decide
  have h5 : 5 ∈ primesBelowFinset 8 := by decide
  have h7 : 7 ∈ primesBelowFinset 8 := by decide
  let r2 := a ⟨2, h2⟩ % 2
  let r3 := a ⟨3, h3⟩ % 3
  let r5 := a ⟨5, h5⟩ % 5
  let r7 := a ⟨7, h7⟩ % 7
  have hr2_mem : r2 ∈ [0, 1] := by
    have : r2 < 2 := Nat.mod_lt _ (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hr3_mem : r3 ∈ [0, 1, 2] := by
    have : r3 < 3 := Nat.mod_lt _ (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hr5_mem : r5 ∈ [0, 1, 2, 3, 4] := by
    have : r5 < 5 := Nat.mod_lt _ (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hr7_mem : r7 ∈ [0, 1, 2, 3, 4, 5, 6] := by
    have : r7 < 7 := Nat.mod_lt _ (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hres_ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hall_r r2 hr2_mem) r3 hr3_mem) r5 hr5_mem) r7 hr7_mem
  let I := (List.range 8).filter (fun i =>
    fastEq i 0 || fastEq i 7 || fastEq (i % 2) r2 || fastEq (i % 3) r3 ||
    fastEq (i % 5) r5 || fastEq (i % 7) r7)
  have hInd : I.Nodup := List.nodup_range.filter _
  have hIeq : I.toFinset = lemmaXActiveSet 8 a := by
    ext i
    simp only [I, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true,
      fastEq_iff, lemmaXActiveSet, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi8, hcond⟩
      refine ⟨hi8, ?_⟩
      rcases hcond with ((((rfl | rfl) | h) | h) | h) | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨⟨2, h2⟩, h⟩)
      · exact Or.inr (Or.inr ⟨⟨3, h3⟩, h⟩)
      · exact Or.inr (Or.inr ⟨⟨5, h5⟩, h⟩)
      · exact Or.inr (Or.inr ⟨⟨7, h7⟩, h⟩)
    · rintro ⟨hi8, hcond⟩
      refine ⟨hi8, ?_⟩
      rcases hcond with rfl | rfl | ⟨p, hp⟩
      · left; left; left; left; left; rfl
      · left; left; left; left; right; rfl
      · have hpm := mem_primesBelowFinset.mp p.2
        have hplt : p.1 < 8 := hpm.1
        interval_cases p1 : p.1
        · exact absurd hpm.2 (by decide)
        · exact absurd hpm.2 (by decide)
        · left; left; left; right; have : p = ⟨2, h2⟩ := Subtype.ext p1; rw [this] at hp; exact hp
        · left; left; right; have : p = ⟨3, h3⟩ := Subtype.ext p1; rw [this] at hp; exact hp
        · exact absurd hpm.2 (by decide)
        · left; right; have : p = ⟨5, h5⟩ := Subtype.ext p1; rw [this] at hp; exact hp
        · exact absurd hpm.2 (by decide)
        · right; have : p = ⟨7, h7⟩ := Subtype.ext p1; rw [this] at hp; exact hp
  unfold checkK8Residue at hres_ok
  change (if k8X1Fails nuList r2 r3 r5 r7 I then true else _) = true at hres_ok
  by_cases hx1 : k8X1Fails nuList r2 r3 r5 r7 I = true
  · unfold k8X1Fails at hx1
    rcases List.any_eq_true.mp hx1 with ⟨S, hS_mem, hS_gt⟩
    rw [fastLt_iff] at hS_gt
    have hS_props : S.Nodup ∧ S.toFinset ⊆ primesBelowFinset 8 := by
      have hallS : allSubsets4.all (fun L =>
          listNodupNat L && L.all (fun p => fastLt p 8 && isPrimeFast2200 p)) = true := by decide
      have hp := List.all_eq_true.mp hallS S hS_mem
      rw [Bool.and_eq_true] at hp
      refine ⟨listNodupNat_sound hp.1, fun p hpm => ?_⟩
      have hq := List.all_eq_true.mp hp.2 p (List.mem_toFinset.mp hpm)
      rw [Bool.and_eq_true, fastLt_iff] at hq
      exact mem_primesBelowFinset.mpr ⟨hq.1, (isPrimeFast2200_iff (by omega)).mp hq.2⟩
    let asgn : List (ℕ × ℕ) := [(2, r2), (3, r3), (5, r5), (7, r7)]
    have hfilt_sub : (I.filter (notKilledAssigned 8 asgn S)).toFinset ⊆
        (lemmaXActiveSet 8 a).filter
          (fun i => ∀ p : primesBelowFinset 8, p.1 ∉ S.toFinset → c i p = 0) := by
      intro i hi
      rw [List.mem_toFinset] at hi
      rcases List.mem_filter.mp hi with ⟨hiI, hiNK⟩
      have hiAct : i ∈ lemmaXActiveSet 8 a := hIeq ▸ List.mem_toFinset.mpr hiI
      rw [Finset.mem_filter]
      refine ⟨hiAct, fun p hpS => ?_⟩
      have hp_notS : listMemNat p.1 S = false := Bool.eq_false_iff.mpr
        (fun ht => hpS (List.mem_toFinset.mpr (listMemNat_iff.mp ht)))
      have hp_in_asgn : (p.1, a p % p.1) ∈ asgn := by
        have hpm := mem_primesBelowFinset.mp p.2
        have hplt : p.1 < 8 := hpm.1
        interval_cases p1 : p.1
        · exact absurd hpm.2 (by decide)
        · exact absurd hpm.2 (by decide)
        · have : p = ⟨2, h2⟩ := Subtype.ext p1; subst this; simp [asgn, r2]
        · have : p = ⟨3, h3⟩ := Subtype.ext p1; subst this; simp [asgn, r3]
        · exact absurd hpm.2 (by decide)
        · have : p = ⟨5, h5⟩ := Subtype.ext p1; subst this; simp [asgn, r5]
        · exact absurd hpm.2 (by decide)
        · have : p = ⟨7, h7⟩ := Subtype.ext p1; subst this; simp [asgn, r7]
      have hall := List.all_eq_true.mp hiNK (p.1, a p % p.1) hp_in_asgn
      simp only [Bool.or_eq_true, hp_notS, Bool.false_eq_true, false_or,
        Bool.not_eq_true', Bool.and_eq_false_iff] at hall
      by_cases hlt : a p % p.1 + p.1 < 8
      · have hne : i % p.1 ≠ a p % p.1 := by
          rcases hall with h1 | h2'
          · exact absurd (fastLt_iff.mpr hlt) (by rw [h1]; decide)
          · exact fastEq_eq_false_iff.mp h2'
        exact lemmaX_col_zero_of_not_class hval
          (Finset.mem_range.mp (Finset.mem_filter.mp hiAct).1) p hne
      · exact lemmaX_col_zero_of_card_le_one hval hcol p (by omega) i hiAct
    have hcard_le : (I.filter (notKilledAssigned 8 asgn S)).length ≤ nuList.getD S.length 0 := by
      rw [← List.toFinset_card_of_nodup (hInd.filter _)]
      have h1 := Finset.card_le_card hfilt_sub
      have h2 := hnu_ok a c hX1 hX2 S.toFinset hS_props.2
      rw [List.toFinset_card_of_nodup hS_props.1] at h2
      exact le_trans h1 h2
    dsimp only [asgn] at hcard_le
    omega
  · rw [Bool.eq_false_iff.mpr hx1] at hres_ok
    simp only [Bool.false_eq_true, ↓reduceIte] at hres_ok
    have ha2_lt : a ⟨2, h2⟩ < 8 := by
      have h := ha_lt ⟨2, h2⟩
      have hpow : 2 ^ lemmaXTpow 2 8 = 8 := by decide
      simpa [hpow] using h
    have ha3_lt : a ⟨3, h3⟩ < 9 := by
      have h := ha_lt ⟨3, h3⟩
      have hpow : 3 ^ lemmaXTpow 3 8 = 9 := by decide
      simpa [hpow] using h
    have ha5_lt : a ⟨5, h5⟩ < 25 := by
      have h := ha_lt ⟨5, h5⟩
      have hpow : 5 ^ lemmaXTpow 5 8 = 25 := by decide
      simpa [hpow] using h
    have ha7_lt : a ⟨7, h7⟩ < 49 := by
      have h := ha_lt ⟨7, h7⟩
      have hpow : 7 ^ lemmaXTpow 7 8 = 49 := by decide
      simpa [hpow] using h
    have ha2_mem : a ⟨2, h2⟩ ∈ [r2, r2 + 2, r2 + 4, r2 + 6] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp [r2]; omega
    have ha3_mem : a ⟨3, h3⟩ ∈ [r3, r3 + 3, r3 + 6] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp [r3]; omega
    have ha5_mem : a ⟨5, h5⟩ ∈ [r5, r5 + 5, r5 + 10, r5 + 15, r5 + 20] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp [r5]; omega
    have ha7_mem : a ⟨7, h7⟩ ∈ [r7, r7 + 7, r7 + 14, r7 + 21, r7 + 28, r7 + 35, r7 + 42] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp [r7]; omega
    have hp24 : (8 : ℕ) ≤ 2 ^ 4 := by decide
    have hp34 : (8 : ℕ) ≤ 3 ^ 4 := by decide
    have hp54 : (8 : ℕ) ≤ 5 ^ 4 := by decide
    have hp74 : (8 : ℕ) ≤ 7 ^ 4 := by decide
    have ha2_4 : a ⟨2, h2⟩ < 2 ^ 4 := by omega
    have ha3_4 : a ⟨3, h3⟩ < 3 ^ 4 := by omega
    have ha5_4 : a ⟨5, h5⟩ < 5 ^ 4 := by omega
    have ha7_4 : a ⟨7, h7⟩ < 7 ^ 4 := by omega
    have hc2_mem := mem_collectLifts ha2_mem
      (liftCol_eq_actual (by omega) hval hcol ⟨2, h2⟩ hp24 ha2_4 hInd hIeq)
    have hc3_mem := mem_collectLifts ha3_mem
      (liftCol_eq_actual (by omega) hval hcol ⟨3, h3⟩ hp34 ha3_4 hInd hIeq)
    have hc5_mem := mem_collectLifts ha5_mem
      (liftCol_eq_actual (by omega) hval hcol ⟨5, h5⟩ hp54 ha5_4 hInd hIeq)
    have hc7_mem := mem_collectLifts ha7_mem
      (liftCol_eq_actual (by omega) hval hcol ⟨7, h7⟩ hp74 ha7_4 hInd hIeq)
    have hsieve := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hres_ok _ hc2_mem) _ hc3_mem) _ hc5_mem) _ hc7_mem
    unfold checkK8SieveTuple at hsieve
    rcases List.any_eq_true.mp hsieve with ⟨⟨qp, g⟩, hmem_sp, hkill⟩
    dsimp only at hkill
    have hsp := List.all_eq_true.mp hsp_ok (qp, g) hmem_sp
    simp only [Bool.and_eq_true, fastLe_iff, fastLt_iff, fastZero_iff] at hsp
    have hqp_prime : Nat.Prime qp := (isPrimeFast2200_iff (by omega)).mp hsp.1.1.1.2
    have hgl : g ∣ l := Nat.dvd_of_mod_eq_zero hsp.1.2
    have hgq : g ∣ qp - 1 := Nat.dvd_of_mod_eq_zero hsp.2
    have : NeZero qp := ⟨hqp_prime.ne_zero⟩
    rcases hX3 qp hqp_prime with ⟨M, hM_pin, hM_spec⟩
    by_cases hq3 : fastEq qp 3
    · rw [hq3] at hkill; simp only [↓reduceIte] at hkill
      have hqp3 : qp = 3 := fastEq_iff.mp hq3
      subst hqp3
      have hM_eq : M = (((3 - r3) % 3 : ℕ) : ZMod 3) := by
        have hp := hM_pin h3
        have hadd : (((3 - r3) % 3 : ℕ) : ZMod 3) + (a ⟨3, h3⟩ : ZMod 3) = 0 := by
          rw [ZMod.natCast_mod, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
          have : r3 < 3 := Nat.mod_lt _ (by decide)
          have hdiv := Nat.div_add_mod (a ⟨3, h3⟩) 3
          exact ⟨1 + a ⟨3, h3⟩ / 3, by dsimp [r3] at *; omega⟩
        exact add_right_cancel (hp.trans hadd.symm)
      apply eulerKillsM_sound hqp_prime hsp.1.1.1.1 hgl hgq ((3 - r3) % 3) hkill
      refine buildIA4_spec hl2048 (by omega) h2 h3 h5 h7 (fun i hi => ?_)
      rw [← hM_eq]
      exact hM_spec i (hIeq ▸ List.mem_toFinset.mpr hi)
    · rw [Bool.eq_false_iff.mpr hq3] at hkill; simp only [Bool.false_eq_true, ↓reduceIte] at hkill
      by_cases hq5 : fastEq qp 5
      · rw [hq5] at hkill; simp only [↓reduceIte] at hkill
        have hqp5 : qp = 5 := fastEq_iff.mp hq5
        subst hqp5
        have hM_eq : M = (((5 - r5) % 5 : ℕ) : ZMod 5) := by
          have hp := hM_pin h5
          have hadd : (((5 - r5) % 5 : ℕ) : ZMod 5) + (a ⟨5, h5⟩ : ZMod 5) = 0 := by
            rw [ZMod.natCast_mod, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
            have : r5 < 5 := Nat.mod_lt _ (by decide)
            have hdiv := Nat.div_add_mod (a ⟨5, h5⟩) 5
            exact ⟨1 + a ⟨5, h5⟩ / 5, by dsimp [r5] at *; omega⟩
          exact add_right_cancel (hp.trans hadd.symm)
        apply eulerKillsM_sound hqp_prime hsp.1.1.1.1 hgl hgq ((5 - r5) % 5) hkill
        refine buildIA4_spec hl2048 (by omega) h2 h3 h5 h7 (fun i hi => ?_)
        rw [← hM_eq]
        exact hM_spec i (hIeq ▸ List.mem_toFinset.mpr hi)
      · rw [Bool.eq_false_iff.mpr hq5] at hkill; simp only [Bool.false_eq_true, ↓reduceIte] at hkill
        have hkill_val := allMKilledAux_sound qp hkill M.val (ZMod.val_lt M)
        apply eulerKillsM_sound hqp_prime hsp.1.1.1.1 hgl hgq M.val hkill_val
        refine buildIA4_spec hl2048 (by omega) h2 h3 h5 h7 (fun i hi => ?_)
        rw [ZMod.natCast_zmod_val]
        exact hM_spec i (hIeq ▸ List.mem_toFinset.mpr hi)

/-- **100% Unconditional Exclusion of `(l = 4, k = 8)`**. -/
theorem lemmaX_infeasible_four_8 : ¬ LemmaXLocallyFeasible 4 8 := by
  refine checkK8All_sound (by decide) (by decide) verify_k8_l4 (fun a c hX1 hX2 S hS => ?_)
  have hle4 : S.card ≤ 4 := le_trans (Finset.card_le_card hS) (by decide : (primesBelowFinset 8).card ≤ 4)
  have hnu44 : nu 4 4 ≤ 8 := nu_le_of_fastBeta_gt (by decide) (by decide) (by decide)
  have h1 := hX1 S hS
  interval_cases hc : S.card
  · rw [nu_zero (by decide)] at h1; simpa using h1
  · rw [nu_one (by decide)] at h1; simpa using h1
  · rw [nu_two (by decide)] at h1; simpa using h1
  · simpa using lemmaX_four_card_le_four_of_card_three hX2 hS hc
  · simpa using le_trans h1 hnu44

/-- **100% Unconditional Exclusion of `k = 8` for `q ∈ {5, 7, 11, 13}`**. -/
theorem lemmaX_infeasible_primes_5_to_13_8 {q : ℕ} (hq : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13) :
    ¬ LemmaXLocallyFeasible q 8 := by
  rcases hq with rfl | rfl | rfl | rfl
  · refine checkK8All_sound (by decide) (by decide) verify_k8_l5 (fun a c hX1 _ S hS => ?_)
    have hle4 : S.card ≤ 4 := le_trans (Finset.card_le_card hS) (by decide : (primesBelowFinset 8).card ≤ 4)
    have hnu4 : nu 5 4 ≤ 7 := nu_le_of_fastBeta_gt (by decide) (by decide) (by decide)
    have h1 := hX1 S hS
    interval_cases hc : S.card
    · rw [nu_zero (by decide)] at h1; simpa using h1
    · rw [nu_one (by decide)] at h1; simpa using h1
    · rw [nu_two (by decide)] at h1; simpa using h1
    · simpa using le_trans h1 (nu_three_le_four_of_five_le (by decide))
    · simpa using le_trans h1 hnu4
  · refine checkK8All_sound (by decide) (by decide) verify_k8_l7 (fun a c hX1 _ S hS => ?_)
    have hle4 : S.card ≤ 4 := le_trans (Finset.card_le_card hS) (by decide : (primesBelowFinset 8).card ≤ 4)
    have hnu4 : nu 7 4 ≤ 6 := nu_le_of_fastBeta_gt (by decide) (by decide) (by decide)
    have h1 := hX1 S hS
    interval_cases hc : S.card
    · rw [nu_zero (by decide)] at h1; simpa using h1
    · rw [nu_one (by decide)] at h1; simpa using h1
    · rw [nu_two (by decide)] at h1; simpa using h1
    · simpa using le_trans h1 (nu_three_le_four_of_five_le (by decide))
    · simpa using le_trans h1 hnu4
  · refine checkK8All_sound (by decide) (by decide) verify_k8_l11 (fun a c hX1 _ S hS => ?_)
    have hle4 : S.card ≤ 4 := le_trans (Finset.card_le_card hS) (by decide : (primesBelowFinset 8).card ≤ 4)
    have hnu4 : nu 11 4 ≤ 6 := nu_le_of_fastBeta_gt (by decide) (by decide) (by decide)
    have h1 := hX1 S hS
    interval_cases hc : S.card
    · rw [nu_zero (by decide)] at h1; simpa using h1
    · rw [nu_one (by decide)] at h1; simpa using h1
    · rw [nu_two (by decide)] at h1; simpa using h1
    · simpa using le_trans h1 (nu_three_le_four_of_five_le (by decide))
    · simpa using le_trans h1 hnu4
  · refine checkK8All_sound (by decide) (by decide) verify_k8_l13 (fun a c hX1 _ S hS => ?_)
    have hle4 : S.card ≤ 4 := le_trans (Finset.card_le_card hS) (by decide : (primesBelowFinset 8).card ≤ 4)
    have hnu4 : nu 13 4 ≤ 6 := nu_le_of_fastBeta_gt (by decide) (by decide) (by decide)
    have h1 := hX1 S hS
    interval_cases hc : S.card
    · rw [nu_zero (by decide)] at h1; simpa using h1
    · rw [nu_one (by decide)] at h1; simpa using h1
    · rw [nu_two (by decide)] at h1; simpa using h1
    · simpa using le_trans h1 (nu_three_le_four_of_five_le (by decide))
    · simpa using le_trans h1 hnu4

/-! ## 5. Complete Pure-Kernel Discharge of `Track6ACertHyp` → Unconditional Theorems G & 4! -/

/-- **100% Unconditional Pure-Kernel Proof of `Track6ACertHyp.lemmaX_infeasible_four_6_to_85`**. -/
theorem lemmaX_infeasible_four_6_to_85_proved (k : ℕ) (hk6 : 6 ≤ k) (hk85 : k ≤ 85) :
    ¬ LemmaXLocallyFeasible 4 k := by
  by_cases h6 : k = 6
  · subst h6; exact lemmaX_infeasible_four_6
  · by_cases h7 : k = 7
    · subst h7; exact lemmaX_infeasible_ge_four_7 (by decide)
    · by_cases h8 : k = 8
      · subst h8; exact lemmaX_infeasible_four_8
      · by_cases h25 : k ≤ 25
        · exact lemmaX_infeasible_ge_four_9_to_25 (by decide) (by omega) h25
        · exact lemmaX_infeasible_four_26_to_85 (by omega) hk85

/-- **100% Unconditional Pure-Kernel Proof of `Track6ACertHyp.lemmaX_infeasible_primes_6_to_25`**. -/
theorem lemmaX_infeasible_primes_6_to_25_proved (q : ℕ) (hq : Nat.Prime q)
    (hq5 : 5 ≤ q) (hq109 : q ≤ 109) (k : ℕ) (hk6 : 6 ≤ k) (hk25 : k ≤ 25) :
    ¬ LemmaXLocallyFeasible q k := by
  by_cases h6 : k = 6
  · subst h6; exact lemmaX_infeasible_primes_6 hq hq5 hq109
  · by_cases h7 : k = 7
    · subst h7; exact lemmaX_infeasible_ge_four_7 (by omega)
    · by_cases h8 : k = 8
      · subst h8
        by_cases h17 : 17 ≤ q
        · exact lemmaX_infeasible_primes_17_to_109_8 hq h17 hq109
        · have hsmall : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
            interval_cases q
            · exact Or.inl rfl
            · exact absurd hq (by decide)
            · exact Or.inr (Or.inl rfl)
            · exact absurd hq (by decide)
            · exact absurd hq (by decide)
            · exact absurd hq (by decide)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact absurd hq (by decide)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact absurd hq (by decide)
            · exact absurd hq (by decide)
            · exact absurd hq (by decide)
          exact lemmaX_infeasible_primes_5_to_13_8 hsmall
      · exact lemmaX_infeasible_ge_four_9_to_25 (by omega) (by omega) hk25

/-- **100% Unconditional Pure-Kernel Proof of `Track6ACertHyp` (`track6ACertHyp_proved`)**:
Eliminates EVERY external backtracking certificate of the finite box inside Lean 4's pure kernel! -/
theorem track6ACertHyp_proved : Track6ACertHyp where
  lemmaX_infeasible_four_6_to_85 := lemmaX_infeasible_four_6_to_85_proved
  lemmaX_infeasible_primes_6_to_25 := lemmaX_infeasible_primes_6_to_25_proved

/-- **100% UNCONDITIONAL Theorem G (`theoremG_unconditional`)**:
Across ALL `10,658` pairs (`q = 4, 5 ≤ k ≤ 2184` and prime `5 ≤ q ≤ 109, 5 ≤ k ≤ 318`),
every `m > k ^ q`, and every interior `< k`-rough subset `T ⊆ [m + 1, m + k - 2]`,
`∏ x ∈ [m, m + k - 1] \ T, x` is NOT a perfect `q`-th power — with **ZERO external hypotheses**! -/
theorem theoremG_unconditional {q m k : ℕ} {T : Finset ℕ}
    (hqk : (q = 4 ∧ 5 ≤ k ∧ k ≤ 2184) ∨ (Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318))
    (hm : k ^ q < m) :
    ¬ IsRoughDeletedPowerWindow q m k T :=
  theoremG_deleted_coprime_transfer track6ACertHyp_proved hqk hm

/-- **100% UNCONDITIONAL Theorem 4 (`theorem4_unconditional`)**:
Across ALL `10,658` pairs (`q = 4, 5 ≤ k ≤ 2184` and prime `5 ≤ q ≤ 109, 5 ≤ k ≤ 318`),
no composite block `[a, b]` of span `k = b - a + 1` with `k ^ q < a` has a `q`-th power
product — with **ZERO external hypotheses**! -/
theorem theorem4_unconditional {q a b k : ℕ}
    (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1)
    (hqk : (q = 4 ∧ 5 ≤ k ∧ k ≤ 2184) ∨ (Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318))
    (hm : k ^ q < a) :
    ¬ IsPerfectPower q (compositeProd a b) :=
  theorem4_no_q_power_block track6ACertHyp_proved hblk hk_eq hqk hm

/-- **Main classification reduction (companion paper, Theorem 3) depending ONLY on `Phase45BaseHyp`**
(eliminating `Track6ACertHyp` completely inside Lean 4's pure kernel). -/
theorem theorem5_unique_composite_power_from_phase45
    (h45 : Phase45BaseHyp)
    {a b l : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 :=
  theorem5_unique_composite_power_all_l_ge_3 h45 track6ACertHyp_proved hl hblk

/-- Combined biconditional form of Main classification reduction depending ONLY on `Phase45BaseHyp`. -/
theorem theorem5_biconditional_all_blocks_from_phase45
    (h45 : Phase45BaseHyp)
    {a b l : ℕ} (hblk : IsCompositeBlock a b) :
    (∃ m : ℕ, compositeProd a b = m ^ l) ∧ 3 ≤ l ↔ a = 4 ∧ b = 9 ∧ l = 3 :=
  theorem5_biconditional_all_blocks h45 track6ACertHyp_proved hblk

/-- Interval form of Main classification reduction depending ONLY on `Phase45BaseHyp`. -/
theorem theorem5_interval_form_from_phase45
    (h45 : Phase45BaseHyp)
    {u v l : ℕ} (hcard : 2 ≤ (compositesFinset u v).card) :
    IsPerfectPower l (compositeProd u v) ∧ 3 ≤ l ↔
      compositesIn u v = [4, 6, 8, 9] ∧ l = 3 :=
  theorem5_interval_form h45 track6ACertHyp_proved hcard

/-- Interval endpoint characterization (`2 ≤ u ≤ v`) depending ONLY on `Phase45BaseHyp`. -/
theorem theorem5_interval_endpoints_from_phase45
    (h45 : Phase45BaseHyp)
    {u v l : ℕ} (hu2 : 2 ≤ u) (huv : u ≤ v) (hcard : 2 ≤ (compositesFinset u v).card) :
    IsPerfectPower l (compositeProd u v) ∧ 3 ≤ l ↔
      (u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 9 ∧ l = 3 :=
  theorem5_interval_endpoints h45 track6ACertHyp_proved hu2 huv hcard

end ConsecutiveComposites
