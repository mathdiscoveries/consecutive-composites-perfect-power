module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ConsecutiveComposites.DefsAndWitnesses
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Lemmas S, D, and P (`ν_l(j)` Packing Bound in `(ℤ / l ℤ)^j`)

Formalizes **100% unconditionally** in Lean 4 + Mathlib:
1. Smooth-part / prime-exponent class map `classMod l primes n : Fin primes.length → ZMod l`
   and `< k`-smooth `l`-power-free part `smoothPartMod l k x` (`x = a_x * y_x ^ l`).
2. **Lemma S (`lemmaS_distinct_class_sums`, `lemmaS_distinct_ratios`)** and **Coprime-Support
   Obstruction (`lemmaD_coprime_support`)** (the companion paper §3.1):
   when `l ≥ 3, k ≥ 2, m > k ^ l`, distinct multisets of `1 ≤ h ≤ l - 1` members in
   `[m, m + k - 1]` (with `l ∣ v_p(x)` for primes `p ≥ k`) have distinct class sums in
   `(ZMod l)^{P_k}` and non-`l`-th-power smooth ratios, proved via pure `ℕ` arithmetic.
3. **Lemma D (`lemmaD_rough_deleted_le_dmaxMod`, `lemmaD_inner_primes_le_dmax30030`)**
   (companion paper, Section 3): periodic coprime-window bound `D ≤ Dmax(k)` for inner primes and for
   arbitrary `< k`-rough deleted subsets `T`.
4. **Lemma P (`lemmaP_signed_combinations_inj`, `lemmaP_packing_bound`)**
   (the companion paper §3.1):
   - Injectivity of `v ↦ ∑_{x ∈ F} v_x c(x)` on `V_s(F) = {v : F → ℤ | ∑ v = s, ∑ |v| ≤ l - 1}`
     into `(ZMod l)^S`;
   - Exact combinatorial closed form `(signedBallFin l N s).card = ballCount l N s` matching
     `signedCount`, `ballCount`, `beta`, `nu`, monotonicity of `beta`, exact `l = 4`
     polynomials `N^2 - N + 1` and `N(N^2 - N + 2)/2`, exact all-`l ≥ 3` values
     `nu l 0 = 1`, `nu l 1 = 2`, `nu l 2 = 3`, and full kernel verification of the `nu_l(0..10)`
     table of the companion paper.
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Primes Below `k`, `classMod`, and `< k`-Smooth `l`-Power-Free Part -/

/-- `Finset` of all primes strictly below `k` (`P_k` in the companion paper and the companion paper). -/
def primesBelowFinset (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter Nat.Prime

/-- Sorted `List` of all primes strictly below `k`. -/
def primesBelow (k : ℕ) : List ℕ :=
  (List.range k).filter (fun p => decide (Nat.Prime p))

theorem mem_primesBelowFinset {k p : ℕ} :
    p ∈ primesBelowFinset k ↔ p < k ∧ Nat.Prime p := by
  simp [primesBelowFinset]

theorem mem_primesBelow {k p : ℕ} :
    p ∈ primesBelow k ↔ p < k ∧ Nat.Prime p := by
  simp [primesBelow]

theorem primesBelow_nodup (k : ℕ) : (primesBelow k).Nodup :=
  (List.nodup_range).filter _

theorem primesBelow_toFinset (k : ℕ) :
    (primesBelow k).toFinset = primesBelowFinset k := by
  ext p
  rw [List.mem_toFinset, mem_primesBelow, mem_primesBelowFinset]

/-- Prime-exponent class map `c(n) ∈ (ZMod l)^j` on a given list `primes` of `j` primes
(companion paper, Section 2). -/
def classMod (l : ℕ) (primes : List ℕ) (n : ℕ) : Fin primes.length → ZMod l :=
  fun i => (n.factorization (primes[i]) : ZMod l)

/-- Multiplicativity of `classMod`: for nonzero `x, y : ℕ`, `c(x * y) = c(x) + c(y)`. -/
theorem classMod_mul (l : ℕ) (primes : List ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    classMod l primes (x * y) = classMod l primes x + classMod l primes y := by
  ext i
  simp [classMod, Nat.factorization_mul hx hy, Nat.cast_add]

private theorem multiset_prod_ne_zero {A : Multiset ℕ} (hA : ∀ x ∈ A, x ≠ 0) :
    A.prod ≠ 0 := by
  intro h0
  rcases Multiset.prod_eq_zero_iff.mp h0 with hm
  exact hA 0 hm rfl

private theorem multiset_prod_factorization {A : Multiset ℕ} (hA : ∀ x ∈ A, x ≠ 0) (p : ℕ) :
    A.prod.factorization p = (A.map (fun x : ℕ => x.factorization p)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx0 : x ≠ 0 := hA x (Multiset.mem_cons_self x s)
    have hs0 : ∀ y ∈ s, y ≠ 0 := fun y hy => hA y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Nat.factorization_mul hx0 (multiset_prod_ne_zero hs0), Finsupp.add_apply, ih hs0]

/-- Class of a multiset product equals the sum of classes of its members (`0 ∉ A`). -/
theorem classMod_multiset_prod (l : ℕ) (primes : List ℕ) {A : Multiset ℕ}
    (hA : ∀ x ∈ A, x ≠ 0) :
    classMod l primes A.prod = (A.map (classMod l primes)).sum := by
  induction A using Multiset.induction_on with
  | empty =>
    ext i
    simp [classMod]
  | cons x s ih =>
    have hx0 : x ≠ 0 := hA x (Multiset.mem_cons_self x s)
    have hs0 : ∀ y ∈ s, y ≠ 0 := fun y hy => hA y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      classMod_mul l primes hx0 (multiset_prod_ne_zero hs0), ih hs0]

/-- The `< k`-smooth `l`-th-power-free part `a_x = ∏_{p < k} p^{v_p(x) mod l}` (companion paper, Section 2). -/
def smoothPartMod (l k x : ℕ) : ℕ :=
  ∏ p ∈ primesBelowFinset k, p ^ (x.factorization p % l)

theorem smoothPartMod_pos (l k x : ℕ) : 0 < smoothPartMod l k x := by
  unfold smoothPartMod
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (mem_primesBelowFinset.mp hp).2.pos _

theorem smoothPartMod_ne_zero (l k x : ℕ) : smoothPartMod l k x ≠ 0 :=
  (smoothPartMod_pos l k x).ne'

private theorem prod_pow_factorization {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ s, p ^ e p).factorization q = if q ∈ s then e q else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hp : Nat.Prime p := hs p (Finset.mem_cons_self p s)
    have hs' : ∀ r ∈ s, Nat.Prime r := fun r hr => hs r (Finset.mem_cons_of_mem hr)
    have hpow0 : p ^ e p ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hprod0 : (∏ r ∈ s, r ^ e r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (hs' r hr).ne_zero)
    rw [Finset.prod_cons, Nat.factorization_mul hpow0 hprod0, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ih hs']
    simp only [Finset.mem_cons]
    by_cases hqp : q = p
    · subst hqp
      simp [hp.factorization_self, hps]
    · have h0 : p.factorization q = 0 := by
        rw [hp.factorization, Finsupp.single_eq_of_ne hqp]
      simp [hqp, h0]

theorem smoothPartMod_factorization (l k x q : ℕ) :
    (smoothPartMod l k x).factorization q =
      if q < k ∧ Nat.Prime q then x.factorization q % l else 0 := by
  unfold smoothPartMod
  rw [prod_pow_factorization (fun p hp => (mem_primesBelowFinset.mp hp).2)]
  simp only [mem_primesBelowFinset]

/-- Decomposition `x = a_x * y ^ l` (companion paper, Section 2) for any `x > 0` whose prime factors `≥ k`
all appear to exponents divisible by `l`. -/
theorem smoothPartMod_decomp {l k x : ℕ} (_hl : 0 < l) (hx : 0 < x)
    (hrough : ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) :
    ∃ y : ℕ, 0 < y ∧ x = smoothPartMod l k x * y ^ l := by
  let y := ∏ p ∈ x.primeFactors, p ^ (x.factorization p / l)
  have hy_pos : 0 < y := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨y, hy_pos, ?_⟩
  apply Nat.eq_of_factorization_eq hx.ne'
    (mul_ne_zero (smoothPartMod_ne_zero l k x) (pow_ne_zero l hy_pos.ne'))
  intro q
  rw [Nat.factorization_mul (smoothPartMod_ne_zero l k x) (pow_ne_zero l hy_pos.ne'),
    Finsupp.add_apply, smoothPartMod_factorization, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]
  have hy_fac : y.factorization q =
      if q ∈ x.primeFactors then x.factorization q / l else 0 :=
    prod_pow_factorization (fun p hp => Nat.prime_of_mem_primeFactors hp) _ q
  rw [hy_fac]
  by_cases hq : Nat.Prime q
  · by_cases hqx : q ∈ x.primeFactors
    · simp only [hqx, ↓reduceIte, hq, and_true]
      by_cases hqk : q < k
      · simp only [hqk, ↓reduceIte]
        have := Nat.mod_add_div (x.factorization q) l
        omega
      · simp only [hqk, ↓reduceIte, zero_add]
        exact (Nat.mul_div_cancel' (hrough q hq (by omega))).symm
    · have hfac0 : x.factorization q = 0 := Finsupp.notMem_support_iff.mp hqx
      simp [hqx, hfac0, Nat.zero_mod]
  · have hqx : q ∉ x.primeFactors := fun hm => hq (Nat.prime_of_mem_primeFactors hm)
    have hfac0 : x.factorization q = 0 := Nat.factorization_eq_zero_of_not_prime x hq
    simp [hq, hqx, hfac0]

/-! ## 2. Rough Primes in Short Windows `[m, m + k - 1]` -/

/-- Any integer `p ≥ k` divides at most one element of `[m, m + k - 1]`. -/
theorem rough_prime_unique_in_window {m k p x y : ℕ}
    (hp : k ≤ p) (hx : m ≤ x ∧ x ≤ m + k - 1) (hy : m ≤ y ∧ y ≤ m + k - 1)
    (hpx : p ∣ x) (hpy : p ∣ y) : x = y := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_dvd_iff] at hpx hpy
    omega
  · rcases le_total x y with hxy | hyx
    · have hdvd : p ∣ y - x := Nat.dvd_sub hpy hpx
      have hlt : y - x < p := by omega
      have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    · have hdvd : p ∣ x - y := Nat.dvd_sub hpx hpy
      have hlt : x - y < p := by omega
      have h0 : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega

/-- Whenever `M ⊆ [m, m + k - 1]` consists of positive integers whose product is a perfect `l`-th
power, every `x ∈ M` and every prime `p ≥ k` satisfies `l ∣ x.factorization p` (companion paper, Section 2). -/
theorem rough_prime_dvd_factorization_of_prod_power {l m k : ℕ} {M : Finset ℕ}
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hpos : ∀ x ∈ M, 0 < x)
    (hpow : IsPerfectPower l (∏ x ∈ M, x)) :
    ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p := by
  intro x hx p hp hkp
  by_cases hpx : p ∣ x
  · have hprod0 : (∏ y ∈ M, y) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun y hy => (hpos y hy).ne')
    have hdvd_prod : l ∣ (∏ y ∈ M, y).factorization p :=
      dvd_factorization_of_isPerfectPower p hprod0 hpow
    rw [prod_factorization_apply (fun y hy => (hpos y hy).ne') p] at hdvd_prod
    have hsum_eq : (∑ y ∈ M, y.factorization p) = x.factorization p := by
      rw [← Finset.add_sum_erase _ _ hx]
      have herase : ∑ y ∈ M.erase x, y.factorization p = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        have hy_ne : y ≠ x := (Finset.mem_erase.mp hy).1
        have hy_mem : y ∈ M := (Finset.mem_erase.mp hy).2
        have hnp : ¬ p ∣ y := fun hpy =>
          hy_ne (rough_prime_unique_in_window hkp (hM y hy_mem) (hM x hx) hpy hpx)
        exact Nat.factorization_eq_zero_of_not_dvd hnp
      rw [herase, add_zero]
    rwa [hsum_eq] at hdvd_prod
  · rw [Nat.factorization_eq_zero_of_not_dvd hpx]
    exact dvd_zero l

/-! ## 3. Pure-`ℕ` Erdős–Selfridge Proof of Lemma S & Coprime-Support Obstruction -/

/-- If `d` divides `B.prod`, then `d` divides `(B.map (Nat.gcd d)).prod`. -/
theorem dvd_multiset_prod_gcd {d : ℕ} :
    ∀ B : Multiset ℕ, d ∣ B.prod → d ∣ (B.map (Nat.gcd d)).prod := by
  intro B
  induction B using Multiset.induction_on generalizing d with
  | empty =>
    simp
  | cons y s ih =>
    intro hdvd
    rw [Multiset.prod_cons] at hdvd
    rw [Multiset.map_cons, Multiset.prod_cons]
    by_cases hd0 : d = 0
    · subst hd0
      rw [zero_dvd_iff, mul_eq_zero] at hdvd
      rcases hdvd with rfl | hs0
      · simp
      · have ih0 := ih (zero_dvd_iff.mpr hs0)
        exact dvd_mul_of_dvd_right ih0 _
    · let g := Nat.gcd d y
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero hd0)
      let d' := d / g
      let y' := y / g
      have hcop : Nat.Coprime d' y' := Nat.coprime_div_gcd_div_gcd hg0
      have hd_eq : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d y)
      have hy_eq : g * y' = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right d y)
      have hmul_dvd : g * d' ∣ g * (y' * s.prod) := by
        rw [← mul_assoc, hy_eq, hd_eq]; exact hdvd
      have hd'_ys : d' ∣ y' * s.prod := Nat.dvd_of_mul_dvd_mul_left hg0 hmul_dvd
      have hd'_s : d' ∣ s.prod := hcop.dvd_of_dvd_mul_left hd'_ys
      have ih_d' : d' ∣ (s.map (Nat.gcd d')).prod := ih hd'_s
      have hmap_dvd : (s.map (Nat.gcd d')).prod ∣ (s.map (Nat.gcd d)).prod := by
        have hd'_d : d' ∣ d := ⟨g, by rw [mul_comm, hd_eq]⟩
        clear ih hdvd hmul_dvd hd'_ys hd'_s ih_d'
        induction s using Multiset.induction_on with
        | empty => simp
        | cons z t iht =>
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
          exact mul_dvd_mul (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left d' z) hd'_d)
            (Nat.gcd_dvd_right d' z)) iht
      have hfin : g * d' ∣ g * (s.map (Nat.gcd d)).prod :=
        mul_dvd_mul_left g (dvd_trans ih_d' hmap_dvd)
      rwa [hd_eq] at hfin

private theorem multiset_prod_le_pow {s : Multiset ℕ} {C : ℕ} (h : ∀ x ∈ s, x ≤ C) :
    s.prod ≤ C ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact Nat.mul_le_mul (h x (Multiset.mem_cons_self x t))
      (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)))

private theorem pow_le_multiset_prod {s : Multiset ℕ} {C : ℕ} (h : ∀ x ∈ s, C ≤ x) :
    C ^ s.card ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact Nat.mul_le_mul (h x (Multiset.mem_cons_self x t))
      (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)))

/-- **Coprime-Support / Equal-Product Obstruction (`lemmaD_coprime_support`)**:
For `l ≥ 3, k ≥ 2, m > k ^ l`, two disjoint non-empty multisets `A, B` in `[m, m + k - 1]` of
common size `1 ≤ |A| = |B| ≤ l - 1` cannot have equal products, because any `x ∈ A` has
`gcd(x, y) ≤ k - 1` for every `y ∈ B`, forcing `x ≤ (k - 1)^{l - 1} < k ^ l < m`. -/
theorem lemmaD_coprime_support {l k m : ℕ} {A B : Multiset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hdisj : Disjoint A B)
    (hcard1 : 1 ≤ A.card) (hcard_eq : A.card = B.card) (hcard_le : A.card ≤ l - 1)
    (hA : ∀ x ∈ A, m ≤ x ∧ x ≤ m + k - 1)
    (hB : ∀ y ∈ B, m ≤ y ∧ y ≤ m + k - 1) :
    A.prod ≠ B.prod := by
  intro heq
  rcases Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < A.card) with ⟨x, hxA⟩
  have hxm : m ≤ x ∧ x ≤ m + k - 1 := hA x hxA
  have hkl_pos : 0 < k ^ l := pow_pos (by omega) l
  have hx_pos : 0 < x := by omega
  have hxdvdA : x ∣ A.prod := Multiset.dvd_prod hxA
  rw [heq] at hxdvdA
  have hxdvdG : x ∣ (B.map (Nat.gcd x)).prod := dvd_multiset_prod_gcd B hxdvdA
  have hg_pos : 0 < (B.map (Nat.gcd x)).prod := by
    apply Nat.pos_of_ne_zero
    apply multiset_prod_ne_zero
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨y, hyB, rfl⟩
    exact (Nat.gcd_pos_of_pos_left y hx_pos).ne'
  have hx_le_g : x ≤ (B.map (Nat.gcd x)).prod := Nat.le_of_dvd hg_pos hxdvdG
  have hg_le_pow : (B.map (Nat.gcd x)).prod ≤ (k - 1) ^ B.card := by
    rw [← Multiset.card_map (Nat.gcd x) B]
    apply multiset_prod_le_pow
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨y, hyB, rfl⟩
    have hym : m ≤ y ∧ y ≤ m + k - 1 := hB y hyB
    have hxy_ne : x ≠ y := by
      intro hxy
      subst hxy
      exact Multiset.disjoint_left.mp hdisj hxA hyB
    rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
    · have hdvd : Nat.gcd x y ∣ y - x := Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y)
      exact le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · have hdvd : Nat.gcd x y ∣ x - y := Nat.dvd_sub (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
      exact le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hpow_lt : (k - 1) ^ B.card < k ^ l := by
    have h1 : (k - 1) ^ B.card ≤ (k - 1) ^ (l - 1) := by
      by_cases hk2 : k = 2
      · subst hk2; simp
      · exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (k - 1) ^ (l - 1) < k ^ (l - 1) :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    have h3 : k ^ (l - 1) ≤ k ^ l := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

private theorem pow_succ_sub_pow_gt {l V : ℕ} (hl : 3 ≤ l) (hV : 1 ≤ V) :
    V ^ l + l * V ^ (l - 1) < (V + 1) ^ l := by
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 3 := ⟨l - 3, by omega⟩
  clear hl
  induction d with
  | zero =>
    change V ^ 3 + 3 * V ^ 2 < (V + 1) ^ 3
    nlinarith [sq_nonneg V]
  | succ d ih =>
    have h4 : d + 1 + 3 = d + 4 := by omega
    have h1 : d + 4 - 1 = d + 3 := by omega
    have h2 : d + 3 - 1 = d + 2 := by omega
    rw [h2] at ih
    rw [h4, h1, pow_succ (V + 1) (d + 3)]
    have hmul : (V ^ (d + 3) + (d + 3) * V ^ (d + 2)) * (V + 1) < (V + 1) ^ (d + 3) * (V + 1) :=
      Nat.mul_lt_mul_of_pos_right ih (by omega)
    have hexp : (V ^ (d + 3) + (d + 3) * V ^ (d + 2)) * (V + 1) =
        V ^ (d + 4) + (d + 4) * V ^ (d + 3) + (d + 3) * V ^ (d + 2) := by
      rw [pow_succ V (d + 3), pow_succ V (d + 2)]
      ring
    rw [hexp] at hmul
    omega

private theorem pow_sub_pow_le_mul {a b : ℕ} (hab : b ≤ a) :
    ∀ h : ℕ, a ^ h - b ^ h ≤ h * (a - b) * a ^ (h - 1)
  | 0 => by simp
  | 1 => by simp
  | h + 2 => by
    have ih := pow_sub_pow_le_mul hab (h + 1)
    simp only [Nat.add_sub_cancel] at ih
    change a ^ (h + 2) - b ^ (h + 2) ≤ (h + 2) * (a - b) * a ^ (h + 1)
    have hbh : b ^ (h + 1) ≤ a ^ (h + 1) := Nat.pow_le_pow_left hab (h + 1)
    have hident : a ^ (h + 2) - b ^ (h + 2) =
        (a - b) * a ^ (h + 1) + b * (a ^ (h + 1) - b ^ (h + 1)) := by
      have ha2 : a ^ (h + 2) = a * a ^ (h + 1) := pow_succ' a (h + 1)
      have hb2 : b ^ (h + 2) = b * b ^ (h + 1) := pow_succ' b (h + 1)
      have hdist1 : (a - b) * a ^ (h + 1) = a * a ^ (h + 1) - b * a ^ (h + 1) :=
        Nat.sub_mul a b _
      have hdist2 : b * (a ^ (h + 1) - b ^ (h + 1)) = b * a ^ (h + 1) - b * b ^ (h + 1) :=
        Nat.mul_sub b _ _
      have hle1 : b * b ^ (h + 1) ≤ b * a ^ (h + 1) := Nat.mul_le_mul_left b hbh
      have hle2 : b * a ^ (h + 1) ≤ a * a ^ (h + 1) := Nat.mul_le_mul_right _ hab
      omega
    have hble : b * (a ^ (h + 1) - b ^ (h + 1)) ≤ a * ((h + 1) * (a - b) * a ^ h) :=
      Nat.mul_le_mul hab ih
    have hrhs : (a - b) * a ^ (h + 1) + a * ((h + 1) * (a - b) * a ^ h) =
        (h + 2) * (a - b) * a ^ (h + 1) := by
      rw [pow_succ' a h]
      ring
    rw [hident, ← hrhs]
    exact Nat.add_le_add_left hble _

/-- Pure-`ℕ` telescoping reverse-Bernoulli inequality: if `(R - 1) * d ≤ M`, then
`(R - j) * (M + d) ^ j ≤ R * M ^ j` for every `j ≤ R`. -/
theorem telescoping_bernoulli_nat {M d R : ℕ} (hM : (R - 1) * d ≤ M) :
    ∀ j : ℕ, j ≤ R → (R - j) * (M + d) ^ j ≤ R * M ^ j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := telescoping_bernoulli_nat hM j (by omega)
    have hstep1 : (R - (j + 1)) * (M + d) ≤ (R - j) * M := by
      have hd_le : (R - (j + 1)) * d ≤ (R - 1) * d := Nat.mul_le_mul_right d (by omega)
      have hsub : R - j = (R - (j + 1)) + 1 := by omega
      rw [mul_add, hsub, add_mul, one_mul]
      omega
    calc
      (R - (j + 1)) * (M + d) ^ (j + 1)
          = ((R - (j + 1)) * (M + d)) * (M + d) ^ j := by rw [pow_succ', mul_assoc]
      _ ≤ ((R - j) * M) * (M + d) ^ j := Nat.mul_le_mul_right _ hstep1
      _ = M * ((R - j) * (M + d) ^ j) := by ring
      _ ≤ M * (R * M ^ j) := Nat.mul_le_mul_left M ih
      _ = R * M ^ (j + 1) := by rw [pow_succ']; ring

private theorem quad_sub_one_le_two_pow_pred {l : ℕ} (hl : 3 ≤ l) :
    l * (l - 2) - 1 ≤ 2 ^ (l - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, l = t + 3 := ⟨l - 3, by omega⟩
  clear hl
  induction t with
  | zero => decide
  | succ t ih =>
    cases t with
    | zero => decide
    | succ u =>
      have hlin : 2 * u + 7 ≤ 2 ^ (u + 3) := by
        clear ih
        induction u with
        | zero => decide
        | succ w ihw =>
          have hpow : 2 ^ (w + 1 + 3) = 2 * 2 ^ (w + 3) := by rw [pow_succ']
          omega
      have hlhs : (u + 1 + 1 + 3) * (u + 1 + 1 + 3 - 2) =
          (u + 1 + 3) * (u + 1 + 3 - 2) + (2 * u + 7) := by
        have h1 : u + 1 + 1 + 3 - 2 = u + 3 := by omega
        have h2 : u + 1 + 3 - 2 = u + 2 := by omega
        rw [h1, h2]; ring
      have hrhs : 2 ^ (u + 1 + 1 + 3 - 1) = 2 * 2 ^ (u + 3) := by
        have h1 : u + 1 + 1 + 3 - 1 = (u + 3) + 1 := by omega
        rw [h1, pow_succ']
      have hge1 : 1 ≤ (u + 1 + 3) * (u + 1 + 3 - 2) := by
        have h2 : u + 1 + 3 - 2 = u + 2 := by omega
        rw [h2]; nlinarith
      have hpow_eq : u + 1 + 3 - 1 = u + 3 := by omega
      rw [hpow_eq] at ih
      omega

private theorem exists_gcd_pow_of_factorization_mod_eq {l X X' : ℕ}
    (_hl : 0 < l) (hX : X ≠ 0) (hX' : X' ≠ 0)
    (hmod : ∀ p, X.factorization p % l = X'.factorization p % l) :
    ∃ g U V : ℕ, 0 < g ∧ 0 < U ∧ 0 < V ∧ X = g * U ^ l ∧ X' = g * V ^ l := by
  let g := Nat.gcd X X'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left X' (Nat.pos_of_ne_zero hX)
  have hq_pow : ∀ Z : ℕ, Z ≠ 0 → g ∣ Z →
      (∀ p, Z.factorization p % l = g.factorization p % l) →
      ∃ W : ℕ, 0 < W ∧ Z = g * W ^ l := by
    intro Z hZ hgdvd hZmod
    let q := Z / g
    have hmul : g * q = Z := Nat.mul_div_cancel' hgdvd
    have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hZ hmul.symm
    have hqdvd : ∀ p, l ∣ q.factorization p := by
      intro p
      have hadd : Z.factorization p = g.factorization p + q.factorization p := by
        rw [← hmul, Nat.factorization_mul hg_pos.ne' hq0, Finsupp.add_apply]
      have hm := hZmod p
      rw [hadd] at hm
      have hmod0 : q.factorization p % l = 0 := by
        have hm' : g.factorization p + q.factorization p ≡ g.factorization p + 0 [MOD l] := by
          simpa [Nat.ModEq] using hm
        have h1 := Nat.ModEq.add_left_cancel' (g.factorization p) hm'
        simpa [Nat.ModEq] using h1
      exact Nat.dvd_of_mod_eq_zero hmod0
    let W := ∏ p ∈ q.primeFactors, p ^ (q.factorization p / l)
    have hW_pos : 0 < W := Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    refine ⟨W, hW_pos, ?_⟩
    rw [← hmul]
    congr 1
    apply Nat.eq_of_factorization_eq hq0 (pow_ne_zero l hW_pos.ne')
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      prod_pow_factorization (fun r hr => Nat.prime_of_mem_primeFactors hr)]
    by_cases hpq : p ∈ q.primeFactors
    · simp only [hpq, ↓reduceIte]
      exact (Nat.mul_div_cancel' (hqdvd p)).symm
    · have hf0 : q.factorization p = 0 := Finsupp.notMem_support_iff.mp hpq
      simp [hpq, hf0]
  have hg_fac : ∀ p, g.factorization p = min (X.factorization p) (X'.factorization p) := by
    intro p
    rw [Nat.factorization_gcd hX hX', Finsupp.inf_apply]
  rcases hq_pow X hX (Nat.gcd_dvd_left X X') (fun p => by
    rw [hg_fac p]
    rcases min_cases (X.factorization p) (X'.factorization p) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]
    · rw [hmin, hmod p]) with ⟨U, hU, hXU⟩
  rcases hq_pow X' hX' (Nat.gcd_dvd_right X X') (fun p => by
    rw [hg_fac p]
    rcases min_cases (X.factorization p) (X'.factorization p) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin, ← hmod p]
    · rw [hmin]) with ⟨V, hV, hX'V⟩
  exact ⟨g, U, V, hg_pos, hU, hV, hXU, hX'V⟩

private theorem prod_diff_contradiction {l k m h' g U V : ℕ} {A' B' : Multiset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hh1 : 1 ≤ h') (hhl : h' ≤ l - 1)
    (hA'_card : A'.card = h') (hB'_card : B'.card = h')
    (hA' : ∀ x ∈ A', m ≤ x ∧ x ≤ m + k - 1)
    (hB' : ∀ y ∈ B', m ≤ y ∧ y ≤ m + k - 1)
    (hg : 0 < g) (hV : 0 < V) (hUV : V < U)
    (hX : A'.prod = g * U ^ l) (hX' : B'.prod = g * V ^ l) : False := by
  have hUV1 : V + 1 ≤ U := by omega
  have hpow_le : (V + 1) ^ l ≤ U ^ l := Nat.pow_le_pow_left hUV1 l
  have hpow_diff : V ^ l + l * V ^ (l - 1) < U ^ l :=
    lt_of_lt_of_le (pow_succ_sub_pow_gt hl hV) hpow_le
  have hX_gt : g * V ^ l + l * (g * V ^ (l - 1)) < g * U ^ l := by
    have hmul := Nat.mul_lt_mul_of_pos_left hpow_diff hg
    nlinarith
  have hm_pos : 0 < m := lt_trans (pow_pos (by omega) l) hm
  have hX'_lb : m ^ h' ≤ g * V ^ l := by
    rw [← hX', ← hB'_card]
    exact pow_le_multiset_prod (fun y hy => (hB' y hy).1)
  have hX_ub : g * U ^ l ≤ (m + k - 1) ^ h' := by
    rw [← hX, ← hA'_card]
    exact multiset_prod_le_pow (fun x hx => (hA' x hx).2)
  have hgV_pow : (k * m ^ (h' - 1)) ^ l < (g * V ^ (l - 1)) ^ l := by
    calc
      (k * m ^ (h' - 1)) ^ l
          = k ^ l * m ^ (l * (h' - 1)) := by rw [mul_pow, ← pow_mul, mul_comm (h' - 1) l]
      _ < m * m ^ (l * (h' - 1)) :=
          Nat.mul_lt_mul_of_pos_right hm (pow_pos hm_pos _)
      _ = m ^ (l * (h' - 1) + 1) := by rw [← pow_succ']
      _ ≤ m ^ (h' * (l - 1)) := by
          apply Nat.pow_le_pow_right hm_pos
          have : l * (h' - 1) + 1 + (l - 1 - h') = h' * (l - 1) := by
            zify [hh1, hhl, (by omega : 1 ≤ l)]
            ring
          omega
      _ = (m ^ h') ^ (l - 1) := by rw [← pow_mul]
      _ ≤ (g * V ^ l) ^ (l - 1) := Nat.pow_le_pow_left hX'_lb (l - 1)
      _ = g ^ (l - 1) * V ^ (l * (l - 1)) := by rw [mul_pow, ← pow_mul]
      _ ≤ g ^ l * V ^ (l * (l - 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg (by omega))
      _ = (g * V ^ (l - 1)) ^ l := by rw [mul_pow, ← pow_mul, mul_comm (l - 1) l]
  have hgV_gt : k * m ^ (h' - 1) < g * V ^ (l - 1) := by
    by_contra hle
    push Not at hle
    exact not_le_of_gt hgV_pow (Nat.pow_le_pow_left hle l)
  have hdiff_lb : l * k * m ^ (h' - 1) < g * U ^ l - g * V ^ l := by
    have hmul : l * (k * m ^ (h' - 1)) < l * (g * V ^ (l - 1)) :=
      Nat.mul_lt_mul_of_pos_left hgV_gt (by omega)
    rw [← mul_assoc] at hmul
    omega
  have hdiff_ub : g * U ^ l - g * V ^ l ≤ h' * (k - 1) * (m + k - 1) ^ (h' - 1) := by
    have h1 : g * U ^ l - g * V ^ l ≤ (m + k - 1) ^ h' - m ^ h' := by omega
    have hsub_mk : m + k - 1 - m = k - 1 := by omega
    have h2 : (m + k - 1) ^ h' - m ^ h' ≤ h' * (k - 1) * (m + k - 1) ^ (h' - 1) := by
      simpa [hsub_mk] using pow_sub_pow_le_mul (a := m + k - 1) (b := m) (by omega) h'
    exact le_trans h1 h2
  have hstrict : l * k * m ^ (h' - 1) < h' * (k - 1) * (m + k - 1) ^ (h' - 1) :=
    lt_of_lt_of_le hdiff_lb hdiff_ub
  rcases eq_or_lt_of_le hh1 with rfl | hh2
  · simp only [Nat.sub_self, pow_zero, mul_one, one_mul] at hstrict
    have : 3 * k ≤ l * k := Nat.mul_le_mul_right k hl
    omega
  · have hstep_strict : l * m ^ (h' - 1) < (l - 1) * (m + k - 1) ^ (h' - 1) := by
      have hk_mul : h' * (k - 1) < k * (l - 1) := by
        have h1 : h' * (k - 1) ≤ (l - 1) * (k - 1) := Nat.mul_le_mul_right (k - 1) hhl
        have h2 : (l - 1) * (k - 1) < (l - 1) * k :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        rw [mul_comm (l - 1) k] at h2
        exact lt_of_le_of_lt h1 h2
      have hpos_pow : 0 < (m + k - 1) ^ (h' - 1) := pow_pos (by omega) _
      have hrhs : h' * (k - 1) * (m + k - 1) ^ (h' - 1) <
          k * ((l - 1) * (m + k - 1) ^ (h' - 1)) := by
        rw [← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hk_mul hpos_pow
      have hlt_k : k * (l * m ^ (h' - 1)) < k * ((l - 1) * (m + k - 1) ^ (h' - 1)) := by
        calc
          k * (l * m ^ (h' - 1)) = l * k * m ^ (h' - 1) := by ring
          _ < h' * (k - 1) * (m + k - 1) ^ (h' - 1) := hstrict
          _ < k * ((l - 1) * (m + k - 1) ^ (h' - 1)) := hrhs
      exact lt_of_mul_lt_mul_left hlt_k (Nat.zero_le k)
    let r := h' - 1
    have hr1 : 1 ≤ r := by omega
    have hrl : r ≤ l - 2 := by omega
    have hm_bernoulli : (l * r - 1) * (k - 1) ≤ m := by
      have hlr : l * r - 1 ≤ l * (l - 2) - 1 := by
        have : l * r ≤ l * (l - 2) := Nat.mul_le_mul_left l hrl
        omega
      have h2pow : l * (l - 2) - 1 ≤ 2 ^ (l - 1) := quad_sub_one_le_two_pow_pred hl
      have hkpow : 2 ^ (l - 1) * (k - 1) ≤ k ^ l := by
        calc
          2 ^ (l - 1) * (k - 1) ≤ k ^ (l - 1) * k :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hk (l - 1)) (by omega)
          _ = k ^ l := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      calc
        (l * r - 1) * (k - 1) ≤ 2 ^ (l - 1) * (k - 1) :=
          Nat.mul_le_mul_right (k - 1) (le_trans hlr h2pow)
        _ ≤ k ^ l := hkpow
        _ ≤ m := hm.le
    have hbern := telescoping_bernoulli_nat hm_bernoulli r (by nlinarith)
    have hsub_r : l * r - r = r * (l - 1) := by
      rw [mul_comm r (l - 1), Nat.sub_one_mul]
    have heq_add : m + (k - 1) = m + k - 1 := by omega
    rw [hsub_r, heq_add, mul_assoc r (l - 1), mul_comm l r, mul_assoc r l] at hbern
    have hle_opp : (l - 1) * (m + k - 1) ^ r ≤ l * m ^ r :=
      Nat.le_of_mul_le_mul_left hbern (by omega)
    exact not_le_of_gt hstep_strict hle_opp

/-- **Lemma S (Class-Sum Form, `lemmaS_distinct_class_sums`, 100% UNCONDITIONAL)**:
Let `l ≥ 3, k ≥ 2, m > k ^ l`, and `M ⊆ [m, m + k - 1]` such that `l ∣ v_p(x)` for every `x ∈ M`
and every prime `p ≥ k`. For `1 ≤ h ≤ l - 1`, any two multisets `A, B` of `h` elements of `M`
with equal class sums in `(ZMod l)^{P_k}` are equal (`A = B`). -/
theorem lemmaS_distinct_class_sums {l k m h : ℕ} {M : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    (_hh1 : 1 ≤ h) (hhl : h ≤ l - 1)
    {A B : Multiset ℕ}
    (hAM : ∀ x ∈ A, x ∈ M) (hBM : ∀ x ∈ B, x ∈ M)
    (hAcard : A.card = h) (hBcard : B.card = h)
    (hsum : (A.map (classMod l (primesBelow k))).sum = (B.map (classMod l (primesBelow k))).sum) :
    A = B := by
  by_contra hne
  let C := A ∩ B
  let A' := A - B
  let B' := B - A
  have hA_decomp : A = C + A' := by
    ext x
    simp only [C, A', Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  have hB_decomp : B = C + B' := by
    ext x
    simp only [C, B', Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  have hdisj : Disjoint A' B' := by
    rw [Multiset.disjoint_iff_ne]
    intro x hx y hy hxy
    subst hxy
    have hcx : 0 < A'.count x := Multiset.count_pos.mpr hx
    have hcy : 0 < B'.count x := Multiset.count_pos.mpr hy
    simp only [A', B', Multiset.count_sub] at hcx hcy
    omega
  have hcard_eq : A'.card = B'.card := by
    have hcA : A.card = C.card + A'.card := by rw [hA_decomp, Multiset.card_add]
    have hcB : B.card = C.card + B'.card := by rw [hB_decomp, Multiset.card_add]
    omega
  let h' := A'.card
  have hh'1 : 1 ≤ h' := by
    by_contra h0
    have hA'0 : A' = 0 := Multiset.card_eq_zero.mp (by omega)
    have hB'0 : B' = 0 := Multiset.card_eq_zero.mp (by omega)
    apply hne
    rw [hA_decomp, hB_decomp, hA'0, hB'0]
  have hh'l : h' ≤ l - 1 := by
    have hcA : A.card = C.card + A'.card := by rw [hA_decomp, Multiset.card_add]
    omega
  have hA'M : ∀ x ∈ A', x ∈ M := fun x hx => hAM x (Multiset.mem_of_le (Multiset.sub_le_self A B) hx)
  have hB'M : ∀ x ∈ B', x ∈ M := fun x hx => hBM x (Multiset.mem_of_le (Multiset.sub_le_self B A) hx)
  have hm_pos : 0 < m := lt_trans (pow_pos (by omega) l) hm
  have hA'0 : ∀ x ∈ A', x ≠ 0 := fun x hx => by have := (hM x (hA'M x hx)).1; omega
  have hB'0 : ∀ x ∈ B', x ≠ 0 := fun x hx => by have := (hM x (hB'M x hx)).1; omega
  have hsum' : (A'.map (classMod l (primesBelow k))).sum =
      (B'.map (classMod l (primesBelow k))).sum := by
    rw [hA_decomp, hB_decomp, Multiset.map_add, Multiset.map_add,
      Multiset.sum_add, Multiset.sum_add] at hsum
    exact add_left_cancel hsum
  have hclass_prod : classMod l (primesBelow k) A'.prod = classMod l (primesBelow k) B'.prod := by
    rw [classMod_multiset_prod l _ hA'0, classMod_multiset_prod l _ hB'0, hsum']
  have hfac_mod : ∀ p, A'.prod.factorization p % l = B'.prod.factorization p % l := by
    intro p
    by_cases hp : Nat.Prime p
    · by_cases hpk : p < k
      · have hp_mem : p ∈ primesBelow k := mem_primesBelow.mpr ⟨hpk, hp⟩
        rcases List.mem_iff_getElem.mp hp_mem with ⟨idx, hidx, hp_eq⟩
        have hidx_eq := congr_fun hclass_prod ⟨idx, hidx⟩
        simp only [classMod, Fin.getElem_fin, hp_eq] at hidx_eq
        exact (ZMod.natCast_eq_natCast_iff' _ _ l).mp hidx_eq
      · have hdiv_s : ∀ {S : Multiset ℕ}, (∀ x ∈ S, x ∈ M) → (∀ x ∈ S, x ≠ 0) →
            l ∣ S.prod.factorization p := by
          intro S hSM hS0
          rw [multiset_prod_factorization hS0 p]
          induction S using Multiset.induction_on with
          | empty => simp
          | cons z t iht =>
            rw [Multiset.map_cons, Multiset.sum_cons]
            exact dvd_add (hrough z (hSM z (Multiset.mem_cons_self z t)) p hp (by omega))
              (iht (fun y hy => hSM y (Multiset.mem_cons_of_mem hy))
                   (fun y hy => hS0 y (Multiset.mem_cons_of_mem hy)))
        rw [Nat.mod_eq_zero_of_dvd (hdiv_s hA'M hA'0),
            Nat.mod_eq_zero_of_dvd (hdiv_s hB'M hB'0)]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
          Nat.factorization_eq_zero_of_not_prime _ hp]
  rcases exists_gcd_pow_of_factorization_mod_eq (by omega)
      (multiset_prod_ne_zero hA'0) (multiset_prod_ne_zero hB'0) hfac_mod with
    ⟨g, U, V, hg, hU, hV, hXU, hX'V⟩
  rcases lt_trichotomy U V with hUV_lt | rfl | hVU_lt
  · exact prod_diff_contradiction hl hk hm hh'1 hh'l hcard_eq.symm rfl
      (fun x hx => hM x (hB'M x hx)) (fun y hy => hM y (hA'M y hy))
      hg hU hUV_lt hX'V hXU
  · exact lemmaD_coprime_support hl hk hm hdisj hh'1 hcard_eq hh'l
      (fun x hx => hM x (hA'M x hx)) (fun y hy => hM y (hB'M y hy))
      (hXU.trans hX'V.symm)
  · exact prod_diff_contradiction hl hk hm hh'1 hh'l rfl hcard_eq.symm
      (fun x hx => hM x (hA'M x hx)) (fun y hy => hM y (hB'M y hy))
      hg hV hVU_lt hXU hX'V

/-- **Lemma S (Smooth-Ratio Form, `lemmaS_distinct_ratios`, 100% UNCONDITIONAL)**:
Smooth-ratio form (companion paper, Section 2): for distinct multisets `A ≠ B` of `1 ≤ h ≤ l - 1`
elements of `M`, `(∏_{x ∈ A} a_x) / (∏_{y ∈ B} a_y)` is NOT the `l`-th power of any rational
`U / V`. -/
theorem lemmaS_distinct_ratios {l k m h : ℕ} {M : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    (hh1 : 1 ≤ h) (hhl : h ≤ l - 1)
    {A B : Multiset ℕ}
    (hAM : ∀ x ∈ A, x ∈ M) (hBM : ∀ x ∈ B, x ∈ M)
    (hAcard : A.card = h) (hBcard : B.card = h)
    (hne : A ≠ B) :
    ¬ ∃ U V : ℕ, U ≠ 0 ∧ V ≠ 0 ∧
      (A.map (smoothPartMod l k)).prod * V ^ l = (B.map (smoothPartMod l k)).prod * U ^ l := by
  rintro ⟨U, V, hU0, hV0, hrat⟩
  apply hne
  apply lemmaS_distinct_class_sums hl hk hm hM hrough hh1 hhl hAM hBM hAcard hBcard
  have hm_pos : 0 < m := lt_trans (pow_pos (by omega) l) hm
  have hA0 : ∀ x ∈ A, x ≠ 0 := fun x hx => by have := (hM x (hAM x hx)).1; omega
  have hB0 : ∀ x ∈ B, x ≠ 0 := fun x hx => by have := (hM x (hBM x hx)).1; omega
  rw [← classMod_multiset_prod l _ hA0, ← classMod_multiset_prod l _ hB0]
  ext ⟨idx, hidx⟩
  simp only [classMod, Fin.getElem_fin]
  let p := (primesBelow k)[idx]
  have hp_mem : p ∈ primesBelow k := List.getElem_mem hidx
  rcases mem_primesBelow.mp hp_mem with ⟨hpk, hp⟩
  have hsmooth_fac : ∀ {S : Multiset ℕ}, (∀ x ∈ S, x ≠ 0) →
      (S.map (smoothPartMod l k)).prod.factorization p % l = S.prod.factorization p % l := by
    intro S hS0
    rw [multiset_prod_factorization (fun z hz => by
          rcases Multiset.mem_map.mp hz with ⟨x, _, rfl⟩
          exact smoothPartMod_ne_zero l k x) p,
        multiset_prod_factorization hS0 p, Multiset.map_map]
    have hfun : ((fun x : ℕ => x.factorization p) ∘ smoothPartMod l k) =
        fun x => x.factorization p % l := by
      ext x
      dsimp only [Function.comp]
      rw [smoothPartMod_factorization]
      simp [hpk, hp]
    rw [hfun]
    clear hS0
    induction S using Multiset.induction_on with
    | empty => simp
    | cons x t iht =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
      rw [Nat.add_mod (x.factorization p % l), iht, Nat.mod_mod, ← Nat.add_mod]
  have hPA0 : (A.map (smoothPartMod l k)).prod ≠ 0 := multiset_prod_ne_zero (fun z hz => by
    rcases Multiset.mem_map.mp hz with ⟨x, _, rfl⟩; exact smoothPartMod_ne_zero l k x)
  have hPB0 : (B.map (smoothPartMod l k)).prod ≠ 0 := multiset_prod_ne_zero (fun z hz => by
    rcases Multiset.mem_map.mp hz with ⟨x, _, rfl⟩; exact smoothPartMod_ne_zero l k x)
  have hfac_eq := congr_arg (fun n => n.factorization p % l) hrat
  rw [Nat.factorization_mul hPA0 (pow_ne_zero l hV0),
      Nat.factorization_mul hPB0 (pow_ne_zero l hU0),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      hsmooth_fac hA0, hsmooth_fac hB0] at hfac_eq
  exact (ZMod.natCast_eq_natCast_iff' _ _ l).mpr hfac_eq

/-! ## 4. Lemma D: Periodic Coprime-Window Bounds (`dmaxMod`, `dmax210`, `dmax30030`) -/

/-- Maximum number of integers coprime to `mod` among `k - 2` consecutive integers (companion paper, Section 3). -/
def dmaxMod (mod k : ℕ) : ℕ :=
  (Finset.range mod).sup (fun r =>
    ((Finset.range (k - 2)).filter (fun i => Nat.Coprime (r + i) mod)).card)

/-- `Dmax` modulo `210 = 2 * 3 * 5 * 7`. -/
def dmax210 (k : ℕ) : ℕ :=
  dmaxMod 210 k

/-- `Dmax` modulo `30030 = 2 * 3 * 5 * 7 * 11 * 13` (companion paper, Section 3). -/
def dmax30030 (k : ℕ) : ℕ :=
  dmaxMod 30030 k

/-- **General Lemma D / Theorem G Transfer (`lemmaD_rough_deleted_le_dmaxMod`)**:
For any modulus `mod ≥ 1`, any window `[m, m + k - 1]`, and any subset `T ⊆ [m + 1, m + k - 2]`
whose elements are coprime to `mod`, `T.card ≤ dmaxMod mod k`. -/
theorem lemmaD_rough_deleted_le_dmaxMod {mod m k : ℕ} {T : Finset ℕ}
    (hmod : 0 < mod)
    (hT_win : ∀ t ∈ T, m + 1 ≤ t ∧ t ≤ m + k - 2)
    (hT_cop : ∀ t ∈ T, Nat.Coprime t mod) :
    T.card ≤ dmaxMod mod k := by
  by_cases hk2 : k ≤ 2
  · have hemp : T = ∅ := by
      ext t
      simp only [Finset.notMem_empty, iff_false]
      intro ht
      have := hT_win t ht
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · let r := (m + 1) % mod
    have hr_mem : r ∈ Finset.range mod := Finset.mem_range.mpr (Nat.mod_lt _ hmod)
    have hcard_le : T.card ≤
        ((Finset.range (k - 2)).filter (fun i => Nat.Coprime (r + i) mod)).card := by
      have hinj : Set.InjOn (fun t => t - (m + 1)) (T : Set ℕ) := by
        intro x hx y hy hxy
        dsimp at hxy
        have hx1 := (hT_win x (Finset.mem_coe.mp hx)).1
        have hy1 := (hT_win y (Finset.mem_coe.mp hy)).1
        omega
      refine Finset.card_le_card_of_injOn (fun t => t - (m + 1)) ?_ hinj
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      dsimp only
      have htw := hT_win t ht
      refine ⟨by omega, ?_⟩
      have hsub_add : r + (t - (m + 1)) + ((m + 1) / mod) * mod =
          (((m + 1) / mod) * mod + r) + (t - (m + 1)) := by ring
      have hbase : ((m + 1) / mod) * mod + r = m + 1 := by
        dsimp [r]
        rw [mul_comm]
        exact Nat.div_add_mod (m + 1) mod
      have ht_eq : t = (r + (t - (m + 1))) + ((m + 1) / mod) * mod := by
        rw [hsub_add, hbase]
        omega
      have hcop := hT_cop t ht
      rw [ht_eq] at hcop
      exact (Nat.coprime_add_mul_right_left (r + (t - (m + 1))) mod ((m + 1) / mod)).mp hcop
    exact le_trans hcard_le (Finset.le_sup (f := fun r =>
      ((Finset.range (k - 2)).filter (fun i => Nat.Coprime (r + i) mod)).card) hr_mem)

/-- **Lemma D (`lemmaD_inner_primes_le_dmax30030`)**:
For `m > 13` (in particular whenever `l ≥ 3, k ≥ 3, m > k ^ l`), the number of primes strictly
inside `[m, m + k - 1]` is at most `dmax30030 k`. -/
theorem lemmaD_inner_primes_le_dmax30030 {m k : ℕ} (hm : 13 < m) :
    ((Finset.Icc (m + 1) (m + k - 2)).filter Nat.Prime).card ≤ dmax30030 k := by
  apply lemmaD_rough_deleted_le_dmaxMod (by decide : 0 < 30030)
  · intro p hp
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  · intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hp_gt : 13 < p := by have := (Finset.mem_Icc.mp hmem.1).1; omega
    have hprime : Nat.Prime p := hmem.2
    have hcop_p : ∀ q : ℕ, q < 14 → Nat.Prime q → Nat.Coprime p q := by
      intro q hq14 hqp
      rw [hprime.coprime_iff_not_dvd]
      intro hdvd
      have := Nat.le_of_dvd hqp.pos hdvd
      omega
    have h30030 : (30030 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 := by decide
    rw [h30030]
    exact (((((hcop_p 2 (by omega) Nat.prime_two).mul_right
      (hcop_p 3 (by omega) Nat.prime_three)).mul_right
      (hcop_p 5 (by omega) (by decide))).mul_right
      (hcop_p 7 (by omega) (by decide))).mul_right
      (hcop_p 11 (by omega) (by decide))).mul_right
      (hcop_p 13 (by omega) (by decide))

/-- Companion `mod = 210` Lemma D bound for `m > 7`. -/
theorem lemmaD_inner_primes_le_dmax210 {m k : ℕ} (hm : 7 < m) :
    ((Finset.Icc (m + 1) (m + k - 2)).filter Nat.Prime).card ≤ dmax210 k := by
  apply lemmaD_rough_deleted_le_dmaxMod (by decide : 0 < 210)
  · intro p hp
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  · intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hp_gt : 7 < p := by have := (Finset.mem_Icc.mp hmem.1).1; omega
    have hprime : Nat.Prime p := hmem.2
    have hcop_p : ∀ q : ℕ, q < 8 → Nat.Prime q → Nat.Coprime p q := by
      intro q hq8 hqp
      rw [hprime.coprime_iff_not_dvd]
      intro hdvd
      have := Nat.le_of_dvd hqp.pos hdvd
      omega
    have h210 : (210 : ℕ) = 2 * 3 * 5 * 7 := by decide
    rw [h210]
    exact (((hcop_p 2 (by omega) Nat.prime_two).mul_right
      (hcop_p 3 (by omega) Nat.prime_three)).mul_right
      (hcop_p 5 (by omega) (by decide))).mul_right
      (hcop_p 7 (by omega) (by decide))

/-! ## 5. Lemma P (`signedBall`, Injection into `(ZMod l)^S`, `ballCount`, and `nu l j`) -/

/-- Ambient integer box `[-(l - 1), l - 1]^F` containing `V_s(F)`. -/
def signedBox (l : ℕ) (F : Finset ℕ) : Finset (F → ℤ) :=
  Fintype.piFinset (fun _ : F => Finset.Icc (-((l : ℤ) - 1)) ((l : ℤ) - 1))

/-- The signed-combination set `V_s(F) = {v : F → ℤ | ∑ v = s ∧ ∑ |v| ≤ l - 1}` (companion paper, Section 2). -/
def signedBall (l : ℕ) (F : Finset ℕ) (s : ℤ) : Finset (F → ℤ) :=
  (signedBox l F).filter (fun v => (∑ x : F, v x) = s ∧ (∑ x : F, (v x).natAbs) ≤ l - 1)

/-- Canonical `Fin N`-indexed version `V_s(N)` whose size depends only on `l, N, s`. -/
def signedBoxFin (l N : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset (fun _ : Fin N => Finset.Icc (-((l : ℤ) - 1)) ((l : ℤ) - 1))

/-- Canonical `Fin N`-indexed signed-combination ball `V_s(N)` (companion paper, Section 2). -/
def signedBallFin (l N : ℕ) (s : ℤ) : Finset (Fin N → ℤ) :=
  (signedBoxFin l N).filter (fun v => (∑ i : Fin N, v i) = s ∧ (∑ i : Fin N, (v i).natAbs) ≤ l - 1)

theorem mem_signedBall {l : ℕ} (hl : 1 ≤ l) {F : Finset ℕ} {s : ℤ} {v : F → ℤ} :
    v ∈ signedBall l F s ↔ (∑ x : F, v x) = s ∧ (∑ x : F, (v x).natAbs) ≤ l - 1 := by
  simp only [signedBall, signedBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨hsum, habs⟩
    refine ⟨fun x => ?_, hsum, habs⟩
    have hx_le : (v x).natAbs ≤ ∑ y : F, (v y).natAbs :=
      Finset.single_le_sum (f := fun y : F => (v y).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    have hbound : (v x).natAbs ≤ l - 1 := le_trans hx_le habs
    have hcast : ((v x).natAbs : ℤ) ≤ (l : ℤ) - 1 := by omega
    rw [Int.natCast_natAbs] at hcast
    exact ⟨(abs_le.mp hcast).1, (abs_le.mp hcast).2⟩

theorem mem_signedBallFin {l N : ℕ} (hl : 1 ≤ l) {s : ℤ} {v : Fin N → ℤ} :
    v ∈ signedBallFin l N s ↔ (∑ i : Fin N, v i) = s ∧ (∑ i : Fin N, (v i).natAbs) ≤ l - 1 := by
  simp only [signedBallFin, signedBoxFin, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨hsum, habs⟩
    refine ⟨fun i => ?_, hsum, habs⟩
    have hi_le : (v i).natAbs ≤ ∑ j : Fin N, (v j).natAbs :=
      Finset.single_le_sum (f := fun j : Fin N => (v j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hbound : (v i).natAbs ≤ l - 1 := le_trans hi_le habs
    have hcast : ((v i).natAbs : ℤ) ≤ (l : ℤ) - 1 := by omega
    rw [Int.natCast_natAbs] at hcast
    exact ⟨(abs_le.mp hcast).1, (abs_le.mp hcast).2⟩

/-- Evaluation map `v ↦ ∑_{x ∈ F} v_x c_S(x) ∈ (ZMod l)^S` of Lemma P (companion paper, Section 2). -/
def evalSignedClass (l : ℕ) (S F : Finset ℕ) (v : F → ℤ) : S → ZMod l :=
  fun p => ∑ x : F, (v x : ZMod l) * (x.1.factorization p.1 : ZMod l)

private theorem replicate_sum_count {F : Finset ℕ} (f : F → ℕ) (y : ℕ) :
    Multiset.count y (∑ x : F, Multiset.replicate (f x) x.1) =
      if hy : y ∈ F then f ⟨y, hy⟩ else 0 := by
  rw [Multiset.count_sum']
  split_ifs with hy
  · rw [Finset.sum_eq_single ⟨y, hy⟩]
    · simp
    · intro b _ hne
      have hval_ne : y ≠ b.1 := fun heq => hne (Subtype.ext heq.symm)
      simp only [Multiset.count_replicate, ite_eq_right_iff]
      intro hby
      exact absurd hby.symm hval_ne
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · apply Finset.sum_eq_zero
    intro b _
    have hval_ne : y ≠ b.1 := fun heq => hy (heq ▸ b.2)
    simp only [Multiset.count_replicate, ite_eq_right_iff]
    intro hby
    exact absurd hby.symm hval_ne

private theorem multiset_map_finset_sum {α β γ : Type*} [DecidableEq α]
    (s : Finset α) (g : α → Multiset β) (h : β → γ) :
    (∑ a ∈ s, g a).map h = ∑ a ∈ s, (g a).map h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Multiset.map_add, ih]

/-- **Lemma P (Injectivity, `lemmaP_signed_combinations_inj`, 100% UNCONDITIONAL)**:
Let `l ≥ 3, k ≥ 2, m > k ^ l`, `M ⊆ [m, m + k - 1]` as in Lemma S, `S` a set of primes `< k`,
and `F ⊆ M` whose classes vanish at every prime `p < k` outside `S`. Then `evalSignedClass l S F`
is injective on `signedBall l F s` for every `s : ℤ`. -/
theorem lemmaP_signed_combinations_inj {l k m : ℕ} {M S F : Finset ℕ} (s : ℤ)
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    (hFM : F ⊆ M)
    (hvanish : ∀ x ∈ F, ∀ p, Nat.Prime p → p < k → p ∉ S → l ∣ x.factorization p) :
    Set.InjOn (evalSignedClass l S F) (signedBall l F s : Set (F → ℤ)) := by
  intro v hv v' hv' heval
  rw [Finset.mem_coe, mem_signedBall (by omega)] at hv hv'
  by_contra hne
  have hex : ∃ x₀ : F, v x₀ ≠ v' x₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨x₀, hx₀_ne⟩
  let d : F → ℤ := fun x => v x - v' x
  let A : Multiset ℕ := ∑ x : F, Multiset.replicate (Int.toNat (d x)) x.1
  let B : Multiset ℕ := ∑ x : F, Multiset.replicate (Int.toNat (-d x)) x.1
  have hd_sum : ∑ x : F, d x = 0 := by
    dsimp only [d]
    rw [Finset.sum_sub_distrib, hv.1, hv'.1, sub_self]
  have hd_abs : ∑ x : F, (d x).natAbs ≤ 2 * (l - 1) := by
    have htri : ∑ x : F, (d x).natAbs ≤ ∑ x : F, ((v x).natAbs + (v' x).natAbs) := by
      apply Finset.sum_le_sum
      intro x _
      have := Int.natAbs_add_le (v x) (-v' x)
      simpa [d, sub_eq_add_neg] using this
    rw [Finset.sum_add_distrib] at htri
    omega
  have hA_card : A.card = ∑ x : F, Int.toNat (d x) := by
    simp [A, Multiset.card_sum]
  have hB_card : B.card = ∑ x : F, Int.toNat (-d x) := by
    simp [B, Multiset.card_sum]
  have htonat_diff : ∀ z : ℤ, (Int.toNat z : ℤ) - (Int.toNat (-z) : ℤ) = z := by
    intro z; omega
  have htonat_sum : ∀ z : ℤ, Int.toNat z + Int.toNat (-z) = z.natAbs := by
    intro z; omega
  have hcard_eq_int : (A.card : ℤ) - (B.card : ℤ) = 0 := by
    rw [hA_card, hB_card, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simpa [htonat_diff] using hd_sum
  have hAB_card : A.card = B.card := by omega
  have h2card : A.card + B.card = ∑ x : F, (d x).natAbs := by
    rw [hA_card, hB_card, ← Finset.sum_add_distrib]
    simp [htonat_sum]
  let h := A.card
  have hhl : h ≤ l - 1 := by omega
  have hh1 : 1 ≤ h := by
    have hx₀_pos : 1 ≤ (d x₀).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hx₀_ne)
    have hsum_pos : 1 ≤ ∑ x : F, (d x).natAbs :=
      le_trans hx₀_pos (Finset.single_le_sum (f := fun x : F => (d x).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x₀))
    omega
  have hAM : ∀ y ∈ A, y ∈ M := by
    intro y hy
    rcases Multiset.mem_sum.mp hy with ⟨x, _, hyx⟩
    rw [Multiset.mem_replicate] at hyx
    rw [hyx.2]
    exact hFM x.2
  have hBM : ∀ y ∈ B, y ∈ M := by
    intro y hy
    rcases Multiset.mem_sum.mp hy with ⟨x, _, hyx⟩
    rw [Multiset.mem_replicate] at hyx
    rw [hyx.2]
    exact hFM x.2
  have hAB_ne : A ≠ B := by
    intro hAB_eq
    have hc := congr_arg (Multiset.count x₀.1) hAB_eq
    simp only [A, B, replicate_sum_count, x₀.2, ↓reduceDIte] at hc
    have hdx0 := htonat_diff (d x₀)
    rw [hc, sub_self] at hdx0
    exact hx₀_ne (sub_eq_zero.mp hdx0.symm)
  have hclass_sum : (A.map (classMod l (primesBelow k))).sum =
      (B.map (classMod l (primesBelow k))).sum := by
    ext ⟨idx, hidx⟩
    have hmap_sum : ∀ f : F → ℕ,
        (((∑ x : F, Multiset.replicate (f x) x.1).map (classMod l (primesBelow k))).sum) ⟨idx, hidx⟩ =
          ∑ x : F, (f x : ZMod l) * (x.1.factorization ((primesBelow k)[idx]) : ZMod l) := by
      intro f
      rw [multiset_map_finset_sum, Multiset.sum_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [classMod]
    rw [hmap_sum (fun x => Int.toNat (d x)), hmap_sum (fun x => Int.toNat (-d x))]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hrew : ∀ x : F,
        ((Int.toNat (d x) : ZMod l) * (x.1.factorization ((primesBelow k)[idx]) : ZMod l) -
         (Int.toNat (-d x) : ZMod l) * (x.1.factorization ((primesBelow k)[idx]) : ZMod l)) =
        (d x : ZMod l) * (x.1.factorization ((primesBelow k)[idx]) : ZMod l) := by
      intro x
      rw [← sub_mul]
      congr 1
      have hdiff := congr_arg (Int.cast (R := ZMod l)) (htonat_diff (d x))
      push_cast at hdiff
      exact hdiff
    simp only [hrew]
    let p := (primesBelow k)[idx]
    have hp_mem : p ∈ primesBelow k := List.getElem_mem hidx
    rcases mem_primesBelow.mp hp_mem with ⟨hpk, hp⟩
    by_cases hpS : p ∈ S
    · have hev := congr_fun heval ⟨p, hpS⟩
      simp only [evalSignedClass] at hev
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hev
      rw [← hev]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [d, p, sub_mul]
    · apply Finset.sum_eq_zero
      intro x _
      have hdvd : l ∣ x.1.factorization p := hvanish x.1 x.2 p hp hpk hpS
      have hcast0 : ((x.1.factorization p : ℕ) : ZMod l) = 0 :=
        (ZMod.natCast_eq_zero_iff _ l).mpr hdvd
      change (d x : ZMod l) * ((x.1.factorization p : ℕ) : ZMod l) = 0
      rw [hcast0, mul_zero]
  exact hAB_ne (lemmaS_distinct_class_sums hl hk hm hM hrough hh1 hhl
    hAM hBM rfl hAB_card.symm hclass_sum)

/-- Cardinality bound `|V_s(F)| ≤ l ^ |S|` from Lemma P (companion paper, Section 2). -/
theorem lemmaP_signedBall_card_le {l k m : ℕ} {M S F : Finset ℕ} (s : ℤ)
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    (hFM : F ⊆ M)
    (hvanish : ∀ x ∈ F, ∀ p, Nat.Prime p → p < k → p ∉ S → l ∣ x.factorization p) :
    (signedBall l F s).card ≤ l ^ S.card := by
  have : NeZero l := ⟨by omega⟩
  have hinj := lemmaP_signed_combinations_inj s hl hk hm hM hrough hFM hvanish
  have hle : (signedBall l F s).card ≤ (Finset.univ : Finset (S → ZMod l)).card :=
    Finset.card_le_card_of_injOn (evalSignedClass l S F) (fun _ _ => Finset.mem_univ _) hinj
  simpa [Finset.card_univ, Fintype.card_pi, ZMod.card] using hle

/-- Canonical bijection `signedBall l F s ≃ signedBallFin l F.card s`. -/
theorem signedBall_card_eq_signedBallFin (l : ℕ) (F : Finset ℕ) (s : ℤ) :
    (signedBall l F s).card = (signedBallFin l F.card s).card := by
  let e : F ≃ Fin F.card := F.equivFin
  refine Finset.card_bij (fun v _ i => v (e.symm i)) ?_ ?_ ?_
  · intro v hv
    simp only [signedBall, signedBox, signedBallFin, signedBoxFin, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Icc] at hv ⊢
    refine ⟨fun i => hv.1 (e.symm i), ?_, ?_⟩
    · rw [Equiv.sum_comp e.symm v]
      exact hv.2.1
    · rw [Equiv.sum_comp e.symm (fun x => (v x).natAbs)]
      exact hv.2.2
  · intro v₁ _ v₂ _ heq
    ext x
    have h := congr_fun heq (e x)
    simpa using h
  · intro w hw
    refine ⟨fun x => w (e x), ?_, ?_⟩
    · simp only [signedBall, signedBox, signedBallFin, signedBoxFin, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_Icc] at hw ⊢
      refine ⟨fun x => hw.1 (e x), ?_, ?_⟩
      · rw [Equiv.sum_comp e w]
        exact hw.2.1
      · rw [Equiv.sum_comp e (fun i => (w i).natAbs)]
        exact hw.2.2
    · ext i
      simp

/-! ## 6. Combinatorial Closed Form `ballCount l N s`, `beta l N`, and `nu l j` (companion paper, Section 2) -/

/-- Number of compositions of `a` into `i` positive integer parts (companion paper, Section 2). -/
def posCompWays (a i : ℕ) : ℕ :=
  if a = 0 then (if i = 0 then 1 else 0)
  else if i = 0 then 0
  else Nat.choose (a - 1) (i - 1)

/-- Number of weak compositions of `b` into `m` non-negative integer parts (companion paper, Section 2). -/
def weakCompWays (m b : ℕ) : ℕ :=
  if b = 0 then 1
  else if m = 0 then 0
  else Nat.choose (m + b - 1) b

/-- `w(N; a, b)` (companion paper, Section 2): number of length-`N`
integer vectors whose positive entries sum to `a` and whose negative entries sum to `-b`. -/
def signedCount (N a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (N + 1),
    Nat.choose N i * posCompWays a i * weakCompWays (N - i) b

/-- Closed-form ball size `|V_s(N)|` (companion paper, Section 2). -/
def ballCount (l N : ℕ) (s : ℤ) : ℕ :=
  ∑ ab ∈ (Finset.range l ×ˢ Finset.range l).filter
      (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = s ∧ ab.1 + ab.2 ≤ l - 1),
    signedCount N ab.1 ab.2

/-- `β_l(N) = max(|V_0(N)|, |V_1(N)|)` (companion paper, Section 2). -/
def beta (l N : ℕ) : ℕ :=
  max (ballCount l N 0) (ballCount l N 1)

private theorem posCompWays_succ (i : ℕ) :
    ∀ a : ℕ, posCompWays a (i + 1) = ∑ c ∈ Finset.Icc 1 a, posCompWays (a - c) i
  | 0 => by simp [posCompWays]
  | a + 1 => by
    cases i with
    | zero =>
      simp only [posCompWays, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.choose_zero_right]
      rw [Finset.sum_eq_single (a + 1)]
      · simp
      · intro c hc hne
        rw [Finset.mem_Icc] at hc
        have : a + 1 - c ≠ 0 := by omega
        simp [this]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    | succ j =>
      cases a with
      | zero =>
        simp [posCompWays]
      | succ a' =>
        have ih := posCompWays_succ (j + 1) (a' + 1)
        have hlhs : posCompWays (a' + 1 + 1) (j + 1 + 1) =
            Nat.choose a' j + Nat.choose a' (j + 1) := by
          simp only [posCompWays, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          exact Nat.choose_succ_succ a' j
        have hih_lhs : posCompWays (a' + 1) (j + 1 + 1) = Nat.choose a' (j + 1) := by
          simp [posCompWays]
        rw [hih_lhs] at ih
        rw [hlhs, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ a' + 1 + 1),
          Finset.sum_insert (by simp)]
        have hc1 : posCompWays (a' + 1 + 1 - 1) (j + 1) = Nat.choose a' j := by
          simp [posCompWays]
        rw [hc1, ih]
        congr 1
        refine Finset.sum_bij (fun c _ => c + 1) ?_ ?_ ?_ ?_
        · intro c hc; rw [Finset.mem_Icc] at hc ⊢; omega
        · intro c₁ hc₁ c₂ hc₂ heq; omega
        · intro d hd; rw [Finset.mem_Icc] at hd
          exact ⟨d - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro c hc; rw [Finset.mem_Icc] at hc
          have hsub : a' + 1 + 1 - (c + 1) = a' + 1 - c := by omega
          rw [hsub]

private theorem weakCompWays_succ (m : ℕ) :
    ∀ b : ℕ, weakCompWays (m + 1) b = ∑ c ∈ Finset.range (b + 1), weakCompWays m (b - c)
  | 0 => by simp [weakCompWays]
  | b + 1 => by
    cases m with
    | zero =>
      simp only [weakCompWays, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single (b + 1)]
      · simp
      · intro c hc hne
        rw [Finset.mem_range] at hc
        have : b + 1 - c ≠ 0 := by omega
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    | succ m' =>
      have ih := weakCompWays_succ (m' + 1) b
      have hlhs : weakCompWays (m' + 1 + 1) (b + 1) =
          Nat.choose (m' + 1 + b) (b + 1) + Nat.choose (m' + 1 + b) b := by
        simp only [weakCompWays, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have h1 : m' + 1 + 1 + (b + 1) - 1 = (m' + 1 + b) + 1 := by omega
        rw [h1, Nat.choose_succ_succ (m' + 1 + b) b, add_comm]
      have hih_lhs : weakCompWays (m' + 1 + 1) b = Nat.choose (m' + 1 + b) b := by
        by_cases hb0 : b = 0
        · subst hb0; simp [weakCompWays]
        · simp only [weakCompWays, hb0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have h2 : m' + 1 + 1 + b - 1 = m' + 1 + b := by omega
          rw [h2]
      rw [hih_lhs] at ih
      rw [hlhs, Finset.sum_range_succ']
      have hc0 : weakCompWays (m' + 1) (b + 1 - 0) = Nat.choose (m' + 1 + b) (b + 1) := by
        simp only [weakCompWays, Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have h3 : m' + 1 + (b + 1) - 1 = m' + 1 + b := by omega
        rw [h3]
      rw [hc0, add_comm _ (Nat.choose (m' + 1 + b) (b + 1)), ih]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have : b + 1 - (k + 1) = b - k := by omega
      rw [this]

private theorem signedCount_zero (a b : ℕ) :
    signedCount 0 a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  simp only [signedCount, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.choose_self, Nat.sub_self, one_mul]
  unfold posCompWays weakCompWays
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

private theorem signedCount_succ (N a b : ℕ) :
    signedCount (N + 1) a b =
      signedCount N a b +
      (∑ c ∈ Finset.Icc 1 a, signedCount N (a - c) b) +
      (∑ c ∈ Finset.Icc 1 b, signedCount N a (b - c)) := by
  unfold signedCount
  -- Split Nat.choose (N + 1) i across i = 0 .. N + 1 into two sums over i = 0 .. N
  have hsplit_choose :
      ∑ i ∈ Finset.range (N + 2),
        Nat.choose (N + 1) i * posCompWays a i * weakCompWays (N + 1 - i) b =
      (∑ i ∈ Finset.range (N + 1),
        Nat.choose N i * posCompWays a i * weakCompWays (N - i + 1) b) +
      (∑ i ∈ Finset.range (N + 1),
        Nat.choose N i * posCompWays a (i + 1) * weakCompWays (N - i) b) := by
    rw [Finset.sum_range_succ']
    have hlast : Finset.sum (Finset.range (N + 1))
        (fun k => (N + 1).choose (k + 1) * posCompWays a (k + 1) * weakCompWays (N + 1 - (k + 1)) b) =
      (∑ k ∈ Finset.range (N + 1),
        N.choose k * posCompWays a (k + 1) * weakCompWays (N - k) b) +
      (∑ k ∈ Finset.range (N + 1),
        N.choose (k + 1) * posCompWays a (k + 1) * weakCompWays (N - k) b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hsub : N + 1 - (k + 1) = N - k := by omega
      rw [hsub, Nat.choose_succ_succ N k, add_mul, add_mul]
    rw [hlast]
    have hshift :
        (∑ k ∈ Finset.range (N + 1),
          N.choose (k + 1) * posCompWays a (k + 1) * weakCompWays (N - k) b) +
        (N + 1).choose 0 * posCompWays a 0 * weakCompWays (N + 1 - 0) b =
        ∑ i ∈ Finset.range (N + 1),
          N.choose i * posCompWays a i * weakCompWays (N - i + 1) b := by
      rw [Finset.sum_range_succ _ N]
      have htop : N.choose (N + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [htop, zero_mul, zero_mul, add_zero, add_comm]
      symm
      rw [Finset.sum_range_succ' _ N]
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      have hsub : N - (k + 1) + 1 = N - k := by omega
      rw [hsub]
    linarith
  rw [hsplit_choose]
  -- Expand first sum using weakCompWays_succ
  have hpart1 :
      ∑ i ∈ Finset.range (N + 1),
        N.choose i * posCompWays a i * weakCompWays (N - i + 1) b =
      (∑ i ∈ Finset.range (N + 1),
        N.choose i * posCompWays a i * weakCompWays (N - i) b) +
      ∑ c ∈ Finset.Icc 1 b,
        ∑ i ∈ Finset.range (N + 1),
          N.choose i * posCompWays a i * weakCompWays (N - i) (b - c) := by
    have hexp :
        ∑ i ∈ Finset.range (N + 1),
          N.choose i * posCompWays a i * weakCompWays (N - i + 1) b =
        ∑ i ∈ Finset.range (N + 1),
          ∑ c ∈ Finset.range (b + 1),
            N.choose i * posCompWays a i * weakCompWays (N - i) (b - c) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [weakCompWays_succ (N - i) b, Finset.mul_sum]
    rw [hexp, Finset.sum_comm, Finset.sum_range_succ' _ b]
    simp only [Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro c hc; rw [Finset.mem_Icc] at hc; exact ⟨c - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  -- Expand second sum using posCompWays_succ
  have hpart2 :
      ∑ i ∈ Finset.range (N + 1),
        N.choose i * posCompWays a (i + 1) * weakCompWays (N - i) b =
      ∑ c ∈ Finset.Icc 1 a,
        ∑ i ∈ Finset.range (N + 1),
          N.choose i * posCompWays (a - c) i * weakCompWays (N - i) b := by
    have hexp :
        ∑ i ∈ Finset.range (N + 1),
          N.choose i * posCompWays a (i + 1) * weakCompWays (N - i) b =
        ∑ i ∈ Finset.range (N + 1),
          ∑ c ∈ Finset.Icc 1 a,
            N.choose i * posCompWays (a - c) i * weakCompWays (N - i) b := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [posCompWays_succ i a, Finset.mul_sum, Finset.sum_mul]
    rw [hexp, Finset.sum_comm]
  rw [hpart1, hpart2]
  ring

/-- Positive-coordinate sum `∑_{i} max(v_i, 0)` of `v : Fin N → ℤ`. -/
def posSum {N : ℕ} (v : Fin N → ℤ) : ℕ :=
  ∑ i : Fin N, Int.toNat (v i)

/-- Negative-coordinate sum `∑_{i} max(-v_i, 0)` of `v : Fin N → ℤ`. -/
def negSum {N : ℕ} (v : Fin N → ℤ) : ℕ :=
  ∑ i : Fin N, Int.toNat (-v i)

private def posNegSet (l N a b : ℕ) : Finset (Fin N → ℤ) :=
  (signedBoxFin l N).filter (fun v => posSum v = a ∧ negSum v = b)

private theorem mem_posNegSet {l N a b : ℕ} (ha : a ≤ l - 1) (hb : b ≤ l - 1) (hl : 1 ≤ l)
    {v : Fin N → ℤ} :
    v ∈ posNegSet l N a b ↔ posSum v = a ∧ negSum v = b := by
  simp only [posNegSet, signedBoxFin, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨hpa, hnb⟩
    refine ⟨fun i => ?_, hpa, hnb⟩
    have hi_pos : Int.toNat (v i) ≤ a := by
      rw [← hpa]
      exact Finset.single_le_sum (f := fun j : Fin N => Int.toNat (v j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hi_neg : Int.toNat (-v i) ≤ b := by
      rw [← hnb]
      exact Finset.single_le_sum (f := fun j : Fin N => Int.toNat (-v j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

private theorem posNegSet_card_eq_signedCount {l : ℕ} (hl : 1 ≤ l) :
    ∀ N a b : ℕ, a ≤ l - 1 → b ≤ l - 1 → (posNegSet l N a b).card = signedCount N a b
  | 0, a, b, ha, hb => by
    rw [signedCount_zero]
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have huniq : posNegSet l 0 0 0 = {fun i => Fin.elim0 i} := by
        ext v
        rw [mem_posNegSet (Nat.zero_le _) (Nat.zero_le _) hl, Finset.mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · rintro rfl; simp [posSum, negSum]
      rw [huniq, Finset.card_singleton]
    · simp only [hab, ↓reduceIte]
      rw [Finset.card_eq_zero]
      ext v
      simp only [mem_posNegSet ha hb hl, Finset.notMem_empty, iff_false]
      intro hv
      have ha0 : 0 = a := by simpa [posSum] using hv.1
      have hb0 : 0 = b := by simpa [negSum] using hv.2
      exact hab ⟨ha0.symm, hb0.symm⟩
  | N + 1, a, b, ha, hb => by
    rw [signedCount_succ]
    -- Fiberwise decomposition by last coordinate z = v (Fin.last N) ∈ [-(b : ℤ), (a : ℤ)]
    have hmaps : ∀ v ∈ posNegSet l (N + 1) a b,
        v (Fin.last N) ∈ Finset.Icc (-(b : ℤ)) (a : ℤ) := by
      intro v hv
      rw [mem_posNegSet ha hb hl] at hv
      rw [Finset.mem_Icc]
      have hp : Int.toNat (v (Fin.last N)) ≤ a := by
        rw [← hv.1]
        exact Finset.single_le_sum (f := fun j : Fin (N + 1) => Int.toNat (v j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last N))
      have hn : Int.toNat (-v (Fin.last N)) ≤ b := by
        rw [← hv.2]
        exact Finset.single_le_sum (f := fun j : Fin (N + 1) => Int.toNat (-v j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last N))
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    -- Helper: fiber at z has size (posNegSet l N (a - z.toNat) (b - (-z).toNat)).card when valid
    have hfiber : ∀ z : ℤ, Int.toNat z ≤ a → Int.toNat (-z) ≤ b →
        ((posNegSet l (N + 1) a b).filter (fun v => v (Fin.last N) = z)).card =
          (posNegSet l N (a - Int.toNat z) (b - Int.toNat (-z))).card := by
      intro z hza hzb
      refine Finset.card_bij (fun v _ => Fin.init v) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter, mem_posNegSet ha hb hl] at hv
        rw [mem_posNegSet (by omega) (by omega) hl]
        have hp_split : posSum v = posSum (Fin.init v) + Int.toNat (v (Fin.last N)) :=
          Fin.sum_univ_castSucc (fun i => Int.toNat (v i))
        have hn_split : negSum v = negSum (Fin.init v) + Int.toNat (-v (Fin.last N)) :=
          Fin.sum_univ_castSucc (fun i => Int.toNat (-v i))
        rw [hv.2] at hp_split hn_split
        omega
      · intro v₁ hv₁ v₂ hv₂ hinit
        rw [Finset.mem_filter] at hv₁ hv₂
        rw [← Fin.snoc_init_self v₁, ← Fin.snoc_init_self v₂, hinit, hv₁.2, hv₂.2]
      · intro u hu
        rw [mem_posNegSet (by omega) (by omega) hl] at hu
        refine ⟨Fin.snoc u z, ?_, by ext i; simp [Fin.init]⟩
        rw [Finset.mem_filter, mem_posNegSet ha hb hl]
        have hp_snoc : posSum (Fin.snoc u z) = posSum u + Int.toNat z := by
          unfold posSum
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        have hn_snoc : negSum (Fin.snoc u z) = negSum u + Int.toNat (-z) := by
          unfold negSum
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        exact ⟨⟨by omega, by omega⟩, by simp [Fin.snoc_last]⟩
    -- Split Icc (-(b : ℤ)) (a : ℤ) into {0}, Icc 1 a, and image neg (Icc 1 b)
    have hpart_int :
        ∑ z ∈ Finset.Icc (-(b : ℤ)) (a : ℤ),
          ((posNegSet l (N + 1) a b).filter (fun v => v (Fin.last N) = z)).card =
        ((posNegSet l (N + 1) a b).filter (fun v => v (Fin.last N) = 0)).card +
        (∑ c ∈ Finset.Icc 1 a,
          ((posNegSet l (N + 1) a b).filter (fun v => v (Fin.last N) = (c : ℤ))).card) +
        (∑ c ∈ Finset.Icc 1 b,
          ((posNegSet l (N + 1) a b).filter (fun v => v (Fin.last N) = -(c : ℤ))).card) := by
      let f0 : Finset ℤ := {0}
      let fpos : Finset ℤ := (Finset.Icc 1 a).map ⟨Nat.cast, Nat.cast_injective⟩
      let fneg : Finset ℤ := (Finset.Icc 1 b).map
        ⟨fun c : ℕ => -(c : ℤ), fun x y (h : -(x : ℤ) = -(y : ℤ)) => by omega⟩
      have hdisj0p : Disjoint f0 fpos := by
        rw [Finset.disjoint_left]
        intro z hz0 hzp
        rw [Finset.mem_singleton] at hz0
        subst hz0
        rcases Finset.mem_map.mp hzp with ⟨c, hc, hcz⟩
        rw [Finset.mem_Icc] at hc
        change (c : ℤ) = 0 at hcz
        omega
      have hdisj0p_n : Disjoint (f0 ∪ fpos) fneg := by
        rw [Finset.disjoint_left]
        intro z hzu hzn
        rcases Finset.mem_map.mp hzn with ⟨c, hc, hcz⟩
        rw [Finset.mem_Icc] at hc
        change -(c : ℤ) = z at hcz
        rcases Finset.mem_union.mp hzu with hz0 | hzp
        · rw [Finset.mem_singleton] at hz0; omega
        · rcases Finset.mem_map.mp hzp with ⟨d, hd, hdz⟩
          rw [Finset.mem_Icc] at hd
          change (d : ℤ) = z at hdz
          omega
      have hunion : Finset.Icc (-(b : ℤ)) (a : ℤ) = (f0 ∪ fpos) ∪ fneg := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_map,
          Function.Embedding.coeFn_mk, f0, fpos, fneg]
        constructor
        · rintro ⟨hz1, hz2⟩
          rcases lt_trichotomy z 0 with hlt | rfl | hgt
          · right
            refine ⟨(-z).toNat, ⟨by omega, by omega⟩, ?_⟩
            change -(((-z).toNat : ℕ) : ℤ) = z
            omega
          · left; left; rfl
          · left; right
            refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro ((rfl | ⟨c, ⟨hc1, hc2⟩, hcz⟩) | ⟨c, ⟨hc1, hc2⟩, hcz⟩)
          · omega
          · change (c : ℤ) = z at hcz; omega
          · change -(c : ℤ) = z at hcz; omega
      rw [hunion, Finset.sum_union hdisj0p_n, Finset.sum_union hdisj0p,
        Finset.sum_singleton, Finset.sum_map, Finset.sum_map]
      rfl
    rw [hpart_int]
    have hz0 : ((posNegSet l (N + 1) a b).filter (fun v => v (Fin.last N) = 0)).card =
        signedCount N a b := by
      rw [hfiber 0 (by simp) (by simp)]
      simpa using posNegSet_card_eq_signedCount hl N a b ha hb
    have hzpos :
        (∑ c ∈ Finset.Icc 1 a,
          ((posNegSet l (N + 1) a b).filter (fun v => v (Fin.last N) = (c : ℤ))).card) =
        ∑ c ∈ Finset.Icc 1 a, signedCount N (a - c) b := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [Finset.mem_Icc] at hc
      rw [hfiber (c : ℤ) (by simp [hc.2]) (by omega)]
      have h1 : Int.toNat (c : ℤ) = c := Int.toNat_natCast c
      have h2 : Int.toNat (-(c : ℤ)) = 0 := by omega
      rw [h1, h2, Nat.sub_zero]
      exact posNegSet_card_eq_signedCount hl N (a - c) b (by omega) hb
    have hzneg :
        (∑ c ∈ Finset.Icc 1 b,
          ((posNegSet l (N + 1) a b).filter (fun v => v (Fin.last N) = -(c : ℤ))).card) =
        ∑ c ∈ Finset.Icc 1 b, signedCount N a (b - c) := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [Finset.mem_Icc] at hc
      rw [hfiber (-(c : ℤ)) (by omega) (by simp [hc.2])]
      have h1 : Int.toNat (-(c : ℤ)) = 0 := by omega
      have h2 : Int.toNat (- -(c : ℤ)) = c := by simp
      rw [h1, h2, Nat.sub_zero]
      exact posNegSet_card_eq_signedCount hl N a (b - c) ha (by omega)
    rw [hz0, hzpos, hzneg]

/-- **Exact Combinatorial Ball Size (`signedBallFin_card_eq_ballCount`, 100% UNCONDITIONAL)**:
For every `l ≥ 1`, `N : ℕ`, and `s : ℤ`, `(signedBallFin l N s).card = ballCount l N s`, linking
Lemma P's `V_s(F)` directly to the exact binomial sum of the companion paper. -/
theorem signedBallFin_card_eq_ballCount {l : ℕ} (hl : 1 ≤ l) (N : ℕ) (s : ℤ) :
    (signedBallFin l N s).card = ballCount l N s := by
  unfold ballCount
  let pairs := (Finset.range l ×ˢ Finset.range l).filter
    (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = s ∧ ab.1 + ab.2 ≤ l - 1)
  have htonat_diff : ∀ z : ℤ, (Int.toNat z : ℤ) - (Int.toNat (-z) : ℤ) = z := by intro z; omega
  have htonat_sum : ∀ z : ℤ, Int.toNat z + Int.toNat (-z) = z.natAbs := by intro z; omega
  have hsum_rel : ∀ v : Fin N → ℤ,
      ((posSum v : ℤ) - (negSum v : ℤ) = ∑ i, v i) ∧
      posSum v + negSum v = ∑ i, (v i).natAbs := by
    intro v
    constructor
    · unfold posSum negSum
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => htonat_diff (v i))
    · unfold posSum negSum
      rw [← Finset.sum_add_distrib]
      simp [htonat_sum]
  have hmaps : ∀ v ∈ signedBallFin l N s, (posSum v, negSum v) ∈ pairs := by
    intro v hv
    rw [mem_signedBallFin hl] at hv
    rcases hsum_rel v with ⟨hd, hs_abs⟩
    dsimp only [pairs]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl (fun ab hab => ?_)
  change ab ∈ (Finset.range l ×ˢ Finset.range l).filter _ at hab
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
  have hfib_eq :
      (signedBallFin l N s).filter (fun v => (posSum v, negSum v) = ab) =
      posNegSet l N ab.1 ab.2 := by
    ext v
    rw [Finset.mem_filter, mem_signedBallFin hl, mem_posNegSet (by omega) (by omega) hl, Prod.ext_iff]
    rcases hsum_rel v with ⟨hd, hs_abs⟩
    constructor
    · exact fun h => h.2
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, by omega⟩, h1, h2⟩
  rw [hfib_eq, posNegSet_card_eq_signedCount hl N ab.1 ab.2 (by omega) (by omega)]

/-- Monotonicity of `ballCount l N s` in `N` (append zero coordinates, the companion paper). -/
theorem ballCount_mono {l N₁ N₂ : ℕ} (_hl : 1 ≤ l) (hN : N₁ ≤ N₂) (s : ℤ) :
    ballCount l N₁ s ≤ ballCount l N₂ s := by
  have hsc_mono : ∀ {a b n₁ n₂ : ℕ}, n₁ ≤ n₂ → signedCount n₁ a b ≤ signedCount n₂ a b := by
    intro a b n₁ n₂ hn
    obtain ⟨d, rfl⟩ : ∃ d, n₂ = n₁ + d := ⟨n₂ - n₁, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : signedCount (n₁ + d) a b ≤ signedCount (n₁ + d + 1) a b := by
        rw [signedCount_succ]
        omega
      exact le_trans (ih (by omega)) hstep
  unfold ballCount
  exact Finset.sum_le_sum (fun ab _ => hsc_mono hN)

/-- Monotonicity of `beta l N` in `N`. -/
theorem beta_mono {l N₁ N₂ : ℕ} (hl : 1 ≤ l) (hN : N₁ ≤ N₂) :
    beta l N₁ ≤ beta l N₂ := by
  unfold beta
  exact max_le_max (ballCount_mono hl hN 0) (ballCount_mono hl hN 1)

/-- Standard basis lower bound: for `l ≥ 2`, `N ≤ ballCount l N 1 ≤ beta l N`, because all `N`
unit vectors `e_r` belong to `signedBallFin l N 1`. -/
theorem le_beta_of_two_le {l : ℕ} (hl : 2 ≤ l) (N : ℕ) :
    N ≤ beta l N := by
  have h1 : N ≤ ballCount l N 1 := by
    rw [← signedBallFin_card_eq_ballCount (by omega) N 1]
    let basis : Fin N → (Fin N → ℤ) := fun r j => if j = r then 1 else 0
    have hinj : Set.InjOn basis ((Finset.univ : Finset (Fin N)) : Set (Fin N)) := by
      intro r₁ _ r₂ _ heq
      by_contra hne
      have h := congr_fun heq r₁
      simp [basis, hne] at h
    have hle := Finset.card_le_card_of_injOn basis (t := signedBallFin l N 1) ?_ hinj
    · simpa using hle
    · intro r _
      rw [Finset.mem_coe, mem_signedBallFin (by omega)]
      simp only [basis]
      refine ⟨?_, ?_⟩
      · simp
      · have hsum : (∑ i : Fin N, (if i = r then (1 : ℤ) else 0).natAbs) = 1 := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro b _ hb; simp [hb]
          · intro hnot; exact absurd (Finset.mem_univ r) hnot
        omega
  exact le_trans h1 (le_max_right _ _)

theorem beta_zero {l : ℕ} (hl : 1 ≤ l) : beta l 0 = 1 := by
  unfold beta
  rw [← signedBallFin_card_eq_ballCount hl 0 0, ← signedBallFin_card_eq_ballCount hl 0 1]
  have hc0 : (signedBallFin l 0 0).card = 1 := by
    have hset : signedBallFin l 0 0 = {fun i => Fin.elim0 i} := by
      ext v
      rw [mem_signedBallFin hl, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; simp
    rw [hset, Finset.card_singleton]
  have hc1 : (signedBallFin l 0 1).card = 0 := by
    rw [Finset.card_eq_zero]
    ext v
    simp [mem_signedBallFin hl]
  rw [hc0, hc1]
  decide

/-- Fast computable search for `ν_l(j) = max {N : β_l(N) ≤ l ^ j}` (companion paper, Section 2).
Terminates immediately at `cur = ν_l(j)` (`ν_l(j) + 1` steps), while fuel `l ^ j` is mathematically
guaranteed sufficient because `N ≤ β_l(N)` for all `l ≥ 2`. -/
def nuAux (l cap cur : ℕ) : ℕ → ℕ
  | 0 => cur
  | fuel + 1 =>
    if beta l (cur + 1) ≤ cap then nuAux l cap (cur + 1) fuel else cur

/-- Exact signed-combination packing bound `ν_l(j)` (companion paper, Section 2). -/
def nu (l j : ℕ) : ℕ :=
  nuAux l (l ^ j) 0 (l ^ j)

private theorem nuAux_spec {l cap : ℕ} (hl : 2 ≤ l) :
    ∀ fuel cur : ℕ,
      beta l cur ≤ cap →
      cap ≤ cur + fuel →
      beta l (nuAux l cap cur fuel) ≤ cap ∧ cap < beta l (nuAux l cap cur fuel + 1)
  | 0, cur, hcur, hcap => by
    unfold nuAux
    refine ⟨hcur, ?_⟩
    have hlb : cur + 1 ≤ beta l (cur + 1) := le_beta_of_two_le hl (cur + 1)
    omega
  | fuel + 1, cur, hcur, hcap => by
    unfold nuAux
    split_ifs with hnext
    · exact nuAux_spec hl fuel (cur + 1) hnext (by omega)
    · exact ⟨hcur, by omega⟩

theorem beta_nu_le {l : ℕ} (hl : 2 ≤ l) (j : ℕ) :
    beta l (nu l j) ≤ l ^ j :=
  (nuAux_spec hl (l ^ j) 0 (by rw [beta_zero (by omega)]; exact one_le_pow₀ (by omega))
    (by simp)).1

theorem lt_beta_nu_succ {l : ℕ} (hl : 2 ≤ l) (j : ℕ) :
    l ^ j < beta l (nu l j + 1) :=
  (nuAux_spec hl (l ^ j) 0 (by rw [beta_zero (by omega)]; exact one_le_pow₀ (by omega))
    (by simp)).2

/-- Exact Galois characterization of `nu l j`: `N ≤ nu l j ↔ beta l N ≤ l ^ j` (`l ≥ 2`). -/
theorem le_nu_iff {l N j : ℕ} (hl : 2 ≤ l) :
    N ≤ nu l j ↔ beta l N ≤ l ^ j := by
  constructor
  · intro hle
    exact le_trans (beta_mono (l := l) (by omega) hle) (beta_nu_le hl j)
  · intro hbeta
    by_contra hgt
    have hge : nu l j + 1 ≤ N := by omega
    have hle := beta_mono (l := l) (by omega) hge
    have hlt := lt_beta_nu_succ hl j
    omega

/-- **Lemma P (`lemmaP_packing_bound`, 100% UNCONDITIONAL)**:
At most `nu l S.card` members of `M` (`l ≥ 3, k ≥ 2, m > k ^ l`) have their `(ZMod l)^{P_k}`
classes supported on `S` (companion paper, Section 2). -/
theorem lemmaP_packing_bound {l k m : ℕ} {M S F : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    (hFM : F ⊆ M)
    (hvanish : ∀ x ∈ F, ∀ p, Nat.Prime p → p < k → p ∉ S → l ∣ x.factorization p) :
    F.card ≤ nu l S.card := by
  rw [le_nu_iff (by omega)]
  unfold beta
  have hs0 : ballCount l F.card 0 ≤ l ^ S.card := by
    rw [← signedBallFin_card_eq_ballCount (by omega) F.card 0, ← signedBall_card_eq_signedBallFin]
    exact lemmaP_signedBall_card_le 0 hl hk hm hM hrough hFM hvanish
  have hs1 : ballCount l F.card 1 ≤ l ^ S.card := by
    rw [← signedBallFin_card_eq_ballCount (by omega) F.card 1, ← signedBall_card_eq_signedBallFin]
    exact lemmaP_signedBall_card_le 1 hl hk hm hM hrough hFM hvanish
  exact max_le hs0 hs1

/-! ## 7. Exact Closed Forms (`l = 4`), Universal Small-`j` Values (`j ≤ 2`), & `nu` Table -/

/-- Exact closed form `|V_0(N)| = N^2 - N + 1` at `l = 4` (companion paper, Section 2). -/
theorem ballCount_four_zero (N : ℕ) :
    ballCount 4 N 0 = N ^ 2 - N + 1 := by
  have hpairs : (Finset.range 4 ×ˢ Finset.range 4).filter
      (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = 0 ∧ ab.1 + ab.2 ≤ 3) = {(0, 0), (1, 1)} := by
    decide
  rw [ballCount, hpairs, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs00 : signedCount N 0 0 = 1 := by
    unfold signedCount posCompWays weakCompWays
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; simp [hi0]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hs11 : signedCount N 1 1 = N * (N - 1) := by
    cases N with
    | zero => decide
    | succ m =>
      unfold signedCount posCompWays weakCompWays
      rw [Finset.sum_eq_single 1]
      · cases m with
        | zero => simp
        | succ m' =>
          simp [Nat.choose_one_right]
      · intro i _ hi1
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
        · simp
        · have hi2 : 2 ≤ i := by omega
          have hchoose0 : Nat.choose 0 (i - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hchoose0]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hs00, hs11]
  cases N with
  | zero => simp
  | succ m =>
    have hge : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    have hsub1 : m + 1 - 1 = m := by omega
    rw [hsub1]
    zify [hge]
    ring

/-- Exact closed form `2 * |V_1(N)| = N * (N^2 - N + 2)` at `l = 4` (companion paper, Section 2). -/
theorem ballCount_four_one (N : ℕ) :
    2 * ballCount 4 N 1 = N * (N ^ 2 - N + 2) := by
  have hpairs : (Finset.range 4 ×ˢ Finset.range 4).filter
      (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = 1 ∧ ab.1 + ab.2 ≤ 3) = {(1, 0), (2, 1)} := by
    decide
  rw [ballCount, hpairs, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs10 : signedCount N 1 0 = N := by
    unfold signedCount posCompWays weakCompWays
    rw [Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right]
    · intro i _ hi1
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
      · simp
      · have hchoose0 : Nat.choose 0 (i - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hchoose0]
    · intro hnot
      cases N with
      | zero => simp at hnot ⊢
      | succ m => exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hs21 : 2 * signedCount N 2 1 = N * (N - 1) * N := by
    cases N with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ u =>
        unfold signedCount posCompWays weakCompWays
        have hsum12 :
            ∑ i ∈ Finset.range (u + 3),
              (u + 2).choose i * (if 2 = 0 then if i = 0 then 1 else 0 else if i = 0 then 0 else Nat.choose 1 (i - 1)) *
                (if 1 = 0 then 1 else if u + 2 - i = 0 then 0 else (u + 2 - i + 1 - 1).choose 1) =
            (u + 2) * (u + 1) + (u + 2).choose 2 * u := by
          have h12_sub : ({1, 2} : Finset ℕ) ⊆ Finset.range (u + 3) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [Finset.mem_range]; omega
          rw [← Finset.sum_subset h12_sub]
          · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
            have hsub1 : u + 2 - 1 = u + 1 := by omega
            have hsub2 : u + 2 - 2 = u := by omega
            rw [hsub1, hsub2]
            cases u with
            | zero => simp
            | succ w => simp [Nat.choose_one_right]
          · intro i _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
            · simp
            · have hi3 : 3 ≤ i := by omega
              have hc0 : Nat.choose 1 (i - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              simp [hc0]
        change 2 * (∑ i ∈ Finset.range (u + 3), _) = _
        rw [hsum12]
        have hc2 : 2 * (u + 2).choose 2 = (u + 2) * (u + 1) := by
          have hch := Nat.choose_two_right (u + 2)
          have hsub : u + 2 - 1 = u + 1 := by omega
          rw [hsub] at hch
          have hmul_even : 2 ∣ (u + 2) * (u + 1) := by
            rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · refine ⟨(k + 1) * (2 * k + 1), ?_⟩; ring
            · refine ⟨(2 * k + 3) * (k + 1), ?_⟩; ring
          rw [hch, Nat.mul_div_cancel' hmul_even]
        calc
          2 * ((u + 2) * (u + 1) + (u + 2).choose 2 * u)
              = 2 * ((u + 2) * (u + 1)) + (2 * (u + 2).choose 2) * u := by ring
          _ = 2 * ((u + 2) * (u + 1)) + (u + 2) * (u + 1) * u := by rw [hc2]
          _ = (u + 2) * (u + 1) * (u + 2) := by ring
  cases N with
  | zero => simp [hs10, hs21]
  | succ m =>
    have hsq : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    have h2 : 2 * (signedCount (m + 1) 1 0 + signedCount (m + 1) 2 1) =
        2 * (m + 1) + (m + 1) * m * (m + 1) := by
      rw [mul_add, hs10, hs21]
      simp
    rw [h2]
    zify [hsq]
    ring

/-! ## 7b. Fast Stack-Shallow `fastBeta` Evaluator (`O(k)` Binomials) -/

private theorem succ_mul_choose_eq :
    ∀ n k : ℕ, (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | n + 1, 0 => by simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
    have ih1 := succ_mul_choose_eq n k
    have ih2 := succ_mul_choose_eq n (k + 1)
    rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.choose_succ_succ n k]
    calc
      (n + 1 + 1) * (n.choose k + n.choose (k + 1))
          = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) +
              (n.choose k + n.choose (k + 1)) := by ring
      _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
            (n + 1).choose (k + 1) := by rw [ih1, ih2, ← Nat.choose_succ_succ n k]
      _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 1 + 1) := by ring

/-- Multiplicative `O(k)` binomial coefficient (`fastChoose n k = Nat.choose n k`), avoiding
exponential Pascal-triangle unfolding in pure-kernel `decide`. -/
def fastChoose : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (fastChoose n k * (n + 1)) / (k + 1)

theorem fastChoose_eq_choose : ∀ k n : ℕ, fastChoose n k = Nat.choose n k
  | 0, _ => by simp [fastChoose]
  | k + 1, 0 => by simp [fastChoose]
  | k + 1, n + 1 => by
    unfold fastChoose
    rw [fastChoose_eq_choose k n, mul_comm _ (n + 1), succ_mul_choose_eq n k]
    exact Nat.mul_div_cancel _ (Nat.succ_pos k)

/-- Symmetry-reduced `O(min k (n - k))` binomial coefficient. -/
def fastChooseSym (n k : ℕ) : ℕ :=
  if fastLt n k then 0
  else if fastLt (n - k) k then fastChoose n (n - k)
  else fastChoose n k

theorem fastChooseSym_eq_choose (n k : ℕ) : fastChooseSym n k = Nat.choose n k := by
  unfold fastChooseSym
  by_cases hnk : fastLt n k
  · rw [hnk]; simp only [↓reduceIte]
    exact (Nat.choose_eq_zero_of_lt (fastLt_iff.mp hnk)).symm
  · rw [Bool.eq_false_iff.mpr hnk]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : k ≤ n := by have : ¬ n < k := fun h => hnk (fastLt_iff.mpr h); omega
    by_cases hsym : fastLt (n - k) k
    · rw [hsym]; simp only [↓reduceIte, fastChoose_eq_choose]
      exact Nat.choose_symm hle
    · rw [Bool.eq_false_iff.mpr hsym]; simp only [Bool.false_eq_true, ↓reduceIte, fastChoose_eq_choose]

def fastPosComp (a i : ℕ) : ℕ :=
  if fastZero a then (if fastZero i then 1 else 0)
  else if fastZero i then 0
  else fastChooseSym (a - 1) (i - 1)

def fastWeakComp (m b : ℕ) : ℕ :=
  if fastZero b then 1
  else if fastZero m then 0
  else fastChooseSym (m + b - 1) b

theorem fastPosComp_eq (a i : ℕ) : fastPosComp a i = posCompWays a i := by
  cases a <;> cases i <;> simp [fastPosComp, posCompWays, fastZero, fastChooseSym_eq_choose]

theorem fastWeakComp_eq (m b : ℕ) : fastWeakComp m b = weakCompWays m b := by
  cases b <;> cases m <;> simp [fastWeakComp, weakCompWays, fastZero, fastChooseSym_eq_choose]

/-- Stack-depth-8 evaluator for `signedCount N a b` summing only up to `min N a`. -/
def fastSignedCount (N a b : ℕ) : ℕ :=
  let top := if fastLe N a then N + 1 else a + 1
  sumRangeFuel 8 0 top (fun i => fastChooseSym N i * fastPosComp a i * fastWeakComp (N - i) b)

theorem fastSignedCount_eq {N a b : ℕ} (ha : a ≤ 255) :
    fastSignedCount N a b = signedCount N a b := by
  unfold fastSignedCount signedCount
  by_cases hNa : fastLe N a
  · rw [hNa]; simp only [↓reduceIte]
    have hle : N ≤ a := fastLe_iff.mp hNa
    rw [sumRangeFuel_eq_sum_range _ 8 0 (N + 1) (by omega)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [fastChooseSym_eq_choose, fastPosComp_eq, fastWeakComp_eq]
  · rw [Bool.eq_false_iff.mpr hNa]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : a < N := by have : ¬ N ≤ a := fun h => hNa (fastLe_iff.mpr h); omega
    rw [sumRangeFuel_eq_sum_range _ 8 0 (a + 1) (by omega)]
    have hsub : Finset.range (a + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (by omega)
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [fastChooseSym_eq_choose, fastPosComp_eq, fastWeakComp_eq]
    · intro i _ hnot
      rw [Finset.mem_range] at hnot
      have hia : a + 1 ≤ i := by omega
      have hp0 : posCompWays a i = 0 := by
        unfold posCompWays
        have hi_ne : i ≠ 0 := by omega
        rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | hapos
        · simp [hi_ne]
        · have ha_ne : a ≠ 0 := by omega
          have hc0 : Nat.choose (a - 1) (i - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [ha_ne, hi_ne, hc0]
      rw [hp0, mul_zero, zero_mul]

def fastBall0 (l N : ℕ) : ℕ :=
  sumRangeFuel 7 0 ((l - 1) / 2 + 1) (fun b => fastSignedCount N b b)

def fastBall1 (l N : ℕ) : ℕ :=
  sumRangeFuel 7 0 ((l - 2) / 2 + 1) (fun b => fastSignedCount N (b + 1) b)

/-- Fast stack-depth-7 evaluator for `beta l N` (`2 ≤ l ≤ 256`, valid for ALL `N : ℕ`!). -/
def fastBeta (l N : ℕ) : ℕ :=
  let b0 := fastBall0 l N
  let b1 := fastBall1 l N
  if fastLe b0 b1 then b1 else b0

theorem fastBall0_eq {l : ℕ} (hl : 2 ≤ l) (hl256 : l ≤ 256) (N : ℕ) :
    fastBall0 l N = ballCount l N 0 := by
  unfold fastBall0 ballCount
  rw [sumRangeFuel_eq_sum_range _ 7 0 ((l - 1) / 2 + 1) (by omega)]
  refine Finset.sum_bij (fun b _ => (b, b)) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_range] at hb
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · intro b₁ _ b₂ _ heq
    exact (Prod.mk.inj heq).1
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    refine ⟨ab.2, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext (by omega) rfl
  · intro b hb
    rw [Finset.mem_range] at hb
    simp only [zero_add]
    exact fastSignedCount_eq (by omega)

theorem fastBall1_eq {l : ℕ} (hl : 2 ≤ l) (hl256 : l ≤ 256) (N : ℕ) :
    fastBall1 l N = ballCount l N 1 := by
  unfold fastBall1 ballCount
  rw [sumRangeFuel_eq_sum_range _ 7 0 ((l - 2) / 2 + 1) (by omega)]
  refine Finset.sum_bij (fun b _ => (b + 1, b)) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_range] at hb
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · intro b₁ _ b₂ _ heq
    exact (Prod.mk.inj heq).2
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    refine ⟨ab.2, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext (by omega) rfl
  · intro b hb
    rw [Finset.mem_range] at hb
    simp only [zero_add]
    exact fastSignedCount_eq (by omega)

theorem fastBeta_eq_beta {l : ℕ} (hl : 2 ≤ l) (hl256 : l ≤ 256) (N : ℕ) :
    fastBeta l N = beta l N := by
  unfold fastBeta beta
  dsimp only
  rw [fastBall0_eq hl hl256 N, fastBall1_eq hl hl256 N]
  by_cases hle : fastLe (ballCount l N 0) (ballCount l N 1)
  · rw [hle]; simp only [↓reduceIte]
    exact (max_eq_right (fastLe_iff.mp hle)).symm
  · rw [Bool.eq_false_iff.mpr hle]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : ballCount l N 1 ≤ ballCount l N 0 := by
      have : ¬ ballCount l N 0 ≤ ballCount l N 1 := fun h => hle (fastLe_iff.mpr h)
      omega
    exact (max_eq_left hgt).symm

/-- Upper-bound certificate for `nu l j ≤ v` via a single `fastBeta` evaluation (`2 ≤ l ≤ 256`). -/
theorem nu_le_of_fastBeta_gt {l j v : ℕ} (hl : 2 ≤ l) (hl256 : l ≤ 256)
    (h : fastLt (l ^ j) (fastBeta l (v + 1)) = true) :
    nu l j ≤ v := by
  rw [fastLt_iff, fastBeta_eq_beta hl hl256 (v + 1)] at h
  by_contra hgt
  have hge : v + 1 ≤ nu l j := by omega
  have hle : beta l (v + 1) ≤ l ^ j := (le_nu_iff hl).mp hge
  omega

/-- Two-sided certificate `nu l j = v` via two `fastBeta` evaluations (`2 ≤ l ≤ 256`). -/
def checkNuEq (l j v : ℕ) : Bool :=
  fastLe (fastBeta l v) (l ^ j) && fastLt (l ^ j) (fastBeta l (v + 1))

theorem eq_nu_of_checkNuEq {l j v : ℕ} (hl : 2 ≤ l) (hl256 : l ≤ 256)
    (h : checkNuEq l j v = true) : nu l j = v := by
  unfold checkNuEq at h
  simp only [Bool.and_eq_true] at h
  have hhi : nu l j ≤ v := nu_le_of_fastBeta_gt hl hl256 h.2
  have hlo : v ≤ nu l j := by
    rw [le_nu_iff hl, ← fastBeta_eq_beta hl hl256 v]
    exact fastLe_iff.mp h.1
  omega

/-! ## 8. Universal Small-`j` Values (`j ≤ 2`) & Full `nu` Table Verification -/

private theorem nat_dvd_natAbs_of_intCast_dvd {l : ℕ} {z : ℤ} (h : (l : ℤ) ∣ z) :
    l ∣ z.natAbs := by
  rcases h with ⟨k, rfl⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact dvd_mul_right l k.natAbs

/-- For every `l ≥ 2`, `nu l 0 = 1` (`check/check.md` §1). -/
theorem nu_zero {l : ℕ} (hl : 2 ≤ l) : nu l 0 = 1 := by
  have hle1 : 1 ≤ nu l 0 := by
    rw [le_nu_iff hl]
    unfold beta
    rw [← signedBallFin_card_eq_ballCount (by omega) 1 0,
        ← signedBallFin_card_eq_ballCount (by omega) 1 1]
    have h0 : signedBallFin l 1 0 = {fun _ => 0} := by
      ext v
      rw [mem_signedBallFin (by omega), Finset.mem_singleton]
      constructor
      · rintro ⟨hs, _⟩
        ext i; fin_cases i; simpa using hs
      · rintro rfl; simp
    have h1 : signedBallFin l 1 1 = {fun _ => 1} := by
      ext v
      rw [mem_signedBallFin (by omega), Finset.mem_singleton]
      constructor
      · rintro ⟨hs, _⟩
        ext i; fin_cases i; simpa using hs
      · rintro rfl; simp; omega
    rw [h0, h1]; simp
  have hlt2 : ¬ (2 ≤ nu l 0) := by
    rw [le_nu_iff hl, pow_zero]
    have := le_beta_of_two_le hl 2
    omega
  omega

/-- For every `l ≥ 3`, `nu l 1 = 2` (`check/check.md` §1). -/
theorem nu_one {l : ℕ} (hl : 3 ≤ l) : nu l 1 = 2 := by
  have : NeZero l := ⟨by omega⟩
  have hle2 : 2 ≤ nu l 1 := by
    rw [le_nu_iff (by omega)]
    unfold beta
    have hinj2 : ∀ s : ℤ, ballCount l 2 s ≤ l := by
      intro s
      rw [← signedBallFin_card_eq_ballCount (by omega) 2 s]
      let proj : (Fin 2 → ℤ) → ZMod l := fun v => (v 0 : ZMod l)
      have hinj : Set.InjOn proj (signedBallFin l 2 s : Set (Fin 2 → ℤ)) := by
        intro v₁ hv₁ v₂ hv₂ heq
        rw [Finset.mem_coe, mem_signedBallFin (by omega)] at hv₁ hv₂
        rcases hv₁ with ⟨hs1, ha1⟩
        rcases hv₂ with ⟨hs2, ha2⟩
        rw [Fin.sum_univ_two] at hs1 hs2 ha1 ha2
        by_contra hne
        have hd0_ne : v₁ 0 - v₂ 0 ≠ 0 := by
          intro h0
          apply hne
          ext ⟨i, hi⟩
          interval_cases i
          · change v₁ 0 = v₂ 0; omega
          · change v₁ 1 = v₂ 1; omega
        have hdvd0 : (l : ℤ) ∣ v₁ 0 - v₂ 0 :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub (v₂ 0) (v₁ 0) l).mp heq.symm
        have hdvd_nat : l ∣ (v₁ 0 - v₂ 0).natAbs := nat_dvd_natAbs_of_intCast_dvd hdvd0
        have hge_l : l ≤ (v₁ 0 - v₂ 0).natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hd0_ne) hdvd_nat
        have hd1_eq : v₁ 1 - v₂ 1 = -(v₁ 0 - v₂ 0) := by omega
        have habs_eq : (v₁ 1 - v₂ 1).natAbs = (v₁ 0 - v₂ 0).natAbs := by
          rw [hd1_eq, Int.natAbs_neg]
        have htri0 : (v₁ 0 - v₂ 0).natAbs ≤ (v₁ 0).natAbs + (v₂ 0).natAbs := by
          simpa [← sub_eq_add_neg] using Int.natAbs_add_le (v₁ 0) (-v₂ 0)
        have htri1 : (v₁ 1 - v₂ 1).natAbs ≤ (v₁ 1).natAbs + (v₂ 1).natAbs := by
          simpa [← sub_eq_add_neg] using Int.natAbs_add_le (v₁ 1) (-v₂ 1)
        omega
      have hcard := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
      simpa [ZMod.card] using hcard
    simpa using max_le (hinj2 0) (hinj2 1)
  have hlt3 : ¬ (3 ≤ nu l 1) := by
    rw [le_nu_iff (by omega), pow_one]
    have hgt : l < ballCount l 3 0 := by
      unfold ballCount
      let m := (l - 1) / 2
      have hm1 : 1 ≤ m := by omega
      let sub : Finset (ℕ × ℕ) := (Finset.Icc 0 m).map
        ⟨fun a => (a, a), fun x y h => (Prod.mk.inj h).1⟩
      have hsub : sub ⊆ (Finset.range l ×ˢ Finset.range l).filter
          (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = 0 ∧ ab.1 + ab.2 ≤ l - 1) := by
        intro ab hab
        rcases Finset.mem_map.mp hab with ⟨a, ha, rfl⟩
        rw [Finset.mem_Icc] at ha
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        change (a < l ∧ a < l) ∧ (a : ℤ) - (a : ℤ) = 0 ∧ a + a ≤ l - 1
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      have hsum_le : ∑ ab ∈ sub, signedCount 3 ab.1 ab.2 ≤
          ∑ ab ∈ (Finset.range l ×ˢ Finset.range l).filter
            (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = 0 ∧ ab.1 + ab.2 ≤ l - 1),
            signedCount 3 ab.1 ab.2 := Finset.sum_le_sum_of_subset hsub
      dsimp only [sub] at hsum_le
      rw [Finset.sum_map] at hsum_le
      change ∑ x ∈ Finset.Icc 0 m, signedCount 3 x x ≤ _ at hsum_le
      rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le m),
          Finset.sum_insert (by simp)] at hsum_le
      have hs0 : signedCount 3 0 0 = 1 := by decide
      have hs_ge6 : ∀ a ∈ Finset.Icc 1 m, 6 ≤ signedCount 3 a a := by
        intro a ha
        rw [Finset.mem_Icc] at ha
        unfold signedCount
        have hmem1 : (1 : ℕ) ∈ Finset.range 4 := by decide
        have hterm := Finset.single_le_sum (f := fun i =>
          Nat.choose 3 i * posCompWays a i * weakCompWays (3 - i) a)
          (fun _ _ => Nat.zero_le _) hmem1
        have hval : Nat.choose 3 1 * posCompWays a 1 * weakCompWays 2 a = 3 * (a + 1) := by
          have ha0 : a ≠ 0 := by omega
          simp only [Nat.choose_one_right, posCompWays, ha0, ↓reduceIte, Nat.sub_self,
            Nat.choose_zero_right, weakCompWays, (by decide : (2 : ℕ) ≠ 0)]
          have h2a : 2 + a - 1 = a + 1 := by omega
          have hca : Nat.choose (a + 1) a = a + 1 := by
            rw [← Nat.choose_symm (by omega : a ≤ a + 1)]
            have : a + 1 - a = 1 := by omega
            rw [this, Nat.choose_one_right]
          rw [h2a, hca]
          simp
        change Nat.choose 3 1 * posCompWays a 1 * weakCompWays 2 a ≤
          ∑ i ∈ Finset.range (3 + 1), Nat.choose 3 i * posCompWays a i * weakCompWays (3 - i) a at hterm
        rw [hval] at hterm
        exact le_trans (by omega : 6 ≤ 3 * (a + 1)) hterm
      have hsum6 : 6 * m ≤ ∑ x ∈ Finset.Icc 1 m, signedCount 3 x x := by
        have hcard : (Finset.Icc 1 m).card = m := by simp
        calc
          6 * m = ∑ _x ∈ Finset.Icc 1 m, 6 := by simp [hcard, mul_comm]
          _ ≤ ∑ x ∈ Finset.Icc 1 m, signedCount 3 x x := Finset.sum_le_sum hs_ge6
      rw [hs0] at hsum_le
      simp only [zero_add] at hsum_le
      omega
    have : ballCount l 3 0 ≤ beta l 3 := le_max_left _ _
    omega
  omega

private theorem ballCount_three_le_sq {l : ℕ} (hl : 3 ≤ l) (s : ℤ) :
    ballCount l 3 s ≤ l ^ 2 := by
  have : NeZero l := ⟨by omega⟩
  rw [← signedBallFin_card_eq_ballCount (by omega) 3 s]
  let proj : (Fin 3 → ℤ) → ZMod l × ZMod l := fun v => ((v 0 : ZMod l), (v 1 : ZMod l))
  have hinj : Set.InjOn proj (signedBallFin l 3 s : Set (Fin 3 → ℤ)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_coe, mem_signedBallFin (by omega)] at hv₁ hv₂
    rcases hv₁ with ⟨hs1, ha1⟩
    rcases hv₂ with ⟨hs2, ha2⟩
    rw [Fin.sum_univ_three] at hs1 hs2 ha1 ha2
    rcases Prod.mk.inj heq with ⟨heq0, heq1⟩
    have heq2 : (v₁ 2 : ZMod l) = (v₂ 2 : ZMod l) := by
      have hs_cast : ((v₁ 0 + v₁ 1 + v₁ 2 : ℤ) : ZMod l) =
          ((v₂ 0 + v₂ 1 + v₂ 2 : ℤ) : ZMod l) := by rw [hs1, hs2]
      push_cast at hs_cast
      rw [heq0, heq1] at hs_cast
      exact add_left_cancel hs_cast
    have hdvd : ∀ i : Fin 3, l ∣ (v₁ i - v₂ i).natAbs := by
      intro i
      have hzi : (v₁ i : ZMod l) = (v₂ i : ZMod l) := by
        fin_cases i
        · exact heq0
        · exact heq1
        · exact heq2
      have hdz : (l : ℤ) ∣ v₁ i - v₂ i :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub (v₂ i) (v₁ i) l).mp hzi.symm
      exact nat_dvd_natAbs_of_intCast_dvd hdz
    have hsum_abs : (v₁ 0 - v₂ 0).natAbs + (v₁ 1 - v₂ 1).natAbs + (v₁ 2 - v₂ 2).natAbs ≤
        2 * (l - 1) := by
      have ht0 : (v₁ 0 - v₂ 0).natAbs ≤ (v₁ 0).natAbs + (v₂ 0).natAbs := by
        simpa [← sub_eq_add_neg] using Int.natAbs_add_le (v₁ 0) (-v₂ 0)
      have ht1 : (v₁ 1 - v₂ 1).natAbs ≤ (v₁ 1).natAbs + (v₂ 1).natAbs := by
        simpa [← sub_eq_add_neg] using Int.natAbs_add_le (v₁ 1) (-v₂ 1)
      have ht2 : (v₁ 2 - v₂ 2).natAbs ≤ (v₁ 2).natAbs + (v₂ 2).natAbs := by
        simpa [← sub_eq_add_neg] using Int.natAbs_add_le (v₁ 2) (-v₂ 2)
      omega
    have hd_sum0 : (v₁ 0 - v₂ 0) + (v₁ 1 - v₂ 1) + (v₁ 2 - v₂ 2) = 0 := by omega
    have hall0 : v₁ 0 - v₂ 0 = 0 ∧ v₁ 1 - v₂ 1 = 0 ∧ v₁ 2 - v₂ 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · by_contra h0
        have hg0 : l ≤ (v₁ 0 - v₂ 0).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (hdvd 0)
        have h12 : v₁ 1 - v₂ 1 ≠ 0 ∨ v₁ 2 - v₂ 2 ≠ 0 := by omega
        rcases h12 with h1 | h2
        · have hg1 : l ≤ (v₁ 1 - v₂ 1).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr h1) (hdvd 1)
          omega
        · have hg2 : l ≤ (v₁ 2 - v₂ 2).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr h2) (hdvd 2)
          omega
      · by_contra h1
        have hg1 : l ≤ (v₁ 1 - v₂ 1).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr h1) (hdvd 1)
        have h02 : v₁ 0 - v₂ 0 ≠ 0 ∨ v₁ 2 - v₂ 2 ≠ 0 := by omega
        rcases h02 with h0 | h2
        · have hg0 : l ≤ (v₁ 0 - v₂ 0).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (hdvd 0)
          omega
        · have hg2 : l ≤ (v₁ 2 - v₂ 2).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr h2) (hdvd 2)
          omega
      · by_contra h2
        have hg2 : l ≤ (v₁ 2 - v₂ 2).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr h2) (hdvd 2)
        have h01 : v₁ 0 - v₂ 0 ≠ 0 ∨ v₁ 1 - v₂ 1 ≠ 0 := by omega
        rcases h01 with h0 | h1
        · have hg0 : l ≤ (v₁ 0 - v₂ 0).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (hdvd 0)
          omega
        · have hg1 : l ≤ (v₁ 1 - v₂ 1).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr h1) (hdvd 1)
          omega
    rcases hall0 with ⟨hz0, hz1, hz2⟩
    ext i
    fin_cases i
    · exact sub_eq_zero.mp hz0
    · exact sub_eq_zero.mp hz1
    · exact sub_eq_zero.mp hz2
  have hcard := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
  simpa [ZMod.card, sq] using hcard

private theorem sq_lt_ballCount_four_zero {l : ℕ} (hl13 : 13 ≤ l) :
    l ^ 2 < ballCount l 4 0 := by
  unfold ballCount
  let m := (l - 1) / 2
  have hm6 : 6 ≤ m := by omega
  have hmem_mm : (m, m) ∈ (Finset.range l ×ˢ Finset.range l).filter
      (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = 0 ∧ ab.1 + ab.2 ≤ l - 1) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hsingle : signedCount 4 m m ≤
      ∑ ab ∈ (Finset.range l ×ˢ Finset.range l).filter
        (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = 0 ∧ ab.1 + ab.2 ≤ l - 1),
        signedCount 4 ab.1 ab.2 :=
    Finset.single_le_sum (f := fun ab : ℕ × ℕ => signedCount 4 ab.1 ab.2)
      (fun _ _ => Nat.zero_le _) hmem_mm
  have hsc_lb : 6 * (m - 1) * (m + 1) ≤ signedCount 4 m m := by
    unfold signedCount
    have hmem2 : (2 : ℕ) ∈ Finset.range 5 := by decide
    have hterm := Finset.single_le_sum (f := fun i =>
      Nat.choose 4 i * posCompWays m i * weakCompWays (4 - i) m)
      (fun _ _ => Nat.zero_le _) hmem2
    have hval : Nat.choose 4 2 * posCompWays m 2 * weakCompWays 2 m =
        6 * (m - 1) * (m + 1) := by
      have hm0 : m ≠ 0 := by omega
      have hc42 : Nat.choose 4 2 = 6 := by decide
      have h2m : 2 + m - 1 = m + 1 := by omega
      simp [hc42, posCompWays, hm0, weakCompWays, h2m, Nat.choose_one_right]
    change Nat.choose 4 2 * posCompWays m 2 * weakCompWays 2 m ≤
      ∑ i ∈ Finset.range (4 + 1), Nat.choose 4 i * posCompWays m i * weakCompWays (4 - i) m at hterm
    rw [hval] at hterm
    exact hterm
  have hl_le : l ≤ 2 * m + 2 := by omega
  have hquad : (2 * m + 2) ^ 2 < 6 * (m - 1) * (m + 1) := by
    have hexp1 : (2 * m + 2) ^ 2 = 4 * m ^ 2 + 8 * m + 4 := by ring
    have hexp2 : 6 * (m - 1) * (m + 1) + 6 = 6 * m ^ 2 := by
      have hm1 : 1 ≤ m := by omega
      zify [hm1]
      ring
    nlinarith
  have hlsq : l ^ 2 ≤ (2 * m + 2) ^ 2 := Nat.pow_le_pow_left hl_le 2
  omega

/-- For every `l ≥ 3`, `nu l 2 = 3` (`check/check.md` §1, used unconditionally for span `k = 5`). -/
theorem nu_two {l : ℕ} (hl : 3 ≤ l) : nu l 2 = 3 := by
  by_cases hl12 : l ≤ 12
  · interval_cases l <;> exact eq_nu_of_checkNuEq (by decide) (by decide) (by decide)
  · have hle3 : 3 ≤ nu l 2 :=
      (le_nu_iff (by omega)).mpr (max_le (ballCount_three_le_sq hl 0) (ballCount_three_le_sq hl 1))
    have hlt4 : ¬ (4 ≤ nu l 2) := by
      rw [le_nu_iff (by omega)]
      have hgt := sq_lt_ballCount_four_zero (l := l) (by omega)
      have : ballCount l 4 0 ≤ beta l 4 := le_max_left _ _
      omega
    omega

def checkNuList (l : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, v :: vs => checkNuEq l j v && checkNuList l (j + 1) vs

theorem map_nu_eq_of_checkNuList {l : ℕ} (hl : 2 ≤ l) (hl256 : l ≤ 256) :
    ∀ (j : ℕ) (vs : List ℕ), checkNuList l j vs = true →
      (List.range vs.length).map (fun i => nu l (j + i)) = vs
  | _, [], _ => rfl
  | j, v :: vs, h => by
    unfold checkNuList at h
    rw [Bool.and_eq_true] at h
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simpa using eq_nu_of_checkNuEq hl hl256 h.1
    · refine Eq.trans ?_ (map_nu_eq_of_checkNuList hl hl256 (j + 1) vs h.2)
      refine List.map_congr_left (fun i _ => ?_)
      dsimp only [Function.comp]
      have : j + (i + 1) = j + 1 + i := by omega
      rw [this]

private theorem checkNuTables_small_true :
    (checkNuList 4  0 [1, 2, 3, 5, 8, 12, 20, 32, 51, 80, 128] &&
     checkNuList 5  0 [1, 2, 3, 4, 7, 10, 16, 24, 35, 53, 79] &&
     checkNuList 7  0 [1, 2, 3, 4, 6, 9, 12, 17, 24, 34, 46] &&
     checkNuList 11 0 [1, 2, 3, 4, 6, 8, 10, 13, 17, 22, 28] &&
     checkNuList 13 0 [1, 2, 3, 4, 6, 7, 10, 13, 16, 20, 25]) = true := by
  decide

private theorem checkNuTables_109a_true :
    checkNuList 109 0 [1, 2, 3, 4, 5, 6] = true := by
  decide

private theorem checkNuTables_109b_true :
    checkNuList 109 6 [8, 9, 11] = true := by
  decide

private theorem checkNuTables_109c_true :
    checkNuList 109 9 [12, 14] = true := by
  decide

private theorem checkNuList_append {l : ℕ} :
    ∀ (j : ℕ) (xs ys : List ℕ),
      checkNuList l j xs = true →
      checkNuList l (j + xs.length) ys = true →
      checkNuList l j (xs ++ ys) = true
  | _, [], _, _, hy => by simpa using hy
  | j, x :: xs, ys, hx, hy => by
    rw [List.cons_append]
    unfold checkNuList at hx ⊢
    rw [Bool.and_eq_true] at hx ⊢
    refine ⟨hx.1, checkNuList_append (j + 1) xs ys hx.2 ?_⟩
    have : j + 1 + xs.length = j + (x :: xs).length := by simp; omega
    rwa [this]

/-- Pure-kernel verification of the complete `nu_l(0..10)` table in the companion paper
(`l ∈ {4, 5, 7, 11, 13, 109}`). -/
theorem nu_table_verified :
    (List.range 11).map (nu 4)   = [1, 2, 3, 5, 8, 12, 20, 32, 51, 80, 128] ∧
    (List.range 11).map (nu 5)   = [1, 2, 3, 4, 7, 10, 16, 24, 35, 53, 79] ∧
    (List.range 11).map (nu 7)   = [1, 2, 3, 4, 6, 9, 12, 17, 24, 34, 46] ∧
    (List.range 11).map (nu 11)  = [1, 2, 3, 4, 6, 8, 10, 13, 17, 22, 28] ∧
    (List.range 11).map (nu 13)  = [1, 2, 3, 4, 6, 7, 10, 13, 16, 20, 25] ∧
    (List.range 11).map (nu 109) = [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14] := by
  have hs := checkNuTables_small_true
  simp only [Bool.and_eq_true] at hs
  rcases hs with ⟨⟨⟨⟨h4, h5⟩, h7⟩, h11⟩, h13⟩
  have h109_ab : checkNuList 109 0 [1, 2, 3, 4, 5, 6, 8, 9, 11] = true :=
    checkNuList_append 0 [1, 2, 3, 4, 5, 6] [8, 9, 11]
      checkNuTables_109a_true checkNuTables_109b_true
  have h109 : checkNuList 109 0 [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14] = true :=
    checkNuList_append 0 [1, 2, 3, 4, 5, 6, 8, 9, 11] [12, 14]
      h109_ab checkNuTables_109c_true
  exact ⟨by simpa using map_nu_eq_of_checkNuList (by decide) (by decide) 0 _ h4,
         by simpa using map_nu_eq_of_checkNuList (by decide) (by decide) 0 _ h5,
         by simpa using map_nu_eq_of_checkNuList (by decide) (by decide) 0 _ h7,
         by simpa using map_nu_eq_of_checkNuList (by decide) (by decide) 0 _ h11,
         by simpa using map_nu_eq_of_checkNuList (by decide) (by decide) 0 _ h13,
         by simpa using map_nu_eq_of_checkNuList (by decide) (by decide) 0 _ h109⟩

end ConsecutiveComposites


