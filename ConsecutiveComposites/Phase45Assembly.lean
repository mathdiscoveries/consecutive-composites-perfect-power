module

public import ConsecutiveComposites.Track6ACertDischarge
public import ConsecutiveComposites.SmallRangeAndExponentBound
public import ConsecutiveComposites.Step4PrimeGapChain
public import ConsecutiveComposites.TailAndAnalyticBounds

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Max-Lean v3 Assembly: Dismantling `Phase45BaseHyp` into Atomic External Inputs

Replaces the coarse 5-hypothesis bundle `Phase45BaseHyp` with pure-kernel Lean 4 proofs
(`0 sorry`, `0 native_decide`, standard 3 axioms only) parameterized **solely** by:
1. `AtomicLiteratureHyp`: the 7 atomic published theorems not yet in Mathlib
   (Erdős–Selfridge 1975 Thm 1, Bennett 2004 Thm 1.2, Saradha–Shorey one-omitted & 2008 Cor 2,
   Dusart 2010 Prop 6.8 & Thm 6.9, Montgomery–Vaughan 1973 explicit Brun–Titchmarsh);
2. `IrreducibleComputeCertHyp`: ONLY the 5 genuinely compute-scale Phase-5 certificates
   (`exact.c` `6 ≤ k ≤ 23`, `geom.c` `24 ≤ k ≤ 54`, `count_bound.py` `55 ≤ k ≤ 99,999`,
   `size_bound.py` `l = 4` on `2185 ≤ k ≤ 99,999`, and `size_bound.py` odd `l ≥ 5` on `319 ≤ k ≤ 99,999`).

Everything else is now **100% pure-kernel Lean 4**:
- **All of `(H1)`** (Steps 1–6: smoothness, 35-prime chain `< 11.4M`, doubled-prime trap,
  Erdős deletion bound, `k ≤ 199` via 1,052-prime chain `< 3.8M`, Step 5 `b ≤ 2102`,
  Step 6 full exhaustion `b ≤ 2102`) — **ZERO external compute certificates**!
- **All of `eq:nosmall` (`k ≤ 5`) and `(H5)` (span 4 fourth power)** — **ZERO external compute certificates**!
- **All of `(H4)` exponent bound (`q ≤ 109`) & lower span bound (`k ≥ 9`)** — **ZERO external compute certificates**!
- **All of Tail Theorem (`k ≥ 100,000`)** (`tail.py` + `j = 6` budget eliminated completely)!
- **Soundness proofs for the Phase-5 certificates** (`cubeExact_sound`, `cubeGeom_sound`,
  `inner_primes_le_sieve`, `cubeCount_excludes_sound`, `sizeBound_excludes_sound`).
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Atomic External Literature Hypotheses (7 Published Theorems Not Yet in Mathlib) -/

/-- The 7 atomic published theorems from the analytic/Diophantine number theory literature
cited in Section 3.4 of the companion paper, with zero original proof glue bundled inside. -/
structure AtomicLiteratureHyp : Prop where
  /-- **Erdős–Selfridge (1975), Theorem 1**: no product of `k ≥ 2` consecutive positive integers
  is a perfect `l`-th power for any `l ≥ 2`. -/
  erdos_selfridge_1975 :
    ∀ a k l : ℕ, 1 ≤ a → 2 ≤ k → 2 ≤ l →
      ¬ IsPerfectPower l (∏ x ∈ Finset.Icc a (a + k - 1), x)
  /-- **Bennett (2004), Theorem 1.2** (case `A = 1, B = 2^c`, `1 ≤ c < l`, `l ≥ 3`):
  the only positive integer solution to `|x^l - 2^c * y^l| = 1` with `l ≥ 3, 1 ≤ c < l`
  is `c = 1, x = 1, y = 1`. -/
  bennett_2004_thm1_2 :
    ∀ l c x y : ℕ, 3 ≤ l → 1 ≤ c → c < l → 1 ≤ x → 1 ≤ y →
      (x ^ l + 1 = 2 ^ c * y ^ l ∨ 2 ^ c * y ^ l + 1 = x ^ l) →
      c = 1 ∧ x = 1 ∧ y = 1
  /-- **Saradha–Shorey (2001, 2003, 2008 p. 650)** (one omitted term, `k ≥ 4`):
  the only perfect powers (`l ≥ 2`) equal to the product of `k - 1` out of `k ≥ 4` consecutive
  positive integers are `6!/5 = 144`, `10!/7 = 518400`, and `4!/3 = 8`. -/
  saradha_shorey_one_omitted :
    ∀ a k d l : ℕ, 1 ≤ a → 4 ≤ k → a < d → d < a + k - 1 → 2 ≤ l →
      IsPerfectPower l (∏ x ∈ (Finset.Icc a (a + k - 1)).erase d, x) →
      (∏ x ∈ (Finset.Icc a (a + k - 1)).erase d, x) = 144 ∨
      (∏ x ∈ (Finset.Icc a (a + k - 1)).erase d, x) = 518400 ∨
      (∏ x ∈ (Finset.Icc a (a + k - 1)).erase d, x) = 8
  /-- **Saradha–Shorey (2008), Corollary 2** (two omitted terms, `k ≥ 4`, prime `q ≥ 3`):
  a product of `k - 2` out of `k ≥ 4` consecutive positive integers is a perfect `q`-th power
  for prime `q ≥ 3` only when `q = 3`. -/
  saradha_shorey_2008_cor2 :
    ∀ a k d1 d2 q : ℕ, 1 ≤ a → 4 ≤ k → a < d1 → d1 < d2 → d2 < a + k - 1 →
      Nat.Prime q → 3 ≤ q →
      IsPerfectPower q (∏ x ∈ ((Finset.Icc a (a + k - 1)).erase d1).erase d2, x) →
      q = 3
  /-- **Dusart (2010), Proposition 6.8** (on the explicitly treated range `x ≥ 3,800,000`):
  there is a prime `p` in `(x, x * (1 + 1 / (25 * log^2 x))]`. -/
  dusart_2010_prop6_8 :
    ∀ x : ℝ, 3800000 ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧
        (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))
  /-- **Dusart (2010), Theorem 6.9** (for `k ≥ 200`):
  `π(k) ≤ (k / log k) * (1 + 1.2762 / log k)`. -/
  dusart_2010_thm6_9 :
    ∀ k : ℕ, 200 ≤ k →
      ((primesBelowFinset (k + 1)).card : ℝ) ≤
        ((k : ℝ) / Real.log k) * (1 + 1.2762 / Real.log k)
  /-- **Montgomery–Vaughan (1973)** (explicit Brun–Titchmarsh, `x, y ≥ 2`):
  `π(x + y) - π(x) ≤ 2 * y / log y`. -/
  montgomery_vaughan_1973 :
    ∀ x y : ℕ, 2 ≤ x → 2 ≤ y →
      (((Finset.Icc (x + 1) (x + y)).filter Nat.Prime).card : ℝ) ≤
        2 * (y : ℝ) / Real.log y

/-! ## 2. Pure-Kernel Proof of `eq:nosmall` (`k ≤ 5, l ≥ 3`) & `(H5)` (Zero Compute Certs!) -/

private theorem coprime_mul_isPerfectPower {l u v : ℕ} (hl : 1 ≤ l) (hcop : Nat.Coprime u v)
    (hpow : IsPerfectPower l (u * v)) :
    IsPerfectPower l u ∧ IsPerfectPower l v := by
  by_cases hu0 : u = 0
  · subst hu0; exact ⟨⟨0, by simp [zero_pow (by omega : l ≠ 0)]⟩, by
      have hv1 : v = 1 := by simpa using hcop
      subst hv1; exact ⟨1, one_pow l⟩⟩
  by_cases hv0 : v = 0
  · subst hv0; exact ⟨by
      have hu1 : u = 1 := by simpa using hcop
      subst hu1; exact ⟨1, one_pow l⟩,
      ⟨0, by simp [zero_pow (by omega : l ≠ 0)]⟩⟩
  rcases hpow with ⟨m, hm⟩
  have hfac_dvd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → Nat.Coprime x y → x * y = m ^ l →
      IsPerfectPower l x := by
    intro x y hx0 hy0 hxy hmul
    refine ⟨∏ p ∈ x.primeFactors, p ^ (x.factorization p / l), ?_⟩
    rw [← Finset.prod_pow]
    refine Nat.eq_of_factorization_eq
      (Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero))
      hx0 (fun q => ?_)
    rw [Nat.factorization_prod (fun p hp =>
      pow_ne_zero _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)),
      Finsupp.finsetSum_apply]
    by_cases hq : q ∈ x.primeFactors
    · rw [Finset.sum_eq_single q]
      · have hqp := Nat.prime_of_mem_primeFactors hq
        rw [← pow_mul, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hqp.factorization_self, mul_one]
        have hqy : ¬ q ∣ y := fun hdy =>
          hqp.not_dvd_one (hxy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hdy)
        have hfac_eq := congr_arg (fun n => n.factorization q) hmul
        rw [Nat.factorization_mul hx0 hy0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hqy, add_zero,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac_eq
        have hdvd : l ∣ x.factorization q := ⟨m.factorization q, hfac_eq⟩
        exact Nat.div_mul_cancel hdvd
      · intro p hp hne
        rw [← pow_mul, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (Nat.prime_of_mem_primeFactors hp).factorization,
          Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
      · intro h; exact absurd hq h
    · rw [Finset.sum_eq_zero]
      · symm
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hq
      · intro p hp
        have hne : p ≠ q := fun h => hq (h ▸ hp)
        rw [← pow_mul, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (Nat.prime_of_mem_primeFactors hp).factorization,
          Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
  exact ⟨hfac_dvd u v hu0 hv0 hcop hm.symm,
    hfac_dvd v u hv0 hu0 hcop.symm (by rw [mul_comm]; exact hm.symm)⟩

private theorem pow_succ_ge_add_three {l x : ℕ} (hl : 3 ≤ l) (hx : 1 ≤ x) :
    x ^ l + 3 ≤ (x + 1) ^ l := by
  have hmul : (x + 1) ^ 3 = x ^ 3 + 3 * x ^ 2 + 3 * x + 1 := by ring
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  induction l with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m = 2
    · subst hm3; change x ^ 3 + 3 ≤ (x + 1) ^ 3; nlinarith [hmul, hx2]
    · have hm_ge3 : 3 ≤ m := by omega
      have h1 := ih hm_ge3
      have h2 : (x + 1) ^ (m + 1) = (x + 1) ^ m * (x + 1) := pow_succ (x + 1) m
      have h3 : x ^ (m + 1) = x ^ m * x := pow_succ x m
      nlinarith [pow_pos (by omega : 0 < x) m]

private theorem no_pow_diff_two {l x y : ℕ} (hl : 3 ≤ l) (hx : 1 ≤ x)
    (hdiff : x ^ l + 2 = y ^ l) : False := by
  have hxy : x < y := by
    by_contra hle
    have : y ^ l ≤ x ^ l := Nat.pow_le_pow_left (by omega) l
    omega
  have hx1_le : (x + 1) ^ l ≤ y ^ l := Nat.pow_le_pow_left (by omega) l
  have hgap : x ^ l + 3 ≤ (x + 1) ^ l := pow_succ_ge_add_three hl hx
  omega

/-- Helper: if `2 ^ s * even = z ^ l` (`1 ≤ s < l`, `even ≥ 1` even, `l ≥ 3`), write
`even = 2 ^ c * w ^ l` with `1 ≤ c < l` and `w ≥ 1` (using `c = (l - s) % l` or `v_2(even) % l`). -/
private theorem decomp_two_pow_mul_perfect {l s n : ℕ} (hl : 3 ≤ l) (hs1 : 1 ≤ s) (hsl : s < l)
    (hn : 1 ≤ n) (heven : 2 ∣ n) (hpow : IsPerfectPower l (2 ^ s * n)) :
    ∃ c w : ℕ, 1 ≤ c ∧ c < l ∧ 1 ≤ w ∧ n = 2 ^ c * w ^ l := by
  rcases hpow with ⟨z, hz⟩
  have hn0 : n ≠ 0 := by omega
  have h2ne0 : 2 ^ s * n ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hn0
  have hv2 := congr_arg (fun m => m.factorization 2) hz
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (pow_ne_zero _ (by decide)) hn0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization_self, mul_one] at hv2
  let e := n.factorization 2
  let c := e % l
  let q := e / l
  have he_eq : e = l * q + c := (Nat.div_add_mod e l).symm
  have hc_lt : c < l := Nat.mod_lt e (by omega)
  have hc_ne0 : c ≠ 0 := by
    intro hc0
    have hl_dvd_e : l ∣ e := Nat.dvd_of_mod_eq_zero hc0
    have hl_dvd_se : l ∣ s + e := ⟨z.factorization 2, hv2.symm⟩
    have hl_dvd_s : l ∣ s := (Nat.dvd_add_left hl_dvd_e).mp hl_dvd_se
    have := Nat.le_of_dvd (by omega) hl_dvd_s
    omega
  -- Split n = 2 ^ e * oddPart
  have hord_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  let m := n / 2 ^ e
  have hn_eq : n = 2 ^ e * m := (Nat.mul_div_cancel' hord_dvd).symm
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hord_dvd) (pow_pos (by decide) _)
  have hm_odd : ¬ 2 ∣ m := by
    intro h2m
    have hpow1 : 2 ^ (e + 1) ∣ n := by
      rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ e) h2m
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow1
    omega
  have hcop : Nat.Coprime (2 ^ (s + e)) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd).pow_left _
  have hprod_pow : IsPerfectPower l (2 ^ (s + e) * m) := by
    refine ⟨z, ?_⟩
    rw [hz, hn_eq, ← mul_assoc, ← pow_add]
  have ⟨_, ⟨u, hu⟩⟩ := coprime_mul_isPerfectPower (by omega) hcop hprod_pow
  have hu_pos : 1 ≤ u := by
    by_contra hu0; have : u = 0 := by omega
    rw [this, zero_pow (by omega)] at hu; omega
  refine ⟨c, 2 ^ q * u, by omega, hc_lt, Nat.mul_pos (pow_pos (by decide) _) hu_pos, ?_⟩
  rw [hn_eq, ← hu, he_eq, mul_pow, ← pow_mul, mul_comm q l, ← mul_assoc, ← pow_add, add_comm c (l * q)]

/-- Helper: in any interval `[a, a + k - 1]` (`a ≥ 4`), at most `k / 2` interior elements are prime
(since every prime `≥ 5` is odd). -/
private theorem inner_primes_card_le_half {a k : ℕ} (ha : 4 ≤ a) (hk : 2 ≤ k) :
    ((Finset.Icc (a + 1) (a + k - 2)).filter Nat.Prime).card ≤ (k - 1) / 2 := by
  have hsub : (Finset.Icc (a + 1) (a + k - 2)).filter Nat.Prime ⊆
      (Finset.Icc (a + 1) (a + k - 2)).filter (fun x => x % 2 = 1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hprime⟩
    rw [Finset.mem_Icc] at hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hI, ?_⟩
    have hne2 : p ≠ 2 := by omega
    rcases hprime.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hne2
    · exact hodd
  refine le_trans (Finset.card_le_card hsub) ?_
  have hcard : ((Finset.Icc (a + 1) (a + k - 2)).filter (fun x => x % 2 = 1)).card ≤
      ((a + k - 2) - a + 1) / 2 := by
    let S := (Finset.Icc (a + 1) (a + k - 2)).filter (fun x => x % 2 = 1)
    by_cases hne : S.Nonempty
    · let x0 := S.min' hne
      have hx0_mem := Finset.min'_mem S hne
      have hx0_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hx0_mem).1
      have hx0_odd := (Finset.mem_filter.mp hx0_mem).2
      have hmaps : S.image (fun x => (x - x0) / 2) ⊆ Finset.range (((a + k - 2) - a + 1) / 2) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
        have hx_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
        have hx_ge := Finset.min'_le S x hx
        rw [Finset.mem_range]; omega
      have hinj : Set.InjOn (fun x => (x - x0) / 2) (S : Set ℕ) := by
        intro x hx y hy heq
        dsimp only at heq
        have hx_odd := (Finset.mem_filter.mp hx).2
        have hy_odd := (Finset.mem_filter.mp hy).2
        have hx_ge := Finset.min'_le S x hx
        have hy_ge := Finset.min'_le S y hy
        omega
      calc
        S.card = (S.image (fun x => (x - x0) / 2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (((a + k - 2) - a + 1) / 2)).card := Finset.card_le_card hmaps
        _ = ((a + k - 2) - a + 1) / 2 := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change S.card ≤ _
      rw [hne]; exact Nat.zero_le _
  omega

/-- **Equation `(eq:nosmall)` in Pure-Kernel Lean 4 (`no_composite_power_span_le_5`)**:
No composite block `(a, b)` of span `k = b - a + 1 ≤ 5` has a perfect `l`-th power product for
any `l ≥ 3` — proved from ONLY `AtomicLiteratureHyp` (ZERO external compute certificates!). -/
theorem no_composite_power_span_le_5 (hLit : AtomicLiteratureHyp) {a b l : ℕ}
    (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) (hk5 : b - a + 1 ≤ 5) :
    ¬ IsPerfectPower l (compositeProd a b) := by
  intro hpow
  have ha4 : 4 ≤ a := hblk.1.four_le
  have hab : a < b := hblk.2.2
  let k := b - a + 1
  have hk2 : 2 ≤ k := by omega
  have hb_eq : b = a + k - 1 := by omega
  let T := (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime
  have hprod_eq : compositeProd a b = ∏ x ∈ Finset.Icc a b \ T, x := by
    unfold compositeProd
    congr 1
    ext x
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
  -- Case D = 0: Erdős–Selfridge 1975
  by_cases hT0 : T.card = 0
  · rw [Finset.card_eq_zero] at hT0
    rw [hT0, Finset.sdiff_empty, hb_eq] at hpow
    exact hLit.erdos_selfridge_1975 a k l (by omega) hk2 (by omega) hpow
  -- Case k = 2: already unconditional in Lean
  by_cases hk_eq2 : k = 2
  · have hb2 : b = a + 1 := by omega
    subst hb2
    rw [← hprod_eq] at hpow
    exact no_composite_power_span_2 (by omega) hblk hpow
  -- Case D = 1: split k = 3 (Bennett Thm 1.2) vs k ∈ {4, 5} (Saradha–Shorey one omitted)
  by_cases hT1 : T.card = 1
  · rcases Finset.card_eq_one.mp hT1 with ⟨d, hd_eq⟩
    have hd_mem : d ∈ T := hd_eq ▸ Finset.mem_singleton_self d
    have hd_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1
    have hd_prime := (Finset.mem_filter.mp hd_mem).2
    rw [hd_eq, Finset.sdiff_singleton_eq_erase] at hpow
    by_cases hk_eq3 : k = 3
    · -- k = 3, D = 1: d = a + 1 is prime ≥ 5 (odd), so a = 2u is even and a*(a+2) = 4*u*(u+1)
      have hb3 : b = a + 2 := by omega
      have hd3 : d = a + 1 := by omega
      have hset : (Finset.Icc a b).erase d = {a, a + 2} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hset, Finset.prod_pair (by omega : a ≠ a + 2)] at hpow
      have ha_even : 2 ∣ a := by
        rcases hd_prime.eq_two_or_odd with h2 | hodd
        · omega
        · omega
      rcases ha_even with ⟨u, rfl⟩
      have hu2 : 2 ≤ u := by omega
      have h4prod : 2 * u * (2 * u + 2) = 4 * u * (u + 1) := by ring
      rw [h4prod] at hpow
      have hcop_u : Nat.Coprime u (u + 1) := by simp
      by_cases hu_odd : u % 2 = 1
      · have hcop1 : Nat.Coprime u (4 * (u + 1)) := by
          have h2u : Nat.Coprime u 4 := by
            have : Nat.Coprime u 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
            exact show Nat.Coprime u (2 ^ 2) from this.pow_right 2
          exact h2u.mul_right hcop_u
        have hpow' : IsPerfectPower l (u * (4 * (u + 1))) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hpow
        have ⟨⟨x, hx⟩, h4u1⟩ := coprime_mul_isPerfectPower (by omega) hcop1 hpow'
        have hx1 : 1 ≤ x := by
          by_contra h0
          have hx0 : x = 0 := by omega
          rw [hx0, zero_pow (by omega)] at hx; omega
        have h4eq : 4 * (u + 1) = 2 ^ 2 * (u + 1) := by ring
        rw [h4eq] at h4u1
        obtain ⟨c, w, hc1, hcl, hw1, hu1_eq⟩ :=
          decomp_two_pow_mul_perfect hl (by decide : 1 ≤ 2) (by omega) (by omega) ⟨(u + 1) / 2, by omega⟩ h4u1
        have hben := hLit.bennett_2004_thm1_2 l c x w hl hc1 hcl hx1 hw1
          (Or.inl (by omega))
        rcases hben with ⟨rfl, rfl, rfl⟩
        omega
      · have hu_even : 2 ∣ u := by omega
        have hcop1 : Nat.Coprime (u + 1) (4 * u) := by
          have h2u1 : Nat.Coprime (u + 1) 4 := by
            have : Nat.Coprime (u + 1) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
            exact show Nat.Coprime (u + 1) (2 ^ 2) from this.pow_right 2
          exact h2u1.mul_right hcop_u.symm
        have hpow' : IsPerfectPower l ((u + 1) * (4 * u)) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hpow
        have ⟨⟨x, hx⟩, h4u⟩ := coprime_mul_isPerfectPower (by omega) hcop1 hpow'
        have hx1 : 1 ≤ x := by
          by_contra h0
          have hx0 : x = 0 := by omega
          rw [hx0, zero_pow (by omega)] at hx; omega
        have h4eq : 4 * u = 2 ^ 2 * u := by ring
        rw [h4eq] at h4u
        obtain ⟨c, w, hc1, hcl, hw1, hu_eq⟩ :=
          decomp_two_pow_mul_perfect hl (by decide : 1 ≤ 2) (by omega) (by omega) hu_even h4u
        have hben := hLit.bennett_2004_thm1_2 l c x w hl hc1 hcl hx1 hw1
          (Or.inr (by omega))
        rcases hben with ⟨rfl, rfl, rfl⟩
        omega
    · -- k ∈ {4, 5}, D = 1: Saradha–Shorey one omitted term -> product ∈ {144, 518400, 8}
      have hk4 : 4 ≤ k := by omega
      rw [hb_eq] at hpow
      have hss := hLit.saradha_shorey_one_omitted a k d l (by omega) hk4 (by omega) (by omega) (by omega) hpow
      -- Neither 144 = 12^2 nor 518400 = 720^2 is an l-th power for l ≥ 3, and product ≥ 4*5*6 = 120 > 8
      rcases hss with h144 | h518400 | h8
      · rw [h144] at hpow
        apply not_isPerfectPower_of_prime_pow_not_dvd (p := 3) Nat.prime_three (by decide) _ hpow
        intro hdvd
        have h27 : (27 : ℕ) ∣ 144 := dvd_trans (Nat.pow_dvd_pow 3 hl) hdvd
        exact (by decide : ¬ (27 : ℕ) ∣ 144) h27
      · rw [h518400] at hpow
        apply not_isPerfectPower_of_prime_pow_not_dvd (p := 5) (by decide) (by decide) _ hpow
        intro hdvd
        have h125 : (125 : ℕ) ∣ 518400 := dvd_trans (Nat.pow_dvd_pow 5 hl) hdvd
        exact (by decide : ¬ (125 : ℕ) ∣ 518400) h125
      · -- Product has at least 3 factors ≥ 4, so product ≥ 4^3 = 64 > 8!
        have hge : 4 ^ ((Finset.Icc a (a + k - 1)).erase d).card ≤
            ∏ x ∈ (Finset.Icc a (a + k - 1)).erase d, x := by
          calc
            4 ^ ((Finset.Icc a (a + k - 1)).erase d).card =
                ∏ _x ∈ (Finset.Icc a (a + k - 1)).erase d, 4 := by rw [Finset.prod_const]
            _ ≤ ∏ x ∈ (Finset.Icc a (a + k - 1)).erase d, x :=
                Finset.prod_le_prod (fun x hx => by
                  have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx)).1; omega)
        have hcard3 : 3 ≤ ((Finset.Icc a (a + k - 1)).erase d).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]
          omega
        have h64 : 4 ^ 3 ≤ 4 ^ ((Finset.Icc a (a + k - 1)).erase d).card :=
          Nat.pow_le_pow_right (by decide) hcard3
        omega
  -- Remaining case: T.card ≥ 2, which forces k = 5 and T = {a + 1, a + 3}
  have hT_le : T.card ≤ (k - 1) / 2 := by
    simpa [T, show a + k - 2 = b - 1 by omega] using inner_primes_card_le_half ha4 hk2
  have hk_eq5 : k = 5 := by omega
  have hb5 : b = a + 4 := by omega
  have hT_eq2 : T.card = 2 := by omega
  have ha_even : 2 ∣ a := by
    by_contra hodd
    -- If a is odd, then a+1 and a+3 are even ≥ 6 (not prime), leaving only a+2 in T
    have hsub1 : T ⊆ {a + 2} := by
      intro p hp
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hpr := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_singleton]
      rcases hpr.eq_two_or_odd with rfl | hpo <;> omega
    have := Finset.card_le_card hsub1
    simp at this; omega
  have hT_set : T = {a + 1, a + 3} := by
    have hsub : T ⊆ {a + 1, a + 3} := by
      intro p hp
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hpr := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hpr.eq_two_or_odd with rfl | hpo <;> omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (by omega), hT_eq2])
  have hset5 : Finset.Icc a b \ T = {a, a + 2, a + 4} := by
    ext x; rw [hT_set]
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hset5] at hpow
  have hprod5 : ∏ x ∈ ({a, a + 2, a + 4} : Finset ℕ), x = a * (a + 2) * (a + 4) := by
    rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_pair (by omega)]; ring
  rw [hprod5] at hpow
  rcases ha_even with ⟨i, rfl⟩
  have hi2 : 2 ≤ i := by omega
  have h8prod : 2 * i * (2 * i + 2) * (2 * i + 4) = 8 * i * (i + 1) * (i + 2) := by ring
  rw [h8prod] at hpow
  by_cases hi_odd : i % 2 = 1
  · -- i is odd -> i and i + 2 are each coprime to the rest, so both are l-th powers differing by 2!
    have hcop_i : Nat.Coprime i (8 * (i + 1) * (i + 2)) := by
      have c2 : Nat.Coprime i 8 :=
        show Nat.Coprime i (2 ^ 3) from (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right 3
      have c1 : Nat.Coprime i (i + 1) := by simp
      have c3 : Nat.Coprime i (i + 2) :=
        Nat.coprime_self_add_right.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      exact (c2.mul_right c1).mul_right c3
    have hcop_i2 : Nat.Coprime (i + 2) (8 * i * (i + 1)) := by
      have c2 : Nat.Coprime (i + 2) 8 :=
        show Nat.Coprime (i + 2) (2 ^ 3) from (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right 3
      have c1 : Nat.Coprime (i + 2) i :=
        (Nat.coprime_self_add_right.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).symm
      have c3 : Nat.Coprime (i + 2) (i + 1) := by
        rw [show i + 2 = (i + 1) + 1 by omega]; simp
      exact (c2.mul_right c1).mul_right c3
    have hpow1 : IsPerfectPower l (i * (8 * (i + 1) * (i + 2))) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hpow
    have hpow2 : IsPerfectPower l ((i + 2) * (8 * i * (i + 1))) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hpow
    have ⟨⟨x, hx⟩, _⟩ := coprime_mul_isPerfectPower (by omega) hcop_i hpow1
    have ⟨⟨y, hy⟩, _⟩ := coprime_mul_isPerfectPower (by omega) hcop_i2 hpow2
    have hx1 : 1 ≤ x := by
      by_contra h0
      have hx0 : x = 0 := by omega
      rw [hx0, zero_pow (by omega)] at hx; omega
    exact no_pow_diff_two hl hx1 (show x ^ l + 2 = y ^ l by rw [hx, hy])
  · -- i = 2r even -> (2r + 1) is an l-th power AND 32 * r * (r + 1) is an l-th power -> Bennett Thm 1.2!
    have hi_even : 2 ∣ i := by omega
    rcases hi_even with ⟨r, rfl⟩
    have hr1 : 1 ≤ r := by omega
    have h32prod : 8 * (2 * r) * (2 * r + 1) * (2 * r + 2) = (2 * r + 1) * (32 * r * (r + 1)) := by ring
    rw [h32prod] at hpow
    have hcop_2r1 : Nat.Coprime (2 * r + 1) (32 * r * (r + 1)) := by
      have c2 : Nat.Coprime (2 * r + 1) 32 :=
        show Nat.Coprime (2 * r + 1) (2 ^ 5) from
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right 5
      have cr : Nat.Coprime (2 * r + 1) r := by
        rw [Nat.coprime_comm, add_comm, Nat.coprime_add_mul_right_right]; simp
      have cr1 : Nat.Coprime (2 * r + 1) (r + 1) := by
        have : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd : Nat.gcd (2 * r + 1) (r + 1) ∣ 1 := by
          have h1 := Nat.gcd_dvd_left (2 * r + 1) (r + 1)
          have h2 := dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * r + 1) (r + 1)) 2
          rw [this] at h2
          exact (Nat.dvd_add_right h1).mp h2
        exact Nat.dvd_one.mp hd
      exact (c2.mul_right cr).mul_right cr1
    have ⟨h2r1_pow, h32_pow⟩ := coprime_mul_isPerfectPower (by omega) hcop_2r1 hpow
    have hcop_r : Nat.Coprime r (r + 1) := by simp
    have hsolve_r1 : r = 1 → False := by
      rintro rfl
      rcases h2r1_pow with ⟨m, hm⟩
      have hm2 : 2 ≤ m := by
        by_contra hlt
        interval_cases m
        · rw [zero_pow (by omega)] at hm; omega
        · rw [one_pow] at hm; omega
      have h8 : 2 ^ 3 ≤ m ^ l := le_trans (Nat.pow_le_pow_right (by decide) hl) (Nat.pow_le_pow_left hm2 l)
      omega
    have hstep_even : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u % 2 = 1 → 2 ∣ v →
        (u + 1 = v ∨ v + 1 = u) → IsPerfectPower l (32 * u * v) → u = 1 ∧ v = 2 := by
      intro u v hu1 hv1 hu_odd hv_even hdiff h32uv
      have hcop_uv : Nat.Coprime u v := by
        rcases hdiff with h | h
        · rw [← h]; simp
        · rw [← h, Nat.coprime_comm]; simp
      have hcop_u32v : Nat.Coprime u (32 * v) := by
        have c2 : Nat.Coprime u 32 :=
          show Nat.Coprime u (2 ^ 5) from (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right 5
        exact c2.mul_right hcop_uv
      have h32uv' : IsPerfectPower l (u * (32 * v)) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using h32uv
      have ⟨⟨x, hx⟩, h32v⟩ := coprime_mul_isPerfectPower (by omega) hcop_u32v h32uv'
      have hx1 : 1 ≤ x := by
        by_contra h0
        have hx0 : x = 0 := by omega
        rw [hx0, zero_pow (by omega)] at hx; omega
      let e := v.factorization 2
      have hv0 : v ≠ 0 := by omega
      have hord := Nat.ordProj_dvd v 2
      let m := v / 2 ^ e
      have hv_eq : v = 2 ^ e * m := (Nat.mul_div_cancel' hord).symm
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hord) (pow_pos (by decide) _)
      have hm_odd : ¬ 2 ∣ m := by
        intro h2m
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hv0).mp
          (by rw [hv_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ e) h2m)
        omega
      have hcop_2m : Nat.Coprime (2 ^ (5 + e)) m :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd).pow_left _
      have hprod_2m : IsPerfectPower l (2 ^ (5 + e) * m) := by
        have : 32 * v = 2 ^ (5 + e) * m := by rw [hv_eq, pow_add]; ring
        rwa [← this]
      have ⟨_, ⟨w0, hw0⟩⟩ := coprime_mul_isPerfectPower (by omega) hcop_2m hprod_2m
      have hw0_pos : 1 ≤ w0 := by
        by_contra h0
        have hw0' : w0 = 0 := by omega
        rw [hw0', zero_pow (by omega)] at hw0; omega
      let c := e % l
      let q := e / l
      have he_eq : e = l * q + c := (Nat.div_add_mod e l).symm
      have hc_lt : c < l := Nat.mod_lt e (by omega)
      have hv_decomp : v = 2 ^ c * (2 ^ q * w0) ^ l := by
        rw [hv_eq, ← hw0, he_eq, mul_pow, ← pow_mul, mul_comm q l, ← mul_assoc, ← pow_add, add_comm c (l * q)]
      by_cases hc0 : c = 0
      · rw [hc0, pow_zero, one_mul] at hv_decomp
        have hw_pos : 1 ≤ 2 ^ q * w0 := Nat.mul_pos (pow_pos (by decide) _) hw0_pos
        exfalso
        rcases hdiff with h | h
        · have hlt : x < 2 ^ q * w0 := by
            by_contra hle; have := Nat.pow_le_pow_left (by omega : 2 ^ q * w0 ≤ x) l; omega
          have hgap := pow_succ_ge_add_three hl hx1
          have := Nat.pow_le_pow_left (by omega : x + 1 ≤ 2 ^ q * w0) l
          omega
        · have hlt : 2 ^ q * w0 < x := by
            by_contra hle; have := Nat.pow_le_pow_left (by omega : x ≤ 2 ^ q * w0) l; omega
          have hgap := pow_succ_ge_add_three hl hw_pos
          have := Nat.pow_le_pow_left (by omega : 2 ^ q * w0 + 1 ≤ x) l
          omega
      · -- 1 ≤ c < l: Bennett Thm 1.2 gives c = 1, x = 1, 2^q * w0 = 1, so u = 1, v = 2!
        have hw_pos : 1 ≤ 2 ^ q * w0 := Nat.mul_pos (pow_pos (by decide) _) hw0_pos
        have hben := hLit.bennett_2004_thm1_2 l c x (2 ^ q * w0) hl (by omega) hc_lt hx1 hw_pos
          (by rcases hdiff with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
        rcases hben with ⟨hc1, hx1', hw1'⟩
        rw [hc1, hw1', pow_one, one_pow, mul_one] at hv_decomp
        rw [hx1', one_pow] at hx
        exact ⟨hx.symm, hv_decomp⟩
    by_cases hr_odd : r % 2 = 1
    · have ⟨hr1', _⟩ := hstep_even r (r + 1) hr1 (by omega) hr_odd ⟨(r + 1) / 2, by omega⟩ (Or.inl rfl) h32_pow
      exact hsolve_r1 hr1'
    · have h32_comm : IsPerfectPower l (32 * (r + 1) * r) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using h32_pow
      have ⟨h1, _⟩ := hstep_even (r + 1) r (by omega) hr1 (by omega) ⟨r / 2, by omega⟩ (Or.inr rfl) h32_comm
      omega

/-- **Hypothesis `(H5)` in Pure-Kernel Lean 4 (`h5_span4_no_fourth_power`)**:
Direct 1-line corollary of `no_composite_power_span_le_5` — ZERO external compute certificates! -/
theorem h5_span4_no_fourth_power (hLit : AtomicLiteratureHyp) (a : ℕ)
    (hblk : IsCompositeBlock a (a + 3)) :
    ¬ IsPerfectPower 4 (compositeProd a (a + 3)) :=
  no_composite_power_span_le_5 hLit (by decide) hblk (by omega)

/-! ## 3. Pure-Kernel Proof of ALL of `(H1)` (Steps 1–6, ZERO External Compute Certificates!) -/

/-- **Step 1 of `(H1)` (`h1_step1_smooth`)**: if `b < (k + 1) ^ l`, every member of `[a, b]` is `k`-smooth. -/
theorem h1_step1_smooth {a b l k : ℕ} (_hl : 3 ≤ l) (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1) (hb_lt : b < (k + 1) ^ l)
    (hpow : IsPerfectPower l (compositeProd a b)) :
    ∀ x ∈ compositesFinset a b, ∀ p, Nat.Prime p → k < p → ¬ p ∣ x := by
  intro x hx p hp hpk hpx
  have hab : a < b := hblk.2.2
  have hx_b := mem_compositesFinset.mp hx
  -- Any other y ∈ compositesFinset a b cannot be divisible by p (since |y - x| < k < p)
  have huniq : ∀ y ∈ compositesFinset a b, y ≠ x → ¬ p ∣ y := by
    intro y hy hne hpy
    have hy_b := mem_compositesFinset.mp hy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hpx hpy); omega
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hpy hpx); omega
  rcases hpow with ⟨m, hm⟩
  have hcomp_ne0 : ∀ y ∈ compositesFinset a b, y ≠ 0 := fun y hy => (mem_compositesFinset.mp hy).2.2.ne_zero
  have hfac := congr_arg (fun n => n.factorization p) hm
  unfold compositeProd at hfac
  change (m ^ l).factorization p = (∏ y ∈ compositesFinset a b, y).factorization p at hfac
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_prod hcomp_ne0, Finsupp.finsetSum_apply, Finset.sum_eq_single x] at hfac
  · have hpos : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization hx_b.2.2.ne_zero).mp hpx
    have hm_pos : 1 ≤ m.factorization p := by
      by_contra h0; have : m.factorization p = 0 := by omega
      rw [this, mul_zero] at hfac; omega
    have hl_le : l ≤ x.factorization p := by nlinarith
    have hpow_dvd : p ^ l ∣ x := (hp.pow_dvd_iff_le_factorization hx_b.2.2.ne_zero).mpr hl_le
    have hpow_le : p ^ l ≤ x := Nat.le_of_dvd hx_b.2.2.pos hpow_dvd
    have hk1_le : (k + 1) ^ l ≤ p ^ l := Nat.pow_le_pow_left (by omega) l
    omega
  · intro y hy hne; exact Nat.factorization_eq_zero_of_not_dvd (huniq y hy hne)
  · intro h; exact absurd hx h

/-- **Step 2 of `(H1)` (`h1_step2_doubled_prime_trap`)**:
For any power block `(a, b)` with `l ≥ 3` and `b ≥ 22`, there exist consecutive primes `p⁻ < p⁺`
such that `2 * p⁻ < a ≤ b < 2 * p⁺` (hence `k ≤ 2 * (p⁺ - p⁻) - 1`). -/
theorem h1_step2_doubled_prime_trap (hLit : AtomicLiteratureHyp) {a b l : ℕ}
    (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) (hb22 : 22 ≤ b)
    (hpow : IsPerfectPower l (compositeProd a b)) :
    ∃ pMinus pPlus : ℕ, Nat.Prime pMinus ∧ Nat.Prime pPlus ∧ pMinus < pPlus ∧
      (∀ q, pMinus < q → q < pPlus → ¬ Nat.Prime q) ∧
      2 * pMinus < a ∧ b < 2 * pPlus := by
  have ha4 : 4 ≤ a := hblk.1.four_le
  have hab : a < b := hblk.2.2
  -- First, there is a prime p with b / 3 < p ≤ b / 2
  have hex_p : ∃ p, Nat.Prime p ∧ b < 3 * p ∧ 2 * p ≤ b := by
    by_cases hb_small : b < 11400000
    · exact prime_in_third_half_le_11400000 hb22 hb_small
    · have hx_ge : (3800000 : ℝ) ≤ (b : ℝ) / 3 := by
        have : (11400000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 11400000 ≤ b)
        linarith
      obtain ⟨p, hp, hlo, hhi⟩ := hLit.dusart_2010_prop6_8 ((b : ℝ) / 3) hx_ge
      have hlog_ge : (1 : ℝ) < Real.log ((b : ℝ) / 3) := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
        have h2 : Real.exp 1 < (b : ℝ) / 3 := by linarith
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) h2
      have hfac_le : 1 + 1 / (25 * (Real.log ((b : ℝ) / 3)) ^ 2) ≤ 3 / 2 := by
        have hsq : 1 ≤ (Real.log ((b : ℝ) / 3)) ^ 2 := by nlinarith
        have hden : (25 : ℝ) ≤ 25 * (Real.log ((b : ℝ) / 3)) ^ 2 := by nlinarith
        have hdiv : 1 / (25 * (Real.log ((b : ℝ) / 3)) ^ 2) ≤ 1 / 25 :=
          one_div_le_one_div_of_le (by norm_num) hden
        linarith
      have hp_le_half : (p : ℝ) ≤ (b : ℝ) / 2 := by
        have hx_pos : (0 : ℝ) < (b : ℝ) / 3 := by linarith
        nlinarith
      have h1_nat : b < 3 * p := by
        have : (b : ℝ) < 3 * (p : ℝ) := by linarith
        exact_mod_cast this
      have h2_nat : 2 * p ≤ b := by
        have : (2 : ℝ) * (p : ℝ) ≤ (b : ℝ) := by linarith
        exact_mod_cast this
      exact ⟨p, hp, h1_nat, h2_nat⟩
  -- Key trap: no prime r with b < 3 * r can satisfy a ≤ 2 * r ≤ b
  have htrap : ∀ r, Nat.Prime r → b < 3 * r → a ≤ 2 * r → 2 * r ≤ b → False := by
    intro r hr h3r ha2r h2rb
    have h2r_comp : IsComposite (2 * r) := isComposite_of_dvd (by decide) (by have := hr.two_le; omega) (dvd_mul_right 2 r)
    have h2r_mem : 2 * r ∈ compositesFinset a b := mem_compositesFinset.mpr ⟨ha2r, h2rb, h2r_comp⟩
    -- 2 * r is the UNIQUE composite multiple of r in [a, b], and v_r(2 * r) = 1
    have hcomp_ne0 : ∀ y ∈ compositesFinset a b, y ≠ 0 := fun y hy => (mem_compositesFinset.mp hy).2.2.ne_zero
    rcases hpow with ⟨m, hm⟩
    have hfac := congr_arg (fun n => n.factorization r) hm
    unfold compositeProd at hfac
    change (m ^ l).factorization r = (∏ y ∈ compositesFinset a b, y).factorization r at hfac
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_prod hcomp_ne0, Finsupp.finsetSum_apply, Finset.sum_eq_single (2 * r)] at hfac
    · have hr_odd : r ≠ 2 := by omega
      have hv1 : (2 * r).factorization r = 1 := by
        rw [Nat.factorization_mul (by decide) hr.ne_zero, Finsupp.add_apply,
          Nat.prime_two.factorization, Finsupp.single_eq_of_ne hr_odd, zero_add,
          hr.factorization_self]
      rw [hv1] at hfac
      have : l ∣ 1 := ⟨m.factorization r, hfac.symm⟩
      have := Nat.le_of_dvd (by decide) this; omega
    · intro y hy hne
      have hy_b := mem_compositesFinset.mp hy
      apply Nat.factorization_eq_zero_of_not_dvd
      rintro ⟨c, rfl⟩
      have hc_le2 : c ≤ 2 := by nlinarith [hr.pos]
      interval_cases c
      · simp at hy_b; omega
      · rw [mul_one] at hy_b; exact hy_b.2.2.2 hr
      · exact hne (by ring)
    · intro h; exact absurd h2r_mem h
  rcases hex_p with ⟨p0, hp0, h3p0, h2p0⟩
  have h2p0_lt_a : 2 * p0 < a := by
    by_contra hge; exact htrap p0 hp0 h3p0 (by omega) h2p0
  have h2b_lt_3a : 2 * b < 3 * a := by omega
  -- Hence NO prime r satisfies a ≤ 2 * r ≤ b!
  have hno_2r : ∀ r, Nat.Prime r → ¬ (a ≤ 2 * r ∧ 2 * r ≤ b) := by
    intro r hr ⟨h1, h2⟩
    exact htrap r hr (by omega) h1 h2
  -- Take pMinus = largest prime with 2 * p < a, and pPlus = smallest prime > pMinus
  let S_lo := (Finset.range a).filter (fun p => Nat.Prime p ∧ 2 * p < a)
  have hS_ne : S_lo.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp0, h2p0_lt_a⟩⟩
  let pMinus := S_lo.max' hS_ne
  have hpM_mem := Finset.mem_filter.mp (Finset.max'_mem S_lo hS_ne)
  have hpM_prime : Nat.Prime pMinus := hpM_mem.2.1
  have hpM_lt : 2 * pMinus < a := hpM_mem.2.2
  have hex_gt : ∃ q, pMinus < q ∧ Nat.Prime q := by
    rcases Nat.exists_infinite_primes (pMinus + 1) with ⟨q, hq_ge, hq_pr⟩
    exact ⟨q, by omega, hq_pr⟩
  classical
  let pPlus := Nat.find hex_gt
  have hpP_spec := Nat.find_spec hex_gt
  have hpP_prime : Nat.Prime pPlus := hpP_spec.2
  have hpM_lt_pP : pMinus < pPlus := hpP_spec.1
  have hno_between : ∀ q, pMinus < q → q < pPlus → ¬ Nat.Prime q := by
    intro q h1 h2 hqp
    exact Nat.find_min hex_gt h2 ⟨h1, hqp⟩
  have h2pP_ge_a : a ≤ 2 * pPlus := by
    by_contra hlt
    have hmem : pPlus ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpP_prime, by omega⟩
    have := Finset.le_max' S_lo pPlus hmem
    omega
  have hb_lt_2pP : b < 2 * pPlus := by
    by_contra hle
    exact hno_2r pPlus hpP_prime ⟨h2pP_ge_a, by omega⟩
  exact ⟨pMinus, pPlus, hpM_prime, hpP_prime, hpM_lt_pP, hno_between, hpM_lt, hb_lt_2pP⟩

private theorem step4_exp_const : Real.exp (500 / 99 : ℝ) < 157 := by
  have hexp_lt : Real.exp (1 : ℝ) < 27183 / 10000 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have h5 : Real.exp (5 : ℝ) < 1485 / 10 := by
    have hpow : Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : (Real.exp 1) ^ 5 < (27183 / 10000 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by decide)
    have h2 : (27183 / 10000 : ℝ) ^ 5 < 1485 / 10 := by norm_num
    linarith
  have h19 : Real.exp (1 / 19 : ℝ) < 1570 / 1485 := by
    by_contra hge
    push Not at hge
    have hp : (1570 / 1485 : ℝ) ^ 19 ≤ (Real.exp (1 / 19 : ℝ)) ^ 19 :=
      pow_le_pow_left₀ (by norm_num) hge 19
    rw [← Real.exp_nat_mul] at hp
    have heq : (19 : ℕ) * (1 / 19 : ℝ) = 1 := by norm_num
    rw [heq] at hp
    have h2 : (27183 / 10000 : ℝ) < (1570 / 1485 : ℝ) ^ 19 := by norm_num
    linarith
  have hle : Real.exp (500 / 99 : ℝ) ≤ Real.exp (5 + 1 / 19 : ℝ) :=
    Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_add] at hle
  have hmul : Real.exp 5 * Real.exp (1 / 19) < (1485 / 10 : ℝ) * (1570 / 1485 : ℝ) :=
    mul_lt_mul'' h5 h19 (Real.exp_pos 5).le (Real.exp_pos _).le
  linarith [hle, hmul]

private theorem log_200_gt : (21 / 4 : ℝ) < Real.log 200 := by
  have hl2 : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow : (2 : ℝ) ^ 38 ≤ (200 : ℝ) ^ 5 := by norm_num
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 38) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private theorem log_3800000_gt : (15 : ℝ) < Real.log 3800000 := by
  have hl2 : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow : (2 : ℝ) ^ 65 ≤ (3800000 : ℝ) ^ 3 := by norm_num
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 65) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Step 4 of `(H1)` in Pure-Kernel Lean 4 (`h1_step4_k_le_199`)**:
If `(a, b)` is a composite `l`-th power block (`l ≥ 3`) with `b < (k + 1) ^ l`, then `k ≤ 199` —
proved completely from `AtomicLiteratureHyp` + `Step4PrimeGapChain.prime_gap_below_3800000`
(ZERO external compute certificates!). -/
theorem h1_step4_k_le_199 (hLit : AtomicLiteratureHyp) {a b l k : ℕ}
    (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) (hk_eq : k = b - a + 1)
    (hb_lt : b < (k + 1) ^ l) (hpow : IsPerfectPower l (compositeProd a b)) :
    k ≤ 199 := by
  by_contra hk200
  push Not at hk200
  have ha4 : 4 ≤ a := hblk.1.four_le
  have hab : a < b := hblk.2.2
  have hb22 : 22 ≤ b := by omega
  have hsmooth := h1_step1_smooth hl hblk hk_eq hb_lt hpow
  obtain ⟨pMinus, pPlus, hpM, hpP, hpM_lt_pP, hno_btwn, h2pM_lt_a, hb_lt_2pP⟩ :=
    h1_step2_doubled_prime_trap hLit hl hblk hb22 hpow
  let g := pPlus - pMinus
  have hk_le_2g : k ≤ 2 * g - 1 := by omega
  have hg101 : 101 ≤ g := by omega
  -- Step 3 applied to even halves X = [(a+1)/2, b/2]
  let lo := (a + 1) / 2
  let hi := b / 2
  let X := Finset.Icc lo hi
  let h := X.card
  have hh_cases : h = k / 2 ∨ h = (k + 1) / 2 := by
    dsimp [h, X, lo, hi]; rw [Nat.card_Icc]; omega
  have hh_ge100 : 100 ≤ h := by omega
  have hh_le_k : h ≤ k := by omega
  have hX_smooth : ∀ i ∈ X, ∀ p, Nat.Prime p → k < p → ¬ p ∣ i := by
    intro i hi_mem p hp hpk hpi
    have hI := Finset.mem_Icc.mp hi_mem
    have h2i_mem : 2 * i ∈ compositesFinset a b :=
      mem_compositesFinset.mpr ⟨by omega, by omega,
        isComposite_of_dvd (by decide) (by omega) (dvd_mul_right 2 i)⟩
    exact hsmooth (2 * i) h2i_mem p hp hpk (dvd_mul_of_dvd_right hpi 2)
  have hX_win : ∀ i ∈ X, lo ≤ i ∧ i ≤ lo + h - 1 := by
    intro i hi_mem; have hI := Finset.mem_Icc.mp hi_mem
    dsimp [h, X]; rw [Nat.card_Icc]; omega
  have hdel := smooth_deletion_pow_le_factorial (by omega : 1 ≤ lo) hX_win hX_smooth
  -- Bound π(k) via Dusart Thm 6.9
  let pik := (primesBelowFinset (k + 1)).card
  have hpi_dus := hLit.dusart_2010_thm6_9 k hk200
  have hk_r : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk200
  have hlk_gt : (21 / 4 : ℝ) < Real.log (k : ℝ) :=
    lt_of_lt_of_le log_200_gt (Real.log_le_log (by norm_num) hk_r)
  have hlk_pos : (0 : ℝ) < Real.log (k : ℝ) := by linarith
  have hpi_ub1 : (pik : ℝ) ≤ (5 / 4 : ℝ) * ((k : ℝ) / Real.log k) := by
    have h1 : 1 + 1.2762 / Real.log (k : ℝ) ≤ 5 / 4 := by
      have hdiv : 1.2762 / Real.log (k : ℝ) ≤ 1.2762 / (21 / 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlk_gt.le
      linarith
    have hnn : 0 ≤ (k : ℝ) / Real.log k := by positivity
    have hm := mul_le_mul_of_nonneg_left h1 hnn
    dsimp [pik]; linarith
  have hpi_ub2 : (pik : ℝ) ≤ (k : ℝ) / 4 := by
    have hdiv : (k : ℝ) / Real.log k ≤ (k : ℝ) / (21 / 4) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hlk_gt.le
    linarith
  -- Lower bound n = h - pik ≥ (99 / 400) * k
  let n := h - pik
  have hpi_lt_h : pik < h := by
    have hh_r : ((k : ℝ) - 1) / 2 ≤ (h : ℝ) := by
      rcases hh_cases with h1 | h2 <;>
        (have : k - 1 ≤ 2 * h := by omega
         have hr : (k : ℝ) - 1 ≤ 2 * (h : ℝ) := by
           have hk1 : 1 ≤ k := by omega
           have : ((k - 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast this
           simpa [Nat.cast_sub hk1] using this
         linarith)
    have : (pik : ℝ) < (h : ℝ) := by linarith
    exact_mod_cast this
  have hn_lb : (99 / 400 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
    have hcast : (n : ℝ) = (h : ℝ) - (pik : ℝ) := by
      dsimp [n]; exact Nat.cast_sub hpi_lt_h.le
    have hh_r : ((k : ℝ) - 1) / 2 ≤ (h : ℝ) := by
      have : k - 1 ≤ 2 * h := by omega
      have hk1 : 1 ≤ k := by omega
      have hr : ((k - 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hk1] at hr; norm_num at hr; linarith
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  -- Take logs of lo ^ n ≤ (h - 1)! and use stirling_log_factorial_upper
  have hlo_ge_a2 : (a : ℝ) / 2 ≤ (lo : ℝ) := by
    have : a ≤ 2 * lo := by dsimp [lo]; omega
    have hr : (a : ℝ) ≤ 2 * (lo : ℝ) := by exact_mod_cast this
    linarith
  have hfac_Icc : (h - 1).factorial = ∏ i ∈ Finset.Icc 1 (h - 1), i := by
    induction (h - 1) with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ← ih, Nat.factorial_succ]
  have hlog_fac_le : Real.log (((h - 1).factorial : ℕ) : ℝ) ≤ (h : ℝ) * Real.log h := by
    have hlhs : Real.log (((h - 1).factorial : ℕ) : ℝ) = ∑ i ∈ Finset.Icc 1 (h - 1), Real.log i := by
      rw [hfac_Icc, Nat.cast_prod, Real.log_prod]
      intro i hi; have := (Finset.mem_Icc.mp hi).1; positivity
    rw [hlhs]
    have hst := stirling_log_factorial_upper h (by omega)
    have hlh_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
    have hh_r : (100 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge100
    linarith
  have hlog_del : (n : ℝ) * Real.log ((a : ℝ) / 2) ≤ (h : ℝ) * Real.log h := by
    have hlo_pos : (0 : ℝ) < (lo : ℝ) := Nat.cast_pos.mpr (by dsimp [lo]; omega)
    have hpow_r : ((lo : ℝ) ^ n) ≤ (((h - 1).factorial : ℕ) : ℝ) := by exact_mod_cast hdel
    have hlog1 := Real.log_le_log (pow_pos hlo_pos n) hpow_r
    rw [Real.log_pow] at hlog1
    have hlog_a2 : Real.log ((a : ℝ) / 2) ≤ Real.log (lo : ℝ) :=
      Real.log_le_log (by positivity : (0 : ℝ) < (a : ℝ) / 2) hlo_ge_a2
    have hmul := mul_le_mul_of_nonneg_left hlog_a2 hn_pos.le
    linarith [hlog1, hmul, hlog_fac_le]
  -- Deduce log(a/2) ≤ log h + 500/99, hence a/2 < 157 * h
  have hlog_a2_ub : Real.log ((a : ℝ) / 2) ≤ Real.log h + 500 / 99 := by
    have hh_eq : (h : ℝ) = (n : ℝ) + (pik : ℝ) := by
      have : h = n + pik := by dsimp [n]; omega
      exact_mod_cast this
    have hlh_le_lk : Real.log (h : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hh_le_k)
    have hpi_lh : (pik : ℝ) * Real.log h ≤ (5 / 4 : ℝ) * (k : ℝ) := by
      have h1 : (pik : ℝ) * Real.log h ≤ (pik : ℝ) * Real.log k :=
        mul_le_mul_of_nonneg_left hlh_le_lk (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right hpi_ub1 hlk_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hlk_pos.ne'] at h2
      linarith [h1, h2]
    have h500 : (pik : ℝ) * Real.log h ≤ (500 / 99 : ℝ) * (n : ℝ) := by linarith [hpi_lh, hn_lb]
    have hcomb : (n : ℝ) * Real.log ((a : ℝ) / 2) ≤ (n : ℝ) * (Real.log h + 500 / 99) := by
      have hsplit : (h : ℝ) * Real.log h = (n : ℝ) * Real.log h + (pik : ℝ) * Real.log h := by
        rw [hh_eq]; ring
      linarith [hlog_del, hsplit, h500]
    exact le_of_mul_le_mul_left hcomb hn_pos
  have ha2_lt : (a : ℝ) / 2 < 157 * (h : ℝ) := by
    have hexp_le := Real.exp_le_exp.mpr hlog_a2_ub
    rw [Real.exp_log (by positivity : (0 : ℝ) < (a : ℝ) / 2), Real.exp_add,
      Real.exp_log (by positivity : (0 : ℝ) < (h : ℝ))] at hexp_le
    have h157 := step4_exp_const
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    have hmul : (h : ℝ) * Real.exp (500 / 99) < (h : ℝ) * 157 := mul_lt_mul_of_pos_left h157 hh_pos
    linarith [hexp_le, hmul]
  -- Hence pMinus < a / 2 < 157 * h ≤ 157 * (k + 1) / 2 < 79 * k < 158 * g!
  have hpM_lt_158g : pMinus < 158 * g := by
    have h2h_le : 2 * h ≤ k + 1 := by omega
    have ha_lt_nat : a < 157 * (k + 1) := by
      have h1 : (a : ℝ) < 157 * (2 * (h : ℝ)) := by linarith [ha2_lt]
      have h2 : (2 * (h : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h2h_le
      have h3 : (a : ℝ) < ((157 * (k + 1) : ℕ) : ℝ) := by
        have hcast : ((157 * (k + 1) : ℕ) : ℝ) = 157 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        linarith [h1, h2, hcast]
      exact_mod_cast h3
    omega
  -- Split on pMinus < 3,800,000 (pure-kernel Step4PrimeGapChain!) vs pMinus ≥ 3,800,000 (Dusart Prop 6.8)
  by_cases hpM_small : pMinus < 3800000
  · obtain ⟨q, hq_pr, hq_gt, hq_le⟩ := prime_gap_below_3800000 hpM.two_le hpM_small
    have hpP_le_q : pPlus ≤ q := by
      by_contra hlt
      exact hno_btwn q hq_gt (by omega) hq_pr
    have hg_le : g ≤ max 100 (pMinus / 158) := by omega
    rcases le_max_iff.mp hg_le with h100 | hdiv
    · omega
    · have : 158 * g ≤ pMinus := by
        have := Nat.mul_div_le pMinus 158
        nlinarith
      omega
  · have hpM_r : (3800000 : ℝ) ≤ (pMinus : ℝ) := by exact_mod_cast (by omega : 3800000 ≤ pMinus)
    obtain ⟨q, hq_pr, hq_gt, hq_le⟩ := hLit.dusart_2010_prop6_8 (pMinus : ℝ) hpM_r
    have hq_gt_nat : pMinus < q := by exact_mod_cast hq_gt
    have hpP_le_q : pPlus ≤ q := by
      by_contra hlt
      exact hno_btwn q hq_gt_nat (by omega) hq_pr
    have hlog_pM : (15 : ℝ) < Real.log (pMinus : ℝ) :=
      lt_of_lt_of_le log_3800000_gt (Real.log_le_log (by norm_num) hpM_r)
    have hden : (5625 : ℝ) < 25 * (Real.log (pMinus : ℝ)) ^ 2 := by
      have hsq : (225 : ℝ) < (Real.log (pMinus : ℝ)) ^ 2 := by nlinarith [hlog_pM]
      linarith [hsq]
    have hfrac_lt : 1 / (25 * (Real.log (pMinus : ℝ)) ^ 2) < 1 / 158 := by
      have h1 : 1 / (25 * (Real.log (pMinus : ℝ)) ^ 2) < 1 / 5625 :=
        one_div_lt_one_div_of_lt (by norm_num) hden
      linarith [h1]
    have hq_sub : (q : ℝ) - (pMinus : ℝ) < (pMinus : ℝ) / 158 := by
      have hpM_pos : (0 : ℝ) < (pMinus : ℝ) := by linarith [hpM_r]
      have hmul := mul_lt_mul_of_pos_left hfrac_lt hpM_pos
      have hexp : (pMinus : ℝ) * (1 + 1 / (25 * (Real.log (pMinus : ℝ)) ^ 2)) =
          (pMinus : ℝ) + (pMinus : ℝ) * (1 / (25 * (Real.log (pMinus : ℝ)) ^ 2)) := by ring
      linarith [hq_le, hexp, hmul]
    have hg_r : (g : ℝ) ≤ (q : ℝ) - (pMinus : ℝ) := by
      have h1 : g ≤ q - pMinus := by omega
      have h2 : (g : ℝ) ≤ ((q - pMinus : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hq_gt_nat.le] at h2
    have h158g_lt : ((158 * g : ℕ) : ℝ) < (pMinus : ℝ) := by
      push_cast; linarith [hg_r, hq_sub]
    have : 158 * g < pMinus := by exact_mod_cast h158g_lt
    omega

/-- **Complete Hypothesis `(H1)` in Pure-Kernel Lean 4 (`h1_large_start_from_atomic`)**:
Every composite block `(a, b) ≠ (4, 9)` whose product is a perfect `l`-th power (`l ≥ 3`)
satisfies `(b - a + 1) ^ l < a` — **ZERO external compute certificates**! -/
theorem h1_large_start_from_atomic (hLit : AtomicLiteratureHyp)
    {a b l : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) (hne49 : ¬ (a = 4 ∧ b = 9))
    (hpow : IsPerfectPower l (compositeProd a b)) :
    (b - a + 1) ^ l < a := by
  let k := b - a + 1
  have hab : a < b := hblk.2.2
  have hk6 : 6 ≤ k := by
    by_contra hlt
    exact no_composite_power_span_le_5 hLit hl hblk (by omega) hpow
  -- Suffices to show (k + 1) ^ l ≤ b (which implies k ^ l < b - k + 1 = a)
  suffices hb_ge : (k + 1) ^ l ≤ b by
    have hk_gap : k ^ l + k ≤ (k + 1) ^ l := by
      have h3 : k ^ 3 + k ≤ (k + 1) ^ 3 := by nlinarith
      have hind : ∀ m : ℕ, 3 ≤ m → k ^ m + k ≤ (k + 1) ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm3 : m = 2
          · subst hm3; exact h3
          · have h1 := ih (by omega)
            rw [pow_succ (k + 1) m, pow_succ k m]
            nlinarith [pow_pos (by omega : 0 < k) m]
      exact hind l hl
    have hb_eq_ak : b = a + k - 1 := by omega
    have : k ^ l + k ≤ a + k - 1 := by omega
    change k ^ l < a
    omega
  by_contra hb_lt
  push Not at hb_lt
  have hk199 : k ≤ 199 := h1_step4_k_le_199 hLit hl hblk rfl hb_lt hpow
  have hsmooth := h1_step1_smooth hl hblk rfl hb_lt hpow
  have hb2102 : b ≤ 2102 := h1_step5_bound_2102 hblk rfl hk6 hk199 hsmooth
  rcases (unique_composite_power_le_2102 hb2102 hl hblk).mp hpow with ⟨rfl, rfl, _⟩
  exact hne49 ⟨rfl, rfl⟩

/-! ## 4. Soundness of Phase-5 Cube (`exact.c`, `geom.c`, `count_bound.py`) & Size (`size_bound.py`) Certificates -/

/-- Signed quadratic term `f(ρ)` from `geom.c` / companion paper Section 3.4:
`f(ρ) = 1` for `ρ ≤ 1` and `2*ρ - ρ^2` for `ρ ≥ 2`. -/
def geomF (ρ : ℕ) : ℤ :=
  if ρ ≤ 1 then 1 else 2 * (ρ : ℤ) - (ρ : ℤ) ^ 2

private theorem two_mul_sub_sq_le_geomF (n ρ : ℕ) (hρ : ρ ≤ n) :
    2 * (n : ℤ) - (n : ℤ) ^ 2 ≤ geomF ρ := by
  unfold geomF
  split_ifs with h1
  · nlinarith [sq_nonneg ((n : ℤ) - 1)]
  · have hge2 : 2 ≤ ρ := by omega
    have hρn : (ρ : ℤ) ≤ (n : ℤ) := by exact_mod_cast hρ
    have hρ2 : (2 : ℤ) ≤ (ρ : ℤ) := by exact_mod_cast hge2
    nlinarith

/-- **Exact `geom.c` Residue-Vector Feasibility Predicate (`CubeGeomVecFeasible k r`)**:
Matches `evidence/phase5/check/code/geom.c` line for line for a specific residue vector `r`. -/
def CubeGeomVecFeasible (k : ℕ) (r : primesBelowFinset k → ℕ) : Prop :=
  ∃ e : ℕ,
    let covered := (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1)
    let U := (Finset.Icc 1 (k - 2)).filter (fun i => i ∉ covered)
    let endsUncov := ({0, k - 1} : Finset ℕ).filter (fun i => i ∉ covered)
    e ≤ 1 ∧ e ≤ U.card ∧ e + endsUncov.card ≤ 1 ∧
    ∀ S ⊆ primesBelowFinset k,
      let O := primesBelowFinset k \ S
      let Np : ℕ → ℕ := fun p =>
        if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card
        else 0
      let N'p : ℕ → ℕ := fun p =>
        if k ≤ p * p ∧ Np p % 3 = 1 then Np p - 1 else Np p
      let H : ℤ := ∑ p ∈ O, (N'p p : ℤ)
      let nPlus : ℤ := (O.filter (fun p => 1 ≤ N'p p)).card
      let nu : ℕ := ((Finset.range k).filter (fun i =>
        (∃ p : primesBelowFinset k, p.1 ∈ S ∧ i % p.1 = r p % p.1) ∧
        (∀ p : primesBelowFinset k, p.1 ∈ O → i % p.1 ≠ r p % p.1))).card
      let rho1 : ℕ := ((Finset.range k).filter (fun i =>
        (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p)).card = 1)).card
      let rho0 : ℕ := nu + endsUncov.card + e
      let B : ℤ := ((3 ^ (S.card + 1) - 1) / 2 : ℕ)
      2 * (k : ℤ) ≤ 2 * ((U.card : ℤ) - (e : ℤ)) + H + nPlus + B + geomF rho0 ∧
      (rho1 : ℤ) + (rho0 : ℤ) ^ 2 ≤ nPlus + B ∧
      rho0 * (rho0 + 1) ≤ 2 * 3 ^ S.card

/-- **Exact `geom.c` Residue-Count Feasibility Predicate (`CubeGeomFeasible k`)**:
Matches `evidence/phase5/check/code/geom.c` line for line (including signed `geomF`). -/
def CubeGeomFeasible (k : ℕ) : Prop :=
  ∃ r : primesBelowFinset k → ℕ, CubeGeomVecFeasible k r

/-- Helper: Fact (F3)+(F4) for a specific prime `p < k` in a cube rough-deleted window. -/
private theorem cube_Np_prime_bound {a k p : ℕ} {T : Finset ℕ}
    (hk : 4 ≤ k) (ha : k ^ 3 < a) (hp : Nat.Prime p) (hpk : p < k)
    (hw : IsRoughDeletedPowerWindow 3 a k T) :
    let M := Finset.Icc a (a + k - 1) \ T
    let mults := (Finset.Icc a (a + k - 1)).filter (fun x => p ∣ x)
    let Np := mults.card
    let N'p := if k ≤ p * p ∧ Np % 3 = 1 then Np - 1 else Np
    (M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).card ≤ N'p := by
  intro M mults Np N'p
  let nz := M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)
  have hsub_mults : nz ⊆ mults := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxM, hne0⟩
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxM).1, ?_⟩
    have hfac_pos : x.factorization p ≠ 0 := fun h0 => hne0 (by simp [h0])
    have hx0 : x ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxM).1).1
      have := pow_pos (by omega : 0 < k) 3; omega
    exact (hp.dvd_iff_one_le_factorization hx0).mpr (Nat.pos_of_ne_zero hfac_pos)
  have hmults_sub_M : mults ⊆ M := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxIcc, hdvd⟩
    exact Finset.mem_sdiff.mpr ⟨hxIcc, fun hxT => hw.2.1 x hxT p hp hpk hdvd⟩
  dsimp only [N'p]
  split_ifs with hcond
  · rcases hcond with ⟨hk_le_sq, hmod1⟩
    have hne_eq : nz ≠ mults := by
      intro heq
      rcases hw.2.2 with ⟨y, hy⟩
      have hM_ne0 : ∀ x ∈ M, x ≠ 0 := by
        intro x hx; have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1
        have := pow_pos (by omega : 0 < k) 3; omega
      have hsum_3dvd : 3 ∣ ∑ x ∈ M, x.factorization p := by
        have hfac := congr_arg (fun n => n.factorization p) hy
        rw [Nat.factorization_prod hM_ne0, Finsupp.finsetSum_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
        exact ⟨y.factorization p, hfac.symm⟩
      have hsum_mults : ∑ x ∈ M, x.factorization p = ∑ x ∈ mults, x.factorization p := by
        symm
        refine Finset.sum_subset hmults_sub_M (fun x hxM hxnot => ?_)
        have hnd : ¬ p ∣ x := fun hd => hxnot (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxM).1, hd⟩)
        exact Nat.factorization_eq_zero_of_not_dvd hnd
      rw [hsum_mults] at hsum_3dvd
      let sqMults := mults.filter (fun x => p * p ∣ x)
      have hsq_le1 : sqMults.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
        have hxd := (Finset.mem_filter.mp hx).2
        have hyd := (Finset.mem_filter.mp hy).2
        by_contra hxy
        rcases lt_or_gt_of_ne hxy with hlt' | hgt'
        · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hyd hxd); omega
        · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hxd hyd); omega
      have hnon_sq : ∀ x ∈ mults \ sqMults, x.factorization p = 1 := by
        intro x hx
        have hx_m := (Finset.mem_sdiff.mp hx).1
        have hpd := (Finset.mem_filter.mp hx_m).2
        have hnp2 : ¬ p * p ∣ x := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hx_m, h⟩)
        have hx0 := hM_ne0 x (hmults_sub_M hx_m)
        have hge1 := (hp.dvd_iff_one_le_factorization hx0).mp hpd
        have hlt2 : x.factorization p < 2 := by
          by_contra hge2
          exact hnp2 (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hx0).mpr (by omega : 2 ≤ x.factorization p))
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsq_le1 with hsq0 | hsq1
      · rw [Finset.card_eq_zero] at hsq0
        have hsum_eq : ∑ x ∈ mults, x.factorization p = mults.card := by
          have h1 : mults \ sqMults = mults := by simp [hsq0]
          calc
            ∑ x ∈ mults, x.factorization p = ∑ x ∈ mults, 1 :=
              Finset.sum_congr rfl (fun x hx => hnon_sq x (h1.symm ▸ hx))
            _ = mults.card := by simp
        rw [hsum_eq] at hsum_3dvd
        change Np % 3 = 1 at hmod1
        omega
      · rcases Finset.card_eq_one.mp hsq1 with ⟨x0, hx0_eq⟩
        have hx0_mem : x0 ∈ mults := (Finset.mem_filter.mp (hx0_eq ▸ Finset.mem_singleton_self x0)).1
        have hx0_nz : (x0.factorization p : ZMod 3) ≠ 0 := by
          have hx0_in_nz : x0 ∈ nz := by rw [heq]; exact hx0_mem
          exact (Finset.mem_filter.mp hx0_in_nz).2
        have hsum_split : ∑ x ∈ mults, x.factorization p = x0.factorization p + (mults.card - 1) := by
          have herase : mults \ sqMults = mults.erase x0 := by rw [hx0_eq, Finset.sdiff_singleton_eq_erase]
          rw [← Finset.add_sum_erase _ _ hx0_mem]
          congr 1
          calc
            ∑ x ∈ mults.erase x0, x.factorization p = ∑ x ∈ mults.erase x0, 1 :=
              Finset.sum_congr rfl (fun x hx => hnon_sq x (herase.symm ▸ hx))
            _ = (mults.erase x0).card := by simp
            _ = mults.card - 1 := Finset.card_erase_of_mem hx0_mem
        rw [hsum_split] at hsum_3dvd
        have h3_dvd : 3 ∣ x0.factorization p := by
          change Np % 3 = 1 at hmod1
          have hpos : 1 ≤ Np := Finset.card_pos.mpr ⟨x0, hx0_mem⟩
          omega
        exact hx0_nz ((ZMod.natCast_eq_zero_iff _ _).mpr h3_dvd)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_mults, hne_eq⟩)
    change nz.card ≤ Np - 1; omega
  · exact Finset.card_le_card hsub_mults

/-- **100% Pure-Kernel Residue-Vector Soundness of `geom.c` (`cubeGeomVec_sound`)**:
Every cube rough-deleted power window `(a, k, T)` with `k ≥ 4` and `a > k^3` satisfies
`CubeGeomVecFeasible k (fun p => (p.1 - a % p.1) % p.1)`. -/
theorem cubeGeomVec_sound {a k : ℕ} {T : Finset ℕ}
    (hk : 4 ≤ k) (ha : k ^ 3 < a) (hw : IsRoughDeletedPowerWindow 3 a k T) :
    CubeGeomVecFeasible k (fun p => (p.1 - a % p.1) % p.1) := by
  classical
  have hm1 : 1 ≤ a := by have := pow_pos (by omega : 0 < k) 3; omega
  let M := Finset.Icc a (a + k - 1) \ T
  have hM_win : ∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1 := fun x hx => Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  have hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → 3 ∣ x.factorization p := roughDeleted_rough_dvd hm1 hw
  let r : primesBelowFinset k → ℕ := fun p => (p.1 - a % p.1) % p.1
  have hr_iff : ∀ (p : primesBelowFinset k) (i : ℕ), p.1 ∣ a + i ↔ i % p.1 = r p % p.1 := by
    intro p i
    have hp_pos := (mem_primesBelowFinset.mp p.2).2.pos
    have ha_lt := Nat.mod_lt a hp_pos
    have hi_lt := Nat.mod_lt i hp_pos
    have hr_eq : r p = (p.1 - a % p.1) % p.1 := rfl
    have hr_lt : r p < p.1 := Nat.mod_lt _ hp_pos
    rw [Nat.mod_eq_of_lt hr_lt, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    constructor
    · intro h0
      have hdiv := Nat.div_add_mod (a % p.1 + i % p.1) p.1
      have hq_lt : (a % p.1 + i % p.1) / p.1 < 2 :=
        Nat.div_lt_of_lt_mul (show a % p.1 + i % p.1 < p.1 * 2 by omega)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq_lt) with hq0 | hq1
      · rw [hq0, mul_zero, zero_add] at hdiv
        have ha0 : a % p.1 = 0 := by omega
        have hi0 : i % p.1 = 0 := by omega
        rw [hr_eq, ha0, Nat.sub_zero, Nat.mod_self, hi0]
      · rw [hq1, mul_one] at hdiv
        have ha_pos : 0 < a % p.1 := by omega
        have : p.1 - a % p.1 < p.1 := by omega
        rw [hr_eq, Nat.mod_eq_of_lt this]; omega
    · intro heq
      rw [heq, hr_eq]
      by_cases ha0 : a % p.1 = 0
      · rw [ha0, Nat.sub_zero, Nat.mod_self]; simp
      · have hlt : p.1 - a % p.1 < p.1 := by omega
        rw [Nat.mod_eq_of_lt hlt, show a % p.1 + (p.1 - a % p.1) = p.1 by omega, Nat.mod_self]
  let covered := (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1)
  let U := (Finset.Icc 1 (k - 2)).filter (fun i => i ∉ covered)
  let endsUncov := ({0, k - 1} : Finset ℕ).filter (fun i => i ∉ covered)
  let U_mem := U.filter (fun i => a + i ∈ M)
  let e := U_mem.card
  -- Every uncovered member has class 0 on ALL primes < k -> at most 1 such member by Lemma S (h = 1)!
  let uncovMem := (Finset.range k).filter (fun i => i ∉ covered ∧ a + i ∈ M)
  have huncov_le1 : uncovMem.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_u, hiM⟩
    rcases Finset.mem_filter.mp hj with ⟨hj_r, hj_u, hjM⟩
    have hclass0 : ∀ t, t < k → t ∉ covered → classMod 3 (primesBelow k) (a + t) = 0 := by
      intro t ht htu
      ext ⟨idx, hidx⟩
      let p := (primesBelow k)[idx]
      have hp_mem : p ∈ primesBelowFinset k :=
        mem_primesBelowFinset.mpr (mem_primesBelow.mp (List.getElem_mem hidx))
      have hndvd : ¬ p ∣ a + t := by
        rw [hr_iff ⟨p, hp_mem⟩ t]
        intro hm; exact htu (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ⟨⟨p, hp_mem⟩, hm⟩⟩)
      simp only [classMod, Pi.zero_apply, Fin.getElem_fin]
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; simp
    have hms := lemmaS_distinct_class_sums (l := 3) (M := M) (by decide) (by omega) ha hM_win hM_rough
      (h := 1) (by decide) (by decide)
      (A := {a + i}) (B := {a + j})
      (fun x hx => by simp at hx; subst hx; exact hiM)
      (fun x hx => by simp at hx; subst hx; exact hjM)
      (by simp) (by simp)
      (by simp [hclass0 i (Finset.mem_range.mp hi_r) hi_u, hclass0 j (Finset.mem_range.mp hj_r) hj_u])
    have heq := Multiset.singleton_inj.mp hms
    omega
  -- Both U_mem and endsUncov are disjoint subsets of uncovMem!
  have hU_sub_uncov : U_mem ⊆ uncovMem := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiU, hiM⟩
    rcases Finset.mem_filter.mp hiU with ⟨hiI, hiu⟩
    have := Finset.mem_Icc.mp hiI
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hiu, hiM⟩
  have hends_sub_uncov : endsUncov ⊆ uncovMem := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiE, hiu⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiE
    have hiM : a + i ∈ M := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hT => ?_⟩
      have := Finset.mem_Icc.mp (hw.1 hT)
      rcases hiE with rfl | rfl <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rcases hiE with rfl | rfl <;> omega), hiu, hiM⟩
  have hdisj_Ue : Disjoint U_mem endsUncov := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    have hE := (Finset.mem_filter.mp h2).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl <;> omega
  have he_ends_le1 : e + endsUncov.card ≤ 1 := by
    have := Finset.card_le_card (Finset.union_subset hU_sub_uncov hends_sub_uncov)
    rw [Finset.card_union_of_disjoint hdisj_Ue] at this
    omega
  -- T = (U \ U_mem).image (a + ·), so T.card = U.card - e!
  have hT_card_eq : T.card = U.card - e := by
    have hT_eq : T = (U \ U_mem).image (a + ·) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_sdiff, U_mem, U, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hxT
        have hI := Finset.mem_Icc.mp (hw.1 hxT)
        refine ⟨x - a, ⟨⟨⟨by omega, by omega⟩, ?_⟩, fun h => ?_⟩, by omega⟩
        · intro hcov
          rcases Finset.mem_filter.mp hcov with ⟨_, p, hmod⟩
          have hdvd := (hr_iff p (x - a)).mpr hmod
          rw [show a + (x - a) = x by omega] at hdvd
          rcases mem_primesBelowFinset.mp p.2 with ⟨hpk, hpr⟩
          exact hw.2.1 x hxT p.1 hpr hpk hdvd
        · have hxM : a + (x - a) ∈ M := h.2
          rw [show a + (x - a) = x by omega] at hxM
          exact (Finset.mem_sdiff.mp hxM).2 hxT
      · rintro ⟨i, ⟨⟨⟨hi1, hi2⟩, hiu⟩, hnotM⟩, rfl⟩
        by_contra hxnotT
        have hiM : a + i ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxnotT⟩
        exact hnotM ⟨⟨⟨hi1, hi2⟩, hiu⟩, hiM⟩
    have hsub : U_mem ⊆ U := Finset.filter_subset _ U
    rw [hT_eq, Finset.card_image_of_injective _ (add_right_injective a),
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have he_le_U : e ≤ U.card := Finset.card_le_card (Finset.filter_subset _ U)
  refine ⟨e, by omega, he_le_U, he_ends_le1, fun S hS => ?_⟩
  let O := primesBelowFinset k \ S
  let Np : ℕ → ℕ := fun p =>
    if hp : p ∈ primesBelowFinset k then
      ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card
    else 0
  let N'p : ℕ → ℕ := fun p => if k ≤ p * p ∧ Np p % 3 = 1 then Np p - 1 else Np p
  -- Match Np p with mults.card for p ∈ O
  have hNp_eq : ∀ p ∈ O, Np p = ((Finset.Icc a (a + k - 1)).filter (fun x => p ∣ x)).card := by
    intro p hpO
    have hp_mem : p ∈ primesBelowFinset k := (Finset.mem_sdiff.mp hpO).1
    dsimp only [Np]; rw [dite_eq_left hp_mem]
    refine Finset.card_bij (fun i _ => a + i) ?_ (fun _ _ _ _ h => Nat.add_left_cancel h) ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hmod⟩
      rw [Finset.mem_range] at hir
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (hr_iff ⟨p, hp_mem⟩ i).mpr hmod⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxI, hdvd⟩
      rw [Finset.mem_Icc] at hxI
      refine ⟨x - a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      exact (hr_iff ⟨p, hp_mem⟩ (x - a)).mp (by rwa [show a + (x - a) = x by omega])
  have hnz_le_N'p : ∀ p ∈ O, (M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).card ≤ N'p p := by
    intro p hpO
    have hp_mem := mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hpO).1
    have h1 := cube_Np_prime_bound hk ha hp_mem.2 hp_mem.1 hw
    dsimp only at h1
    dsimp only [N'p]
    rwa [hNp_eq p hpO]
  -- Pull Lemma C and Lemma K(c)
  have ⟨hC2, hC1⟩ := lemmaC_cube_count (S := S) hk ha hw
  have hKc := lemmaK_c (M := M) (S := S) (by omega) ha hM_win hM_rough
  dsimp only at hC2 hC1 hKc
  -- Compare actual H_act ≤ H, Opos_act ≤ nPlus, and n0 ≥ rho0, n0 + n1 ≥ rho0 + rho1!
  let nuSet := (Finset.range k).filter (fun i =>
    (∃ p : primesBelowFinset k, p.1 ∈ S ∧ i % p.1 = r p % p.1) ∧
    (∀ p : primesBelowFinset k, p.1 ∈ O → i % p.1 ≠ r p % p.1))
  let rho1Set := (Finset.range k).filter (fun i =>
    (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p)).card = 1)
  have hnu_to_n0 : (nuSet ∪ endsUncov ∪ U_mem).image (a + ·) ⊆ typeFiber 3 M O 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi_M_and_noO : a + i ∈ M ∧ ∀ p ∈ O, ¬ p ∣ a + i := by
      rcases Finset.mem_union.mp hi with h12 | hU
      · rcases Finset.mem_union.mp h12 with hnu | hend
        · rcases Finset.mem_filter.mp hnu with ⟨hir, ⟨p, _, hmod⟩, hnoO⟩
          rw [Finset.mem_range] at hir
          refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hT => ?_⟩,
            fun q hqO hqd => hnoO ⟨q, (Finset.mem_sdiff.mp hqO).1⟩ hqO ((hr_iff _ i).mp hqd)⟩
          rcases mem_primesBelowFinset.mp p.2 with ⟨hpk, hpr⟩
          exact hw.2.1 (a + i) hT p.1 hpr hpk ((hr_iff p i).mpr hmod)
        · have hu := hends_sub_uncov hend
          rcases Finset.mem_filter.mp hu with ⟨hir, hiu, hiM⟩
          refine ⟨hiM, fun q hqO hqd => hiu (Finset.mem_filter.mpr
            ⟨hir, ⟨⟨q, (Finset.mem_sdiff.mp hqO).1⟩, (hr_iff _ i).mp hqd⟩⟩)⟩
      · have hu := hU_sub_uncov hU
        rcases Finset.mem_filter.mp hu with ⟨hir, hiu, hiM⟩
        refine ⟨hiM, fun q hqO hqd => hiu (Finset.mem_filter.mpr
          ⟨hir, ⟨⟨q, (Finset.mem_sdiff.mp hqO).1⟩, (hr_iff _ i).mp hqd⟩⟩)⟩
    refine Finset.mem_filter.mpr ⟨hi_M_and_noO.1, ?_⟩
    ext ⟨q, hqO⟩
    simp only [classOn, Pi.zero_apply]
    rw [Nat.factorization_eq_zero_of_not_dvd (hi_M_and_noO.2 q hqO)]; simp
  have hdisj_nu_e : Disjoint nuSet endsUncov := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨hir, ⟨p, _, hmod⟩, _⟩
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mpr ⟨hir, ⟨p, hmod⟩⟩)
  have hdisj_nu_U : Disjoint nuSet U_mem := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨hir, ⟨p, _, hmod⟩, _⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mpr ⟨hir, ⟨p, hmod⟩⟩)
  have hrho0_le_n0 : nuSet.card + endsUncov.card + e ≤ (typeFiber 3 M O 0).card := by
    have hc := Finset.card_le_card hnu_to_n0
    rw [Finset.card_image_of_injective _ (add_right_injective a),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_nu_U, hdisj_Ue.symm⟩),
      Finset.card_union_of_disjoint hdisj_nu_e] at hc
    exact hc
  -- Also rho1Set maps into M0 ∪ M1 disjointly from nuSet ∪ endsUncov ∪ U_mem!
  let M1 := M.filter (fun x => (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card = 1)
  have hrho1_to_M01 : rho1Set.image (a + ·) ⊆ typeFiber 3 M O 0 ∪ M1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_filter.mp hi with ⟨hir, hcard1⟩
    rw [Finset.mem_range] at hir
    rcases Finset.card_eq_one.mp hcard1 with ⟨q0, hq0_eq⟩
    have hq0_mem : q0 ∈ O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p) :=
      hq0_eq ▸ Finset.mem_singleton_self q0
    rcases Finset.mem_filter.mp hq0_mem with ⟨hq0O, hq0_pb, hq0_mod⟩
    have hiM : a + i ∈ M := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hT => ?_⟩
      rcases mem_primesBelowFinset.mp hq0_pb with ⟨hqk, hqp⟩
      exact hw.2.1 (a + i) hT q0 hqp hqk ((hr_iff ⟨q0, hq0_pb⟩ i).mpr hq0_mod)
    have hsub_supp : O.filter (fun p => ((a + i).factorization p : ZMod 3) ≠ 0) ⊆ {q0} := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpO, hnz⟩
      have hfac0 : (a + i).factorization p ≠ 0 := fun h0 => hnz (by simp [h0])
      have hp_pb := (Finset.mem_sdiff.mp hpO).1
      have hp_pr := (mem_primesBelowFinset.mp hp_pb).2
      have hpdvd : p ∣ a + i := (hp_pr.dvd_iff_one_le_factorization (by omega)).mpr (Nat.pos_of_ne_zero hfac0)
      have hmem : p ∈ O.filter (fun q => ∃ hq : q ∈ primesBelowFinset k, i % q = r ⟨q, hq⟩ % q) :=
        Finset.mem_filter.mpr ⟨hpO, hp_pb, (hr_iff ⟨p, hp_pb⟩ i).mp hpdvd⟩
      rwa [hq0_eq] at hmem
    have hcard_le1 := Finset.card_le_card hsub_supp
    rw [Finset.card_singleton] at hcard_le1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with hc0 | hc1
    · rw [Finset.mem_union]; left
      refine Finset.mem_filter.mpr ⟨hiM, ?_⟩
      ext ⟨p, hpO⟩
      simp only [classOn, Pi.zero_apply]
      by_contra hnz
      have : p ∈ O.filter (fun q => ((a + i).factorization q : ZMod 3) ≠ 0) :=
        Finset.mem_filter.mpr ⟨hpO, hnz⟩
      rw [Finset.card_eq_zero.mp hc0] at this; exact Finset.notMem_empty p this
    · rw [Finset.mem_union]; right; exact Finset.mem_filter.mpr ⟨hiM, hc1⟩
  have hdisj_rho1 : Disjoint (nuSet ∪ endsUncov ∪ U_mem) rho1Set := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have hcard1 := (Finset.mem_filter.mp h2).2
    rcases Finset.card_eq_one.mp hcard1 with ⟨q0, hq0_eq⟩
    have hq0 := Finset.mem_filter.mp (hq0_eq ▸ Finset.mem_singleton_self q0)
    rcases hq0 with ⟨hq0O, hq0_pb, hq0_mod⟩
    have hir := (Finset.mem_filter.mp h2).1
    rcases Finset.mem_union.mp h1 with h12 | hU
    · rcases Finset.mem_union.mp h12 with hnu | hend
      · exact (Finset.mem_filter.mp hnu).2.2 ⟨q0, hq0_pb⟩ hq0O hq0_mod
      · exact (Finset.mem_filter.mp hend).2 (Finset.mem_filter.mpr ⟨hir, ⟨⟨q0, hq0_pb⟩, hq0_mod⟩⟩)
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2
        (Finset.mem_filter.mpr ⟨hir, ⟨⟨q0, hq0_pb⟩, hq0_mod⟩⟩)
  have hrho01_le_n01 : nuSet.card + endsUncov.card + e + rho1Set.card ≤
      (typeFiber 3 M O 0).card + M1.card := by
    have hunion_sub : ((nuSet ∪ endsUncov ∪ U_mem) ∪ rho1Set).image (a + ·) ⊆ typeFiber 3 M O 0 ∪ M1 := by
      rw [Finset.image_union]
      exact Finset.union_subset (Finset.Subset.trans hnu_to_n0 Finset.subset_union_left) hrho1_to_M01
    have hc := Finset.card_le_card hunion_sub
    have hdisj_M01 : Disjoint (typeFiber 3 M O 0) M1 := by
      rw [Finset.disjoint_left]; intro x h0 h1
      have h0' := (Finset.mem_filter.mp h0).2
      have hcard1 := (Finset.mem_filter.mp h1).2
      rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq_eq⟩
      have hqm := Finset.mem_filter.mp (hq_eq ▸ Finset.mem_singleton_self q)
      exact hqm.2 (congr_fun h0' ⟨q, hqm.1⟩)
    rw [Finset.card_image_of_injective _ (add_right_injective a),
      Finset.card_union_of_disjoint hdisj_rho1,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_nu_U, hdisj_Ue.symm⟩),
      Finset.card_union_of_disjoint hdisj_nu_e,
      Finset.card_union_of_disjoint hdisj_M01] at hc
    exact hc
  -- Compare H_act ≤ H and Opos_act ≤ nPlus
  have hH_le : (∑ p ∈ O, ((M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).card : ℤ)) ≤
      ∑ p ∈ O, (N'p p : ℤ) :=
    Finset.sum_le_sum (fun p hp => by exact_mod_cast hnz_le_N'p p hp)
  have hOpos_le : ((O.filter (fun p => (M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).Nonempty)).card : ℤ) ≤
      (O.filter (fun p => 1 ≤ N'p p)).card := by
    have hsub : O.filter (fun p => (M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).Nonempty) ⊆
        O.filter (fun p => 1 ≤ N'p p) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpO, hne⟩
      have h1 : 1 ≤ (M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).card := Finset.card_pos.mpr hne
      exact Finset.mem_filter.mpr ⟨hpO, le_trans h1 (hnz_le_N'p p hpO)⟩
    exact_mod_cast Finset.card_le_card hsub
  have hM_card_z : (M.card : ℤ) = (k : ℤ) - ((U.card : ℤ) - (e : ℤ)) := by
    have h1 := roughDeleted_card_members (by omega) hw.1
    have hT_le_k : T.card ≤ k := by
      have := Finset.card_le_card (show T ⊆ Finset.Icc a (a + k - 1) from fun t ht => by
        have := Finset.mem_Icc.mp (hw.1 ht); rw [Finset.mem_Icc]; omega)
      rw [Nat.card_Icc] at this; omega
    have h2 : M.card = k - T.card := h1
    rw [h2, hT_card_eq]
    omega
  -- Conclude all 3 inequalities of CubeGeomFeasible k!
  let rho0 := nuSet.card + endsUncov.card + e
  have hquad := two_mul_sub_sq_le_geomF (typeFiber 3 M O 0).card rho0 hrho0_le_n0
  have h1_ok : 2 * (k : ℤ) ≤ 2 * ((U.card : ℤ) - (e : ℤ)) + (∑ p ∈ O, (N'p p : ℤ)) +
      ((O.filter (fun p => 1 ≤ N'p p)).card : ℤ) + (((3 ^ (S.card + 1) - 1) / 2 : ℕ) : ℤ) + geomF rho0 := by
    linarith
  have h2_ok : (rho1Set.card : ℤ) + (rho0 : ℤ) ^ 2 ≤
      ((O.filter (fun p => 1 ≤ N'p p)).card : ℤ) + (((3 ^ (S.card + 1) - 1) / 2 : ℕ) : ℤ) := by
    have hrho0_z : (rho0 : ℤ) ≤ ((typeFiber 3 M O 0).card : ℤ) := by exact_mod_cast hrho0_le_n0
    have hrho01_z : (rho0 : ℤ) + (rho1Set.card : ℤ) ≤ ((typeFiber 3 M O 0).card : ℤ) + (M1.card : ℤ) := by
      exact_mod_cast hrho01_le_n01
    -- n0^2 - n0 ≥ rho0^2 - rho0 because n0 ≥ rho0 ≥ 0 (if rho0 = 0 and n0 = 0 both 0; if n0 ≥ 1 then n0 + rho0 ≥ 1!)
    have hdiff_sq : (rho0 : ℤ) ^ 2 - (rho0 : ℤ) ≤ ((typeFiber 3 M O 0).card : ℤ) ^ 2 - ((typeFiber 3 M O 0).card : ℤ) := by
      by_cases h0 : (typeFiber 3 M O 0).card = 0
      · have : rho0 = 0 := by omega
        simp [h0, this]
      · have hn0_1 : (1 : ℤ) ≤ ((typeFiber 3 M O 0).card : ℤ) := by omega
        nlinarith
    change (M1.card : ℤ) ≤ _ at hC2
    linarith
  have h3_ok : rho0 * (rho0 + 1) ≤ 2 * 3 ^ S.card := by
    have hmul : rho0 * (rho0 + 1) ≤ (typeFiber 3 M O 0).card * ((typeFiber 3 M O 0).card + 1) :=
      Nat.mul_le_mul hrho0_le_n0 (by omega)
    exact le_trans hmul (le_trans (Nat.le_add_right _ _) hKc)
  exact ⟨h1_ok, h2_ok, h3_ok⟩

/-- **100% Pure-Kernel Soundness of `geom.c` (`cubeGeom_sound`)**:
Every cube rough-deleted power window `(a, k, T)` with `k ≥ 4` and `a > k^3` satisfies `CubeGeomFeasible k`. -/
theorem cubeGeom_sound {a k : ℕ} {T : Finset ℕ}
    (hk : 4 ≤ k) (ha : k ^ 3 < a) (hw : IsRoughDeletedPowerWindow 3 a k T) :
    CubeGeomFeasible k :=
  ⟨fun p => (p.1 - a % p.1) % p.1, cubeGeomVec_sound hk ha hw⟩

/-- **Exact `exact.c` Soundness (`cubeExact_sound`, 100% Pure-Kernel Lean 4)**:
For cubes (`l = 3`), `LemmaXLocallyFeasible 3 k` holds for EVERY cube rough-deleted power window
with `k ≥ 4` and `a > k ^ 3` (direct specialization of `lemmaX_sound_for_rough_deleted`!). -/
theorem cubeExact_sound {a k : ℕ} {T : Finset ℕ}
    (hk : 4 ≤ k) (ha : k ^ 3 < a) (hw : IsRoughDeletedPowerWindow 3 a k T) :
    LemmaXLocallyFeasible 3 k :=
  lemmaX_sound_for_rough_deleted (by decide) (by omega) ha hw

private theorem prod_one_sub_eq_powerset_sum (S : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ S, (1 - f p) = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl (fun T hT => ?_)
        have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem hxT, Finset.prod_insert hxT, pow_succ]; ring
      · intro T1 h1 T2 h2 heq
        have hx1 : x ∉ T1 := fun h => hx (Finset.mem_powerset.mp h1 h)
        have hx2 : x ∉ T2 := fun h => hx (Finset.mem_powerset.mp h2 h)
        simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using congr_arg (fun U => U.erase x) heq
    · rw [Finset.disjoint_left]; intro U h1 h2
      rcases Finset.mem_image.mp h2 with ⟨T, _, rfl⟩
      exact hx (Finset.mem_powerset.mp h1 (Finset.mem_insert_self x T))

private theorem prod_primes_dvd_iff :
    ∀ (T : Finset ℕ) (n : ℕ), (∀ p ∈ T, Nat.Prime p) →
      ((∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n) := by
  intro T n
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hT_pr
    have hxp := hT_pr x (Finset.mem_insert_self x s)
    have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => hT_pr p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hx]
    have hcop : Nat.Coprime x (∏ p ∈ s, p) := Nat.Coprime.prod_right (fun p hp =>
      (Nat.coprime_primes hxp (hsp p hp)).mpr (fun h => hx (h ▸ hp)))
    have hiff : x * (∏ p ∈ s, p) ∣ n ↔ x ∣ n ∧ (∏ p ∈ s, p) ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hiff, ih hsp]; simp only [Finset.mem_insert, forall_eq_or_imp]

/-- **Inclusion-Exclusion Sieve on Consecutive Windows (`inner_primes_le_sieve`)**:
For any finite nonempty set `P` of primes all `< a`, the number of interior primes `T` in `[a + 1, b - 1]`
satisfies `(T.card : ℝ) < (∏ p ∈ P, (1 - 1 / (p : ℝ))) * (k - 2) + 2 ^ P.card`. -/
theorem inner_primes_le_sieve {a b k : ℕ} {P : Finset ℕ}
    (hk : 4 ≤ k) (hk_eq : k = b - a + 1) (hP_pos : 1 ≤ P.card)
    (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_lt : ∀ p ∈ P, p < a) :
    (((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card : ℝ) <
      (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * ((k - 2 : ℕ) : ℝ) + ((2 ^ P.card : ℕ) : ℝ) := by
  let cop : ℕ → Finset ℕ := fun X => (Finset.Icc 1 X).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)
  let innerCop := (Finset.Icc (a + 1) (b - 1)).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)
  have hsub_T : (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime ⊆ innerCop := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hI, hq_pr⟩
    rw [Finset.mem_Icc] at hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hI, fun p hp hpd => ?_⟩
    rcases hq_pr.eq_one_or_self_of_dvd p hpd with rfl | rfl
    · exact absurd (hP_prime 1 hp).two_le (by decide)
    · have := hP_lt p hp; omega
  have hcard_le : ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card ≤ innerCop.card :=
    Finset.card_le_card hsub_T
  have hpart : cop (b - 1) = cop a ∪ innerCop := by
    ext n; simp only [cop, innerCop, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hcop⟩
      by_cases hna : n ≤ a
      · exact Or.inl ⟨⟨h1, hna⟩, hcop⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hcop⟩
    · rintro (⟨⟨h1, h2⟩, hcop⟩ | ⟨⟨h1, h2⟩, hcop⟩) <;> exact ⟨⟨by omega, by omega⟩, hcop⟩
  have hdisj : Disjoint (cop a) innerCop := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hinner_eq : (innerCop.card : ℝ) = ((cop (b - 1)).card : ℝ) - ((cop a).card : ℝ) := by
    have h1 : (cop (b - 1)).card = (cop a).card + innerCop.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    have h2 : ((cop (b - 1)).card : ℝ) = ((cop a).card : ℝ) + (innerCop.card : ℝ) := by exact_mod_cast h1
    linarith
  have hup := card_coprime_Icc_lt hP_pos hP_prime (b - 1)
  have hlo : (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * (a : ℝ) - ((2 ^ (P.card - 1) : ℕ) : ℝ) ≤
      ((cop a).card : ℝ) := by
    let ind : ℕ → ℝ := fun n => if ∀ p ∈ P, ¬ p ∣ n then 1 else 0
    have hind : ∀ n : ℕ, ind n = ∑ T ∈ P.powerset,
        (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then (1 : ℝ) else 0) := by
      intro n
      have h1 : ind n = ∏ p ∈ P, ((1 : ℝ) - if p ∣ n then (1 : ℝ) else 0) := by
        dsimp only [ind]
        by_cases hall : ∀ p ∈ P, ¬ p ∣ n
        · rw [ite_eq_left hall]; symm
          exact Finset.prod_eq_one (f := fun p => (1 : ℝ) - if p ∣ n then (1 : ℝ) else 0)
            (fun p hp => by simp [hall p hp])
        · rw [ite_eq_right hall]; push Not at hall; rcases hall with ⟨p, hpP, hpn⟩; symm
          exact Finset.prod_eq_zero (f := fun p => (1 : ℝ) - if p ∣ n then (1 : ℝ) else 0)
            hpP (by simp [hpn])
      rw [h1, prod_one_sub_eq_powerset_sum]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      congr 1
      have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp => hP_prime p (Finset.mem_powerset.mp hT hp)
      have hprod_dvd_iff := prod_primes_dvd_iff T n hT_pr
      by_cases hd : (∏ p ∈ T, p) ∣ n
      · rw [ite_eq_left hd]; exact Finset.prod_eq_one (fun p hp => by simp [(hprod_dvd_iff.mp hd) p hp])
      · rw [ite_eq_right hd]
        have hnot : ¬ ∀ p ∈ T, p ∣ n := fun h => hd (hprod_dvd_iff.mpr h)
        push Not at hnot; rcases hnot with ⟨p, hpT, hnp⟩
        exact Finset.prod_eq_zero hpT (by simp [hnp])
    have hcard_a : ((cop a).card : ℝ) =
        ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ((a / ∏ p ∈ T, p : ℕ) : ℝ) := by
      have h1 : ((cop a).card : ℝ) = ∑ n ∈ Finset.Icc 1 a, ind n := by simp [cop, ind]
      rw [h1]; simp_rw [hind]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      rw [← Finset.mul_sum]; congr 1
      have hd_pos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hP_prime p (Finset.mem_powerset.mp hT hp)).pos)
      have hcnt : ((Finset.Icc 1 a).filter (fun n => (∏ p ∈ T, p) ∣ n)).card = a / (∏ p ∈ T, p) := by
        by_cases ha0 : a = 0
        · subst ha0; simp
        · simpa using card_multiples_Icc hd_pos le_rfl (by omega : 1 ≤ a)
      rw [← hcnt]; simp
    have hmain_a : (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * (a : ℝ) =
        ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ((a : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
      rw [prod_one_sub_eq_powerset_sum P (fun p => (1 : ℝ) / (p : ℝ)), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]; ring
    rw [hcard_a, hmain_a]
    have hdiff_le :
        (∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ((a : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))) -
        (∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ((a / ∏ p ∈ T, p : ℕ) : ℝ)) ≤
        ((2 ^ (P.card - 1) : ℕ) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hcard_even : (P.powerset.filter (fun T => Even T.card)).card = 2 ^ (P.card - 1) := by
        have htot := Finset.card_filter_add_card_filter_not (s := P.powerset) (p := fun T => Even T.card)
        rw [Finset.card_powerset] at htot
        have hodd_eq : (P.powerset.filter (fun T => ¬ Even T.card)).card = 2 ^ (P.card - 1) := by
          have heq : P.powerset.filter (fun T => ¬ Even T.card) = P.powerset.filter (fun T => Odd T.card) := by
            ext T; simp [Nat.not_even_iff_odd]
          rw [heq]
          -- Reuse card_odd_subsets idea via Finset.card_bij with element x0 ∈ P
          obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
          have hbij : (P.powerset.filter (fun T => Odd T.card)).card = (P.erase x0).powerset.card := by
            refine Finset.card_bij (fun T _ => T.erase x0) ?_ ?_ ?_
            · intro T hT; rw [Finset.mem_powerset]; intro y hy
              rw [Finset.mem_erase] at hy ⊢; exact ⟨hy.1, Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hy.2⟩
            · intro T1 h1 T2 h2 heq
              have ho1 := (Finset.mem_filter.mp h1).2; have ho2 := (Finset.mem_filter.mp h2).2
              by_cases hx1 : x0 ∈ T1 <;> by_cases hx2 : x0 ∈ T2
              · rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, heq]
              · exfalso; have h1' := (Finset.card_erase_add_one hx1).symm
                rw [heq, Finset.erase_eq_of_notMem hx2] at h1'; rcases ho1 with ⟨m, _⟩; rcases ho2 with ⟨n, _⟩; omega
              · exfalso; have h2' := (Finset.card_erase_add_one hx2).symm
                rw [← heq, Finset.erase_eq_of_notMem hx1] at h2'; rcases ho1 with ⟨m, _⟩; rcases ho2 with ⟨n, _⟩; omega
              · rw [Finset.erase_eq_of_notMem hx1, Finset.erase_eq_of_notMem hx2] at heq; exact heq
            · intro U hU
              have hUsub := Finset.mem_powerset.mp hU
              have hxU : x0 ∉ U := fun h => (Finset.mem_erase.mp (hUsub h)).1 rfl
              have hUS : U ⊆ P := Finset.Subset.trans hUsub (Finset.erase_subset x0 P)
              by_cases ho : Odd U.card
              · exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUS, ho⟩, Finset.erase_eq_of_notMem hxU⟩
              · rcases Nat.not_odd_iff_even.mp ho with ⟨m, hm⟩
                exact ⟨insert x0 U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx0 hUS),
                  by rw [Finset.card_insert_of_notMem hxU]; exact ⟨m, by omega⟩⟩, Finset.erase_insert hxU⟩
          rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem hx0]
        have h2pow : 2 ^ P.card = 2 ^ (P.card - 1) + 2 ^ (P.card - 1) := by
          have : P.card = (P.card - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_two]
        omega
      have hE_eq : ((2 ^ (P.card - 1) : ℕ) : ℝ) = ∑ T ∈ P.powerset, if Even T.card then (1 : ℝ) else 0 := by
        rw [← hcard_even]; simp
      rw [hE_eq]
      refine Finset.sum_le_sum (fun T hT => ?_)
      set d := ∏ p ∈ T, p
      have hd_pos_nat : 0 < d := Finset.prod_pos (fun p hp => (hP_prime p (Finset.mem_powerset.mp hT hp)).pos)
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
      have hr0 : 0 ≤ (a : ℝ) / (d : ℝ) - ((a / d : ℕ) : ℝ) := by
        rw [sub_nonneg, le_div_iff₀ hd_pos]
        have : (d : ℝ) * ((a / d : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.mul_div_le a d
        linarith
      have hr1 : (a : ℝ) / (d : ℝ) - ((a / d : ℕ) : ℝ) ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
        have hdiv := Nat.div_add_mod a d
        have hmod := Nat.mod_lt a hd_pos_nat
        have h2 : a ≤ d * (a / d + 1) := by rw [mul_add, mul_one]; omega
        have h2r : (a : ℝ) ≤ (d : ℝ) * (((a / d : ℕ) : ℝ) + 1) := by exact_mod_cast h2
        linarith
      have hfac : (-1 : ℝ) ^ T.card * ((a : ℝ) / (d : ℝ)) - (-1 : ℝ) ^ T.card * ((a / d : ℕ) : ℝ) =
          (-1 : ℝ) ^ T.card * ((a : ℝ) / (d : ℝ) - ((a / d : ℕ) : ℝ)) := by ring
      rw [hfac]
      by_cases hev : Even T.card
      · rw [ite_eq_left hev, hev.neg_one_pow, one_mul]; exact hr1
      · rw [ite_eq_right hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; linarith
    linarith
  have hb1_sub_a : ((b - 1 : ℕ) : ℝ) - (a : ℝ) = ((k - 2 : ℕ) : ℝ) := by
    have h1 : b - 1 = a + (k - 2) := by omega
    rw [h1, Nat.cast_add]; ring
  have h2pow : ((2 ^ (P.card - 1) : ℕ) : ℝ) + ((2 ^ (P.card - 1) : ℕ) : ℝ) = ((2 ^ P.card : ℕ) : ℝ) := by
    have : 2 ^ (P.card - 1) + 2 ^ (P.card - 1) = 2 ^ P.card := by
      have h1 : P.card = (P.card - 1) + 1 := by omega
      conv_rhs => rw [h1, pow_succ, mul_two]
    exact_mod_cast this
  have hcard_r : (((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card : ℝ) ≤ (innerCop.card : ℝ) := by
    exact_mod_cast hcard_le
  have hdiff_main : (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * ((b - 1 : ℕ) : ℝ) -
      (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * (a : ℝ) =
      (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * ((k - 2 : ℕ) : ℝ) := by
    rw [← mul_sub, hb1_sub_a]
  linarith

/-- **Pure-Kernel Soundness of `count_bound.py` (`CubeCountExcludes k`)**:
Pure arithmetic exclusion predicate: there exist `S ⊆ primesBelowFinset k` and sieve primes
`P ⊆ primesBelowFinset 50` (`1 ≤ P.card`) such that every `D ≤ dmax30030 k` below the
inclusion-exclusion sieve bound violates `2 * D ≥ V_S(k)`. -/
def CubeCountExcludes (k : ℕ) : Prop :=
  ∃ (S P : Finset ℕ), S ⊆ primesBelowFinset k ∧ 1 ≤ P.card ∧ P ⊆ primesBelowFinset 50 ∧
    ∀ D : ℕ, D ≤ dmax30030 k →
      (D : ℝ) < (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * ((k - 2 : ℕ) : ℝ) + ((2 ^ P.card : ℕ) : ℝ) →
      2 * (D : ℤ) <
        2 * (k : ℤ) - (∑ p ∈ primesBelowFinset k \ S, (gamma3 p k : ℤ)) -
        ((primesBelowFinset k \ S).card : ℤ) - (((3 ^ (S.card + 1) + 1) / 2 : ℕ) : ℤ)

theorem cubeCount_excludes_sound {a b k : ℕ} (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1) (hk14 : 14 ≤ k) (ha : k ^ 3 < a)
    (hcert : CubeCountExcludes k) :
    ¬ IsPerfectPower 3 (compositeProd a b) := by
  intro hpow
  rcases hcert with ⟨S, P, _, hP_pos, hP_sub, hexcl⟩
  have hw := compositeBlock_to_roughDeletedWindow hblk hk_eq
    (by have : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k; omega) hpow
  let T := (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime
  have hD_30030 : T.card ≤ dmax30030 k := roughDeleted_le_dmax30030 hk14 hw
  have hP_pr : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_primesBelowFinset.mp (hP_sub hp)).2
  have hP_lt_a : ∀ p ∈ P, p < a := by
    intro p hp
    have hp50 : p < 50 := (mem_primesBelowFinset.mp (hP_sub hp)).1
    have h64 : 14 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk14 3
    omega
  have hD_sieve := inner_primes_le_sieve (by omega) hk_eq hP_pos hP_pr hP_lt_a
  have hV := lemmaC_cube_V (S := S) (by omega) ha hw
  have hlt := hexcl T.card hD_30030 hD_sieve
  change 2 * (k : ℤ) - (∑ p ∈ primesBelowFinset k \ S, (gamma3 p k : ℤ)) -
    ((primesBelowFinset k \ S).card : ℤ) - (((3 ^ (S.card + 1) + 1) / 2 : ℕ) : ℤ) ≤ 2 * (T.card : ℤ) at hV
  omega

/-- **Exact Lemma W(a) Size-Bound Exclusion Predicate (`SizeBoundExcludes l k`)**:
There exist `S ⊆ primesBelowFinset k`, sieve primes `P ⊆ primesBelowFinset 50`, and collision
budget `R_ub` validly bounding `collisionCount l M O` such that NO `t`-element set `U` of positive
integers coprime to `S` (`t = k - D - |O| - R_ub`) can have `∏ u ∈ U, u ∣ ∏ p ∈ O, p^{v_p((k-1)!)}`.
(This is the exact mathematical content of Lemma W(a) verified by `size_bound.py`!) -/
def SizeBoundExcludes (l k : ℕ) : Prop :=
  ∃ (S P : Finset ℕ) (R_ub : ℕ),
    S ⊆ primesBelowFinset k ∧ 1 ≤ P.card ∧ P ⊆ primesBelowFinset 50 ∧
    (∀ (m : ℕ) (M : Finset ℕ), [NeZero l] → k ^ l < m →
      (∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1) →
      (∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) →
      collisionCount l M (primesBelowFinset k \ S) ≤ R_ub) ∧
    ∀ D : ℕ, D ≤ dmax30030 k →
      (D : ℝ) < (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * ((k - 2 : ℕ) : ℝ) + ((2 ^ P.card : ℕ) : ℝ) →
      ∀ U : Finset ℕ,
        (k - D) - ((primesBelowFinset k \ S).card + R_ub) ≤ U.card →
        (∀ u ∈ U, 0 < u) →
        (∀ u ∈ U, ∀ q, Nat.Prime q → q ∉ primesBelowFinset k \ S → ¬ q ∣ u) →
        ¬ (∏ u ∈ U, u ∣ ∏ p ∈ primesBelowFinset k \ S, p ^ (k - 1).factorial.factorization p)

theorem sizeBound_excludes_sound {a b l k : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1) (hk14 : 14 ≤ k) (ha : k ^ l < a)
    (hcert : SizeBoundExcludes l k) :
    ¬ IsPerfectPower l (compositeProd a b) := by
  intro hpow
  have : NeZero l := ⟨by omega⟩
  rcases hcert with ⟨S, P, R_ub, _, hP_pos, hP_sub, hR_valid, hexcl⟩
  have hw := compositeBlock_to_roughDeletedWindow hblk hk_eq
    (by have : k ≤ k ^ l := Nat.le_self_pow (by omega) k; omega) hpow
  let T := (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime
  let M := Finset.Icc a (a + k - 1) \ T
  have hm1 : 1 ≤ a := by have := pow_pos (by omega : 0 < k) l; omega
  have hM_win : ∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1 := fun x hx => Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  have hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p := roughDeleted_rough_dvd hm1 hw
  have hD_30030 : T.card ≤ dmax30030 k := roughDeleted_le_dmax30030 hk14 hw
  have hP_pr : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_primesBelowFinset.mp (hP_sub hp)).2
  have hP_lt_a : ∀ p ∈ P, p < a := by
    intro p hp
    have hp50 : p < 50 := (mem_primesBelowFinset.mp (hP_sub hp)).1
    have h64 : 14 ^ 3 ≤ k ^ l := le_trans (Nat.pow_le_pow_left hk14 3) (Nat.pow_le_pow_right (by omega) hl)
    omega
  have hD_sieve := inner_primes_le_sieve (by omega) hk_eq hP_pos hP_pr hP_lt_a
  have hR_le : collisionCount l M (primesBelowFinset k \ S) ≤ R_ub := hR_valid a M ha hM_win hM_rough
  obtain ⟨U, hU_card, hU_pos, hU_cop, hU_dvd⟩ := lemmaW_mult (S := S) hl (by omega) ha hM_win hR_le
  have hM_card : M.card = k - T.card := roughDeleted_card_members (by omega) hw.1
  rw [hM_card] at hU_card
  have hU_card' : (k - T.card) - ((primesBelowFinset k \ S).card + R_ub) ≤ U.card := by omega
  exact hexcl T.card hD_30030 hD_sieve U hU_card' hU_pos hU_cop hU_dvd

/-! ## 5. Superseded Phase-5 certificate interface bypassed in `Phase5CubeExactAndZeroCert.lean` -/

/-- **Deprecated / superseded interface** (retained only for archival compatibility with intermediate
staging): the compared proofs bypass `IrreducibleComputeCertHyp` via pure-kernel finite computations
and `AtomicLiteratureHyp`-dependent analytic tails in `Phase5CubeExactAndZeroCert.lean`, so no paper
claim binds to `IrreducibleComputeCertHyp`.
Use `phase45BaseHyp_of_literature` and `theorem1_unique_composite_power_from_literature` instead. -/
structure IrreducibleComputeCertHyp : Prop where
  /-- `exact.c`: no cube rough-deleted power window is locally feasible for `6 ≤ k ≤ 23`. -/
  cubeExact_infeasible_6_to_23 :
    ∀ k : ℕ, 6 ≤ k → k ≤ 23 → ¬ LemmaXLocallyFeasible 3 k
  /-- `geom.c`: no cube residue vector satisfies the signed `geomF` inequalities for `24 ≤ k ≤ 54`. -/
  cubeGeom_infeasible_24_to_54 :
    ∀ k : ℕ, 24 ≤ k → k ≤ 54 → ¬ CubeGeomFeasible k
  /-- `count_bound.py`: `V(k) > 2 D^*(k)` for all `55 ≤ k ≤ 99,999`. -/
  cubeCount_infeasible_55_to_99999 :
    ∀ k : ℕ, 55 ≤ k → k ≤ 99999 → CubeCountExcludes k
  /-- `size_bound.py` (`l = 4`): Lemma W(a) fails for all `2185 ≤ k ≤ 99,999`. -/
  sizeBound_four_2185_to_99999 :
    ∀ k : ℕ, 2185 ≤ k → k ≤ 99999 → SizeBoundExcludes 4 k
  /-- `size_bound.py` (odd prime `q ≥ 5`): Lemma W(a) fails for all `319 ≤ k ≤ 99,999`. -/
  sizeBound_odd_ge5_319_to_99999 :
    ∀ q k : ℕ, Nat.Prime q → 5 ≤ q → 319 ≤ k → k ≤ 99999 → SizeBoundExcludes q k

/-! ## 6. Complete Assembly of `(H2)`, `(H3)`, `(H4)`, `Phase45BaseHyp`, & Headline Theorem 1! -/

private theorem dusart_tail_of_lit (hLit : AtomicLiteratureHyp) :
    ∀ k : ℕ, 100000 ≤ k →
      ((primesBelowFinset k).card : ℝ) ≤ ((k : ℝ) / Real.log k) * (1 + 3 / (2 * Real.log k)) := by
  intro k hk
  have hsub : primesBelowFinset k ⊆ primesBelowFinset (k + 1) := by
    intro p hp; rcases mem_primesBelowFinset.mp hp with ⟨h1, h2⟩
    exact mem_primesBelowFinset.mpr ⟨by omega, h2⟩
  have hcard : ((primesBelowFinset k).card : ℝ) ≤ ((primesBelowFinset (k + 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hdus := hLit.dusart_2010_thm6_9 k (by omega)
  have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hfrac : 1 + 1.2762 / Real.log (k : ℝ) ≤ 1 + 3 / (2 * Real.log (k : ℝ)) := by
    have : 1.2762 / Real.log (k : ℝ) ≤ 1.5 / Real.log (k : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hlk_pos.le
    have heq : 1.5 / Real.log (k : ℝ) = 3 / (2 * Real.log (k : ℝ)) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ (k : ℝ) / Real.log k)
  linarith

/-- **Deprecated / superseded** intermediate assembly (`h2_cubes_from_atomic`): superseded by
`h2_cubes_from_literature` in `Phase5CubeExactAndZeroCert.lean`, which eliminates `IrreducibleComputeCertHyp`. -/
theorem h2_cubes_from_atomic (hLit : AtomicLiteratureHyp) (hCert : IrreducibleComputeCertHyp)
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
    exact hCert.cubeExact_infeasible_6_to_23 k hk6 hk23 (cubeExact_sound (by omega) ha_gt hw)
  · by_cases hk54 : k ≤ 54
    · have hw := compositeBlock_to_roughDeletedWindow hblk rfl
        (by have : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k; omega) hpow
      exact hCert.cubeGeom_infeasible_24_to_54 k (by omega) hk54 (cubeGeom_sound (by omega) ha_gt hw)
    · by_cases hk99999 : k ≤ 99999
      · exact cubeCount_excludes_sound hblk rfl (by omega) ha_gt
          (hCert.cubeCount_infeasible_55_to_99999 k (by omega) hk99999) hpow
      · exact tail_exclusion_ge_100000 hLit.montgomery_vaughan_1973 (dusart_tail_of_lit hLit)
          (by decide) hblk rfl (by omega) ha_gt hpow

/-- **Deprecated / superseded** intermediate assembly (`h3_fourth_powers_from_atomic`): superseded by
`h3_fourth_powers_from_literature` in `Phase5CubeExactAndZeroCert.lean`, which eliminates `IrreducibleComputeCertHyp`. -/
theorem h3_fourth_powers_from_atomic (hLit : AtomicLiteratureHyp) (hCert : IrreducibleComputeCertHyp)
    {a b : ℕ} (hblk : IsCompositeBlock a b) (hpow : IsPerfectPower 4 (compositeProd a b)) :
    b - a + 1 ≤ 2184 := by
  by_contra hgt
  push Not at hgt
  let k := b - a + 1
  have hne49 : ¬ (a = 4 ∧ b = 9) := by rintro ⟨rfl, rfl⟩; omega
  have ha_gt : k ^ 4 < a := h1_large_start_from_atomic hLit (by decide) hblk hne49 hpow
  by_cases hk99999 : k ≤ 99999
  · exact sizeBound_excludes_sound (by decide) hblk rfl (by omega) ha_gt
      (hCert.sizeBound_four_2185_to_99999 k (by omega) hk99999) hpow
  · exact tail_exclusion_ge_100000 hLit.montgomery_vaughan_1973 (dusart_tail_of_lit hLit)
      (by decide) hblk rfl (by omega) ha_gt hpow

/-- **Deprecated / superseded** intermediate assembly (`h4_primes_from_atomic`): superseded by
`h4_primes_from_literature` in `Phase5CubeExactAndZeroCert.lean`, which eliminates `IrreducibleComputeCertHyp`. -/
theorem h4_primes_from_atomic (hLit : AtomicLiteratureHyp) (hCert : IrreducibleComputeCertHyp)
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
    by_cases hk99999 : k ≤ 99999
    · exact sizeBound_excludes_sound (by omega) hblk rfl (by omega) ha_gt
        (hCert.sizeBound_odd_ge5_319_to_99999 q k hq hq5 (by omega) hk99999) hpow
    · exact tail_exclusion_ge_100000 hLit.montgomery_vaughan_1973 (dusart_tail_of_lit hLit)
        (by omega) hblk rfl (by omega) ha_gt hpow
  -- Now prove 9 ≤ k (which also gives q ≤ 109 via pure-kernel `h4_exponent_le_109_of_span_7_to_318`!)
  have hk9 : 9 ≤ k := by
    by_contra hk8
    push Not at hk8
    by_cases hk7 : 7 ≤ k
    · -- k ∈ {7, 8}: pure-kernel exponent bound gives q ≤ 109, then unconditional Theorem 4 excludes!
      have hq109 : q ≤ 109 := h4_exponent_le_109_of_span_7_to_318 hblk rfl hk7 hk318 (by omega) ha_gt hpow
      exact theorem4_unconditional hblk rfl (Or.inr ⟨hq, hq5, hq109, by omega, hk318⟩) ha_gt hpow
    · -- k = 6: if q ≤ 109, Theorem 4 excludes; if q ≥ 110, D ≤ 2 -> Erdős–Selfridge / Saradha–Shorey!
      have hk_eq6 : k = 6 := by omega
      by_cases hq109 : q ≤ 109
      · exact theorem4_unconditional hblk rfl (Or.inr ⟨hq, hq5, hq109, by omega, hk318⟩) ha_gt hpow
      · have hab : a < b := hblk.2.2
        have ha4 : 4 ≤ a := hblk.1.four_le
        have hb_eq : b = a + 5 := by omega
        let T := (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime
        have hT_le2 : T.card ≤ 2 := by
          have := inner_primes_card_le_half (a := a) (k := 6) ha4 (by decide)
          have heq : a + 6 - 2 = b - 1 := by omega
          rw [heq] at this; omega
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

/-- **Deprecated / superseded** intermediate assembly (`phase45BaseHyp_of_atomic`): superseded by
`phase45BaseHyp_of_literature` in `Phase5CubeExactAndZeroCert.lean`, which derives all five fields
of `Phase45BaseHyp` solely from `AtomicLiteratureHyp` with zero compute certificates. -/
theorem phase45BaseHyp_of_atomic (hLit : AtomicLiteratureHyp) (hCert : IrreducibleComputeCertHyp) :
    Phase45BaseHyp where
  phase4_lower_bound_R := fun _ _ _ hl hblk hne hpow =>
    h1_large_start_from_atomic hLit hl hblk hne hpow
  phase5_thm1_cubes := fun _ _ hblk hpow =>
    h2_cubes_from_atomic hLit hCert hblk hpow
  phase5_thm2_span_four := fun _ _ hblk hpow =>
    h3_fourth_powers_from_atomic hLit hCert hblk hpow
  phase5_thm2_3_primes := fun _ _ _ hq hq5 hblk hpow =>
    h4_primes_from_atomic hLit hCert hq hq5 hblk hpow
  span4_no_fourth_power := fun a hblk =>
    h5_span4_no_fourth_power hLit a hblk

/-- **Deprecated / superseded** intermediate headline theorem (`theorem1_unique_composite_power_from_atomic`):
superseded by `theorem1_unique_composite_power_from_literature` in `Phase5CubeExactAndZeroCert.lean`,
which depends solely on `AtomicLiteratureHyp` with zero compute certificates. -/
theorem theorem1_unique_composite_power_from_atomic
    (hLit : AtomicLiteratureHyp) (hCert : IrreducibleComputeCertHyp)
    {a b l : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 :=
  theorem5_unique_composite_power_from_phase45 (phase45BaseHyp_of_atomic hLit hCert) hl hblk

end ConsecutiveComposites
