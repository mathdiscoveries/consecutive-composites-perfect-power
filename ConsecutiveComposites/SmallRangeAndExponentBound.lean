module

public import ConsecutiveComposites.CollisionAndCountLemmas
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Pure-Kernel Finite Discharges for (H1) Steps 2, 5, 6 and (H4) Exponent Bound (`q ≤ 109`)

Formalizes **100% unconditionally** in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`,
standard 3 axioms only):
1. **Pratt Primality Verifier (`prime_of_prattCert`)** and **Step 2 35-Prime Chain
   (`prime_in_third_half_le_11400000`)**: for every `22 ≤ b < 11,400,000`, there exists a prime
   `p` with `b < 3 * p` and `2 * p ≤ b`, eliminating Step 2's 11.4M external computation.
2. **Step 6 Small-Block Exhaustion (`unique_composite_power_le_2102`)**: extends
   `unique_composite_power_le_500` in `DefsAndWitnesses.lean` to all `b ≤ 2102` using the
   exact same covering-prime interval merge + `smallWitnessPrimes`, eliminating Step 6's
   external computation.
3. **Step 5 Small-Span Upper Bound (`h1_step5_bound_2102`)**: for any `k`-smooth composite
   block `(a, b)` with `6 ≤ k ≤ 199`, `b ≤ 2102` (via `erdos_deletion_bound` + `dmax210`),
   eliminating Step 5's external computation.
4. **(H4) Exponent Bound (`h4_exponent_le_109_of_span_7_to_318`)**: for every composite block
   `(a, b)` of span `7 ≤ k ≤ 318` with `a > k ^ q` and prime `q ≥ 5`, if `compositeProd a b`
   is a perfect `q`-th power then `q ≤ 109`, eliminating `expo_bound.py` and `recompute.py`'s
   exponent bound completely.
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Pratt Primality Certificate Verifier & Step 2 35-Prime Chain (`b < 11,400,000`) -/

/-- Structural-fuel binary modular exponentiation `a ^ e % m` (zero `WellFounded.fix`). -/
def prattPowModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | _ + 1, _, 0, m => 1 % m
  | fuel + 1, a, e + 1, m =>
    let half := prattPowModFuel fuel ((a * a) % m) ((e + 1) / 2) m
    if (e + 1) % 2 = 1 then (half * (a % m)) % m else half

theorem prattPowModFuel_eq_pow_mod :
    ∀ (fuel a e m : ℕ), e < 2 ^ fuel → prattPowModFuel fuel a e m = a ^ e % m
  | 0, a, e, m, h => by
    have he0 : e = 0 := by simpa using h
    subst he0; simp [prattPowModFuel]
  | fuel + 1, a, 0, m, _ => by simp [prattPowModFuel]
  | fuel + 1, a, e + 1, m, h => by
    simp only [prattPowModFuel]
    have he2 : (e + 1) / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
      omega
    rw [prattPowModFuel_eq_pow_mod fuel ((a * a) % m) ((e + 1) / 2) m he2]
    have hpow_mod : ((a * a) % m) ^ ((e + 1) / 2) % m = (a * a) ^ ((e + 1) / 2) % m :=
      (Nat.pow_mod (a * a) ((e + 1) / 2) m).symm
    rw [hpow_mod]
    have hsq : (a * a) ^ ((e + 1) / 2) = a ^ (2 * ((e + 1) / 2)) := by
      rw [← sq, ← pow_mul]
    rw [hsq]
    split_ifs with hodd
    · have hexp : e + 1 = 2 * ((e + 1) / 2) + 1 := by omega
      conv_rhs => rw [hexp, pow_succ, Nat.mul_mod]
    · have hexp : e + 1 = 2 * ((e + 1) / 2) := by omega
      conv_rhs => rw [hexp]

/-- Repeatedly divide `n` by `q` up to `fuel` times. -/
def divOutFuel : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | fuel + 1, n, q =>
    if q ≤ 1 then n
    else if n % q = 0 then divOutFuel fuel (n / q) q else n

theorem divOutFuel_dvd_factors :
    ∀ (fuel n q : ℕ), ∃ e : ℕ, n = divOutFuel fuel n q * q ^ e
  | 0, n, _ => ⟨0, by simp [divOutFuel]⟩
  | fuel + 1, n, q => by
    unfold divOutFuel
    split_ifs with hq1 hdvd
    · exact ⟨0, by simp⟩
    · rcases divOutFuel_dvd_factors fuel (n / q) q with ⟨e, he⟩
      refine ⟨e + 1, ?_⟩
      have hmul : (n / q) * q = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
      rw [pow_succ, ← mul_assoc, ← he, hmul]
    · exact ⟨0, by simp⟩

/-- Divide out all primes in `qs` from `n`. If the result is `1`, every prime factor of `n` is in `qs`. -/
def divOutList (fuel : ℕ) : ℕ → List ℕ → ℕ
  | n, [] => n
  | n, q :: qs => divOutList fuel (divOutFuel fuel n q) qs

theorem prime_dvd_mem_of_divOutList_eq_one (fuel : ℕ) :
    ∀ (qs : List ℕ) (n : ℕ), (∀ q ∈ qs, Nat.Prime q) →
      divOutList fuel n qs = 1 → ∀ r, Nat.Prime r → r ∣ n → r ∈ qs
  | [], n, _, h1, r, hr, hrdvd => by
    simp only [divOutList] at h1
    subst h1
    exact absurd (Nat.le_of_dvd (by decide) hrdvd) (by have := hr.two_le; omega)
  | q :: qs, n, hqs, h1, r, hr, hrdvd => by
    simp only [divOutList] at h1
    rcases divOutFuel_dvd_factors fuel n q with ⟨e, he⟩
    rw [he] at hrdvd
    rcases hr.dvd_mul.mp hrdvd with hrem | hpow
    · exact List.mem_cons_of_mem q
        (prime_dvd_mem_of_divOutList_eq_one fuel qs _
          (fun x hx => hqs x (List.mem_cons_of_mem q hx)) h1 r hr hrem)
    · have hrq : r ∣ q := hr.dvd_of_dvd_pow hpow
      have hqp : Nat.Prime q := hqs q List.mem_cons_self
      have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq
      exact heq ▸ List.mem_cons_self

/-- Core Pratt primality theorem: if `3 ≤ p < 2^24`, every prime factor of `p - 1` is in `qs`,
`a ^ (p - 1) ≡ 1 (mod p)`, and `a ^ ((p - 1) / q) ≢ 1 (mod p)` for all `q ∈ qs`, then `Nat.Prime p`. -/
theorem prime_of_prattCert {p a : ℕ} {qs : List ℕ}
    (hp3 : 3 ≤ p) (hp_lt : p < 2 ^ 24)
    (hqs_prime : ∀ q ∈ qs, Nat.Prime q)
    (hdiv1 : divOutList 24 (p - 1) qs = 1)
    (hfermat : prattPowModFuel 24 a (p - 1) p = 1)
    (hprim : qs.all (fun q => decide (prattPowModFuel 24 a ((p - 1) / q) p ≠ 1)) = true) :
    Nat.Prime p := by
  haveI : NeZero p := ⟨by omega⟩
  have h1_lt_p : 1 < p := by omega
  have ha_pow : ((a : ZMod p)) ^ (p - 1) = 1 := by
    have hmod : a ^ (p - 1) % p = 1 % p := by
      rw [← prattPowModFuel_eq_pow_mod 24 a (p - 1) p (by omega), hfermat, Nat.mod_eq_of_lt h1_lt_p]
    have hcast := (ZMod.natCast_eq_natCast_iff' (a ^ (p - 1)) 1 p).mpr hmod
    simpa using hcast
  -- Since (a : ZMod p) ^ (p - 1) = 1 with p - 1 ≥ 1, a is a unit in ZMod p
  let u : (ZMod p)ˣ :=
    { val := (a : ZMod p)
      inv := (a : ZMod p) ^ (p - 2)
      val_inv := by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]; exact ha_pow
      inv_val := by rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]; exact ha_pow }
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext; simpa [u] using ha_pow
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hord_pos : 0 < orderOf u := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, zero_dvd_iff] at hord_dvd; omega)
    have hord_le : orderOf u ≤ p - 1 := Nat.le_of_dvd (by omega) hord_dvd
    have hquot_gt1 : 1 < (p - 1) / orderOf u := by
      have hm := Nat.mul_div_cancel' hord_dvd
      by_contra hle
      have h1 : (p - 1) / orderOf u ≤ 1 := by omega
      have h2 : orderOf u * ((p - 1) / orderOf u) ≤ orderOf u * 1 := Nat.mul_le_mul_left _ h1
      omega
    obtain ⟨q, hq_prime, hq_dvd_quot⟩ := Nat.exists_prime_and_dvd (by omega : (p - 1) / orderOf u ≠ 1)
    have hq_dvd_pm1 : q ∣ p - 1 := dvd_trans hq_dvd_quot (Nat.div_dvd_of_dvd hord_dvd)
    have hq_mem : q ∈ qs :=
      prime_dvd_mem_of_divOutList_eq_one 24 qs (p - 1) hqs_prime hdiv1 q hq_prime hq_dvd_pm1
    have hord_dvd_q : orderOf u ∣ (p - 1) / q := by
      rcases hq_dvd_quot with ⟨c, hc⟩
      have hmul : orderOf u * (q * c) = p - 1 := by rw [← hc]; exact Nat.mul_div_cancel' hord_dvd
      have hdiv_eq : (p - 1) / q = orderOf u * c := by
        have : p - 1 = q * (orderOf u * c) := by linarith
        rw [this, Nat.mul_div_cancel_left _ hq_prime.pos]
      exact ⟨c, hdiv_eq⟩
    have hu_q1 : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_q
    have ha_q1 : ((a : ZMod p)) ^ ((p - 1) / q) = 1 := by
      have := congr_arg Units.val hu_q1; simpa [u] using this
    have hmod_q : a ^ ((p - 1) / q) % p = 1 := by
      have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using ha_q1
      have hm := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast
      rwa [Nat.mod_eq_of_lt h1_lt_p] at hm
    have hnot1 := of_decide_eq_true (List.all_eq_true.mp hprim q hq_mem)
    have hlt24 : (p - 1) / q < 2 ^ 24 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [prattPowModFuel_eq_pow_mod 24 a ((p - 1) / q) p hlt24] at hnot1
    exact hnot1 hmod_q
  have hdvd_tot : orderOf u ∣ Nat.totient p := by
    rw [← ZMod.card_units_eq_totient p]
    exact orderOf_dvd_card
  have htot_ge : p - 1 ≤ Nat.totient p := by
    rw [hord_eq] at hdvd_tot
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_tot
  have htot_le : Nat.totient p ≤ p - 1 := by
    have hlt := Nat.totient_lt p (by omega)
    omega
  have htot_eq : Nat.totient p = p - 1 := le_antisymm htot_le htot_ge
  exact (Nat.totient_eq_iff_prime (by omega)).mp htot_eq

/-- Check one Pratt certificate record `(p, a, qs)` against a list of already-known primes `known`. -/
def checkPrattEntry (known : List ℕ) (entry : ℕ × ℕ × List ℕ) : Bool :=
  let (p, a, qs) := entry
  fastLe 3 p && fastLt p (2 ^ 24) &&
  qs.all (fun q => (fastLe q 2200 && isPrimeFast2200 q) || known.contains q) &&
  fastEq (divOutList 24 (p - 1) qs) 1 &&
  fastEq (prattPowModFuel 24 a (p - 1) p) 1 &&
  qs.all (fun q => decide (prattPowModFuel 24 a ((p - 1) / q) p ≠ 1))

def checkPrattChain : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | known, e :: rest => checkPrattEntry known e && checkPrattChain (e.1 :: known) rest

theorem checkPrattChain_sound :
    ∀ (known : List ℕ) (entries : List (ℕ × ℕ × List ℕ)),
      (∀ q ∈ known, Nat.Prime q) →
      checkPrattChain known entries = true →
      ∀ e ∈ entries, Nat.Prime e.1
  | _, [], _, _, _, h => nomatch h
  | known, (p, a, qs) :: rest, hknown, hchk, e, he => by
    unfold checkPrattChain at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨he_ok, hrest_ok⟩
    unfold checkPrattEntry at he_ok
    simp only [Bool.and_eq_true, fastLe_iff, fastLt_iff, fastEq_iff] at he_ok
    rcases he_ok with ⟨⟨⟨⟨⟨hp3, hplt⟩, hqs_ok⟩, hdiv1⟩, hferm⟩, hprim⟩
    have hp_prime : Nat.Prime p := by
      refine prime_of_prattCert hp3 hplt ?_ hdiv1 hferm hprim
      intro q hq
      have hqb := List.all_eq_true.mp hqs_ok q hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, fastLe_iff, List.contains_eq_mem,
        decide_eq_true_eq] at hqb
      rcases hqb with ⟨hq2200, hqfast⟩ | hqmem
      · exact (isPrimeFast2200_iff hq2200).mp hqfast
      · exact hknown q hqmem
    rcases List.mem_cons.mp he with rfl | hmem_rest
    · exact hp_prime
    · exact checkPrattChain_sound (p :: known) rest
        (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hp_prime
          · exact hknown q hq')
        hrest_ok e hmem_rest

/-- The 31 Pratt certificates (ordered topologically) certifying all primes `> 2200` in our Step-2 chain. -/
def step2PrattCerts : List (ℕ × ℕ × List ℕ) :=
  [(2707, 2, [2, 3, 11, 41]),
   (3169, 7, [2, 3, 11]),
   (3323, 2, [2, 11, 151]),
   (3413, 2, [2, 853]),
   (3793, 5, [2, 3, 79]),
   (4007, 5, [2, 2003]),
   (4751, 19, [2, 5, 19]),
   (5333, 2, [2, 31, 43]),
   (5689, 11, [2, 3, 79]),
   (6827, 2, [2, 3413]),
   (7121, 3, [2, 5, 89]),
   (10667, 2, [2, 5333]),
   (13487, 5, [2, 11, 613]),
   (15991, 12, [2, 3, 5, 13, 41]),
   (23981, 3, [2, 5, 11, 109]),
   (35969, 3, [2, 281]),
   (53951, 7, [2, 5, 13, 83]),
   (60689, 3, [2, 3793]),
   (80923, 2, [2, 3, 13487]),
   (121379, 2, [2, 60689]),
   (136541, 2, [2, 5, 6827]),
   (182059, 2, [2, 3, 19, 1597]),
   (273083, 2, [2, 136541]),
   (409609, 11, [2, 3, 5689]),
   (614413, 5, [2, 3, 5689]),
   (777583, 3, [2, 3, 13, 3323]),
   (921611, 6, [2, 5, 23, 4007]),
   (1382393, 3, [2, 11, 23, 683]),
   (2073563, 2, [2, 383, 2707]),
   (3110339, 6, [2, 7, 11, 19, 1063]),
   (4665499, 11, [2, 3, 777583])]

private theorem step2PrattCerts_valid : checkPrattChain [] step2PrattCerts = true := by
  decide

/-- The 35-prime chain covering `[22, 11,400,000)` with `2 * p_{i+1} ≤ 3 * p_i`. -/
def step2PrimeChain : List ℕ :=
  [11, 13, 19, 23, 31, 43, 61, 89, 131, 193, 283, 421, 631, 941, 1409, 2113,
   3169, 4751, 7121, 10667, 15991, 23981, 35969, 53951, 80923, 121379, 182059,
   273083, 409609, 614413, 921611, 1382393, 2073563, 3110339, 4665499]

private theorem step2PrimeChain_all_certified :
    step2PrimeChain.all (fun p =>
      (fastLe p 2200 && isPrimeFast2200 p) || (step2PrattCerts.map Prod.fst).contains p) = true := by
  decide

theorem step2PrimeChain_all_prime : ∀ p ∈ step2PrimeChain, Nat.Prime p := by
  intro p hp
  have hb := List.all_eq_true.mp step2PrimeChain_all_certified p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, fastLe_iff, List.contains_eq_mem,
    decide_eq_true_eq, List.mem_map] at hb
  rcases hb with ⟨hle, hfast⟩ | ⟨e, he_mem, rfl⟩
  · exact (isPrimeFast2200_iff hle).mp hfast
  · exact checkPrattChain_sound [] step2PrattCerts (fun _ h => nomatch h) step2PrattCerts_valid e he_mem

private def checkChainOverlap : List ℕ → Bool
  | [] => false
  | [p] => fastLe 11400000 (3 * p)
  | p :: q :: rest => fastLe (2 * q) (3 * p) && checkChainOverlap (q :: rest)

private theorem step2PrimeChain_overlap : checkChainOverlap step2PrimeChain = true := by
  decide

private theorem chain_covers_aux :
    ∀ (ps : List ℕ) (b : ℕ),
      checkChainOverlap ps = true →
      (match ps with | [] => False | p :: _ => 2 * p ≤ b) →
      b < 11400000 →
      ∃ p ∈ ps, b < 3 * p ∧ 2 * p ≤ b
  | [], _, h, _, _ => by simp [checkChainOverlap] at h
  | [p], b, h, hlo, hhi => by
    simp only [checkChainOverlap, fastLe_iff] at h
    exact ⟨p, List.mem_singleton_self p, by omega, hlo⟩
  | p :: q :: rest, b, h, hlo, hhi => by
    simp only [checkChainOverlap, Bool.and_eq_true, fastLe_iff] at h
    by_cases hbq : b < 2 * q
    · exact ⟨p, List.mem_cons_self, by omega, hlo⟩
    · rcases chain_covers_aux (q :: rest) b h.2 (by omega) hhi with ⟨r, hr, h1, h2⟩
      exact ⟨r, List.mem_cons_of_mem p hr, h1, h2⟩

/-- **Step 2 of (H1) in Pure-Kernel Lean 4 (`prime_in_third_half_le_11400000`)**:
For every integer `22 ≤ b < 11,400,000`, there exists a prime `p` with `b < 3 * p` and `2 * p ≤ b`. -/
theorem prime_in_third_half_le_11400000 {b : ℕ} (hb22 : 22 ≤ b) (hb_hi : b < 11400000) :
    ∃ p, Nat.Prime p ∧ b < 3 * p ∧ 2 * p ≤ b := by
  rcases chain_covers_aux step2PrimeChain b step2PrimeChain_overlap
      (by dsimp [step2PrimeChain]; omega) hb_hi with ⟨p, hp, h1, h2⟩
  exact ⟨p, step2PrimeChain_all_prime p hp, h1, h2⟩

/-! ## 2. Step 6 of (H1): Full Pure-Kernel Exhaustion up to `b ≤ 2102` -/

/-- Fast composite predicate for `n ≤ 2200` (uses `isPrimeFast2200` from `DefsAndWitnesses.lean`). -/
def isCompFast2200 (n : ℕ) : Bool :=
  fastLe 4 n && !(isPrimeFast2200 n)

theorem isCompFast2200_iff {n : ℕ} (hn : n ≤ 2200) :
    isCompFast2200 n = true ↔ IsComposite n := by
  unfold isCompFast2200
  rw [Bool.and_eq_true, Bool.not_eq_true', fastLe_iff]
  constructor
  · rintro ⟨h4, hnp⟩
    exact (isComposite_iff_two_le_not_prime n).mpr ⟨by omega, fun hp => by
      have := (isPrimeFast2200_iff hn).mpr hp; rw [this] at hnp; exact Bool.noConfusion hnp⟩
  · intro hc
    refine ⟨hc.four_le, ?_⟩
    exact Bool.eq_false_iff.mpr (fun ht => hc.2 ((isPrimeFast2200_iff hn).mp ht))

/-- Exact `p`-adic valuation of `compositeProd a b` for `4 ≤ a ≤ b ≤ 2200` (depth `11`, `2^12 = 4096 > 2200`). -/
def vpCompProd2200 (p a b : ℕ) : ℕ :=
  legendreIccAux p (a - 1) b 11 p - (if fastLe a p && fastLe p b then 1 else 0)

private theorem legendreIccAux_eq_sum_local {p a1 b : ℕ} (hp2 : 2 ≤ p) (ha1 : a1 ≤ b) :
    ∀ K e0 : ℕ,
      legendreIccAux p a1 b K (p ^ e0) =
        ∑ i ∈ Finset.range K, (b / p ^ (e0 + i) - a1 / p ^ (e0 + i))
  | 0, _ => by simp [legendreIccAux]
  | K + 1, e0 => by
    unfold legendreIccAux
    by_cases hgt : fastLt b (p ^ e0)
    · rw [hgt]; simp only [↓reduceIte]; rw [fastLt_iff] at hgt
      symm; apply Finset.sum_eq_zero; intro i _
      have hp_le : p ^ e0 ≤ p ^ (e0 + i) := Nat.pow_le_pow_right (by omega) (by omega)
      have hb0 : b / p ^ (e0 + i) = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hgt hp_le))
      have ha0 : a1 / p ^ (e0 + i) = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_le_of_lt ha1 (lt_of_lt_of_le hgt hp_le)))
      omega
    · rw [Bool.eq_false_iff.mpr hgt]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpow_step : p ^ e0 * p = p ^ (e0 + 1) := (pow_succ p e0).symm
      rw [hpow_step, legendreIccAux_eq_sum_local hp2 ha1 K (e0 + 1), Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => by rw [show e0 + 1 + i = e0 + (i + 1) by omega])

theorem vpCompProd2200_eq_factorization {p a b : ℕ}
    (hp : Nat.Prime p) (ha4 : 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 2200) :
    vpCompProd2200 p a b = (compositeProd a b).factorization p := by
  unfold vpCompProd2200 compositeProd
  have hlhs : legendreIccAux p (a - 1) b 11 p =
      ∑ i ∈ Finset.range 11, (b / p ^ (1 + i) - (a - 1) / p ^ (1 + i)) := by
    have := legendreIccAux_eq_sum_local (p := p) (a1 := a - 1) (b := b) hp.two_le (by omega) 11 1
    simpa [pow_one] using this
  rw [hlhs]
  have hfac_n : ∀ n ∈ Finset.Icc a b,
      n.factorization p = ∑ i ∈ Finset.range 11, (if p ^ (1 + i) ∣ n then 1 else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hlt_pow12 : n < p ^ 12 := by
      have h212 : (4096 : ℕ) = 2 ^ 12 := by decide
      have hp12 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp.two_le 12
      omega
    have hfac_le11 : n.factorization p ≤ 11 := by
      by_contra hgt
      have hdvd12 : p ^ 12 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
      have := Nat.le_of_dvd (by omega) hdvd12
      omega
    have hrw : ∀ i ∈ Finset.range 11,
        (if p ^ (1 + i) ∣ n then (1 : ℕ) else 0) = if i < n.factorization p then 1 else 0 := by
      intro i _
      by_cases hi : 1 + i ≤ n.factorization p
      · have hdvd : p ^ (1 + i) ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr hi
        have hlt : i < n.factorization p := by omega
        simp [hdvd, hlt]
      · have hndvd : ¬ p ^ (1 + i) ∣ n := fun hd => hi ((hp.pow_dvd_iff_le_factorization hn0).mp hd)
        have hge : ¬ i < n.factorization p := by omega
        simp [hndvd, hge]
    rw [Finset.sum_congr rfl hrw, ← Finset.sum_filter]
    have hfilt : (Finset.range 11).filter (· < n.factorization p) = Finset.range (n.factorization p) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]; simp
  have hfull_sum :
      (∑ i ∈ Finset.range 11, (b / p ^ (1 + i) - (a - 1) / p ^ (1 + i))) =
      ∑ n ∈ Finset.Icc a b, n.factorization p := by
    calc
      ∑ i ∈ Finset.range 11, (b / p ^ (1 + i) - (a - 1) / p ^ (1 + i))
          = ∑ i ∈ Finset.range 11, ((Finset.Icc a b).filter (p ^ (1 + i) ∣ ·)).card := by
            refine Finset.sum_congr rfl (fun i _ => (card_multiples_Icc (pow_pos hp.pos _) (by omega) hab).symm)
      _ = ∑ i ∈ Finset.range 11, ∑ n ∈ Finset.Icc a b, (if p ^ (1 + i) ∣ n then 1 else 0) := by
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter])
      _ = ∑ n ∈ Finset.Icc a b, ∑ i ∈ Finset.range 11, (if p ^ (1 + i) ∣ n then 1 else 0) := Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc a b, n.factorization p :=
            Finset.sum_congr rfl (fun n hn => (hfac_n n hn).symm)
  rw [hfull_sum, prod_factorization_apply (fun x hx => (Finset.mem_filter.mp hx).2.ne_zero) p]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) IsComposite
    (fun n => n.factorization p)).symm
  have hble_iff : (fastLe a p && fastLe p b) = true ↔ a ≤ p ∧ p ≤ b := by simp
  have hnoncomp :
      (∑ n ∈ (Finset.Icc a b).filter (fun x => ¬ IsComposite x), n.factorization p) =
      if (fastLe a p && fastLe p b) = true then 1 else 0 := by
    by_cases hp_in : a ≤ p ∧ p ≤ b
    · rw [hble_iff.mpr hp_in]; simp only [↓reduceIte]
      have hp_mem : p ∈ (Finset.Icc a b).filter (fun x => ¬ IsComposite x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp_in, not_isComposite_of_prime hp⟩
      rw [Finset.sum_eq_single p]
      · exact hp.factorization_self
      · intro q hq hqp
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        have hq_prime : Nat.Prime q := by by_contra hnq; exact hq.2 ⟨by omega, hnq⟩
        rw [hq_prime.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro hnot; exact absurd hp_mem hnot
    · have hfalse : ¬ ((fastLe a p && fastLe p b) = true) := fun h => hp_in (hble_iff.mp h)
      rw [Bool.eq_false_iff.mpr hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      have hq_prime : Nat.Prime q := by by_contra hnq; exact hq.2 ⟨by omega, hnq⟩
      have hqp : q ≠ p := by intro rfl; exact hp_in hq.1
      rw [hq_prime.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
  rw [hsplit, hnoncomp, Nat.add_sub_cancel]

/-- Primes `3 ≤ p ≤ 1051` used for the greedy `[4, curHi]` interval merge on `501 ≤ b ≤ 2102`. -/
def coverPrimes2102 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
   809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
   937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
   1049, 1051]

private theorem coverPrimes2102_all_fast :
    coverPrimes2102.all (fun p => fastLe p 2200 && isPrimeFast2200 p) = true := by
  decide

private theorem coverPrimes2102_all_prime : ∀ p ∈ coverPrimes2102, Nat.Prime p := by
  intro p hp
  have hb := List.all_eq_true.mp coverPrimes2102_all_fast p hp
  simp only [Bool.and_eq_true, fastLe_iff] at hb
  exact (isPrimeFast2200_iff hb.1).mp hb.2

def checkRemPair2102 (a b : ℕ) : Bool :=
  let v2 := vpCompProd2200 2 a b
  let v3 := vpCompProd2200 3 a b
  let v5 := vpCompProd2200 5 a b
  let g := gcdFuel 20 (gcdFuel 20 v2 v3) v5
  if fastEq g 1 || fastEq g 2 then true
  else
    smallWitnessPrimes.any (fun p =>
      let v := vpCompProd2200 p a b
      fastEq v 1 || fastEq v 2)

def checkRightEndpoint2102 (b : ℕ) : Bool :=
  if isCompFast2200 b then
    let hi := coveredPrefixHi b coverPrimes2102 3
    let startA := hi + 1
    if fastLt startA b then
      allRangeFuel 11 startA (b - startA) (fun a =>
        if isCompFast2200 a then checkRemPair2102 a b else true)
    else
      true
  else
    true

set_option maxRecDepth 4096 in
private theorem checkBlocks_501_900 : allRangeFuel 9 501 400 checkRightEndpoint2102 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem checkBlocks_901_1100 : allRangeFuel 8 901 200 checkRightEndpoint2102 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem checkBlocks_1101_1300 : allRangeFuel 8 1101 200 checkRightEndpoint2102 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem checkBlocks_1301_1500 : allRangeFuel 8 1301 200 checkRightEndpoint2102 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem checkBlocks_1501_1700 : allRangeFuel 8 1501 200 checkRightEndpoint2102 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem checkBlocks_1701_1900 : allRangeFuel 8 1701 200 checkRightEndpoint2102 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem checkBlocks_1901_2102 : allRangeFuel 8 1901 202 checkRightEndpoint2102 = true := by decide

private theorem coveredPrefixHi_sound_2102 (b a : ℕ) (ha4 : 4 ≤ a) :
    ∀ (ps : List ℕ) (curHi : ℕ),
      (∀ p ∈ ps, Nat.Prime p) →
      (a ≤ curHi → ∃ p, Nat.Prime p ∧
        ((compositeProd a b).factorization p = 1 ∨ (compositeProd a b).factorization p = 2)) →
      a ≤ coveredPrefixHi b ps curHi →
      ∃ p, Nat.Prime p ∧
        ((compositeProd a b).factorization p = 1 ∨ (compositeProd a b).factorization p = 2)
  | [], curHi, _, hcur, hale => hcur hale
  | p :: ps, curHi, hps, hcur, hale => by
    unfold coveredPrefixHi at hale
    have hp : Nat.Prime p := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, Nat.Prime q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    by_cases h2p : fastLt b (2 * p)
    · rw [h2p] at hale; simp only [↓reduceIte] at hale; exact hcur hale
    · rw [Bool.eq_false_iff.mpr h2p] at hale; simp only [Bool.false_eq_true, ↓reduceIte] at hale
      by_cases hsq : fastLt b (p * p)
      · rw [hsq] at hale; simp only [↓reduceIte] at hale
        let m := b / p
        let lo := if fastLe m 3 then 4 else (m - 2) * p + 1
        let hi := m * p
        change a ≤ (if (fastLe lo (curHi + 1) && fastLt curHi hi) = true then
          coveredPrefixHi b ps hi else coveredPrefixHi b ps curHi) at hale
        by_cases hcond : fastLe lo (curHi + 1) && fastLt curHi hi
        · rw [hcond] at hale; simp only [↓reduceIte] at hale
          refine coveredPrefixHi_sound_2102 b a ha4 ps hi hps' (fun ha_new => ?_) hale
          by_cases ha_old : a ≤ curHi
          · exact hcur ha_old
          · simp only [Bool.and_eq_true, fastLe_iff, fastLt_iff] at hcond
            rw [fastLt_iff] at hsq
            have hb2p : 2 * p ≤ b := by
              have : ¬ b < 2 * p := fun h => h2p (fastLt_iff.mpr h); omega
            have hlo_ok : b / p ≤ 3 ∨ (b / p - 2) * p + 1 ≤ a := by
              by_cases hm3 : fastLe m 3
              · left; exact fastLe_iff.mp hm3
              · right
                have hlo_eq : lo = (b / p - 2) * p + 1 := by
                  dsimp [lo, m] at hm3 ⊢; rw [Bool.eq_false_iff.mpr hm3]; rfl
                rw [hlo_eq] at hcond; omega
            exact ⟨p, hp, factorization_one_or_two_of_lt_sq hp ha4 hb2p hsq hlo_ok ha_new⟩
        · rw [Bool.eq_false_iff.mpr hcond] at hale; simp only [Bool.false_eq_true, ↓reduceIte] at hale
          exact coveredPrefixHi_sound_2102 b a ha4 ps curHi hps' hcur hale
      · rw [Bool.eq_false_iff.mpr hsq] at hale; simp only [Bool.false_eq_true, ↓reduceIte] at hale
        exact coveredPrefixHi_sound_2102 b a ha4 ps curHi hps' hcur hale

/-- **Step 6 of (H1) in Pure-Kernel Lean 4 (`unique_composite_power_le_2102`)**:
Among ALL composite blocks `[a, b]` with `b ≤ 2102` and ALL exponents `l ≥ 3`,
`compositeProd a b` is a perfect `l`-th power if and only if `a = 4 ∧ b = 9 ∧ l = 3`. -/
theorem unique_composite_power_le_2102 {a b l : ℕ}
    (hb : b ≤ 2102) (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 := by
  by_cases hb500 : b ≤ 500
  · exact unique_composite_power_le_500 hb500 hl hblk
  · constructor
    · intro hpow
      exfalso
      have ha4 : 4 ≤ a := hblk.1.four_le
      have hab : a < b := hblk.2.2
      have hb_chk : checkRightEndpoint2102 b = true := by
        by_cases h900 : b ≤ 900
        · simpa [show 501 + (b - 501) = b by omega] using
            allRangeFuel_sound _ 9 501 400 checkBlocks_501_900 (b - 501) (by omega)
        · by_cases h1100 : b ≤ 1100
          · simpa [show 901 + (b - 901) = b by omega] using
              allRangeFuel_sound _ 8 901 200 checkBlocks_901_1100 (b - 901) (by omega)
          · by_cases h1300 : b ≤ 1300
            · simpa [show 1101 + (b - 1101) = b by omega] using
                allRangeFuel_sound _ 8 1101 200 checkBlocks_1101_1300 (b - 1101) (by omega)
            · by_cases h1500 : b ≤ 1500
              · simpa [show 1301 + (b - 1301) = b by omega] using
                  allRangeFuel_sound _ 8 1301 200 checkBlocks_1301_1500 (b - 1301) (by omega)
              · by_cases h1700 : b ≤ 1700
                · simpa [show 1501 + (b - 1501) = b by omega] using
                    allRangeFuel_sound _ 8 1501 200 checkBlocks_1501_1700 (b - 1501) (by omega)
                · by_cases h1900 : b ≤ 1900
                  · simpa [show 1701 + (b - 1701) = b by omega] using
                      allRangeFuel_sound _ 8 1701 200 checkBlocks_1701_1900 (b - 1701) (by omega)
                  · simpa [show 1901 + (b - 1901) = b by omega] using
                      allRangeFuel_sound _ 8 1901 202 checkBlocks_1901_2102 (b - 1901) (by omega)
      have hnot_pow_of_v12 : ∀ p, Nat.Prime p →
          ((compositeProd a b).factorization p = 1 ∨ (compositeProd a b).factorization p = 2) → False := by
        intro p _ hv
        rcases hpow with ⟨y, hy⟩
        have hfac := congr_arg (fun n => n.factorization p) hy
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
        rcases hv with h1 | h2
        · rw [h1] at hfac
          have : l ∣ 1 := ⟨y.factorization p, hfac.symm⟩
          have := Nat.le_of_dvd (by decide) this; omega
        · rw [h2] at hfac
          have : l ∣ 2 := ⟨y.factorization p, hfac.symm⟩
          have := Nat.le_of_dvd (by decide) this; omega
      let hi := coveredPrefixHi b coverPrimes2102 3
      by_cases hle_hi : a ≤ hi
      · rcases coveredPrefixHi_sound_2102 b a ha4 coverPrimes2102 3
            coverPrimes2102_all_prime (fun h => by omega) hle_hi with ⟨p, hp, hv⟩
        exact hnot_pow_of_v12 p hp hv
      · unfold checkRightEndpoint2102 at hb_chk
        have hb_fast : isCompFast2200 b = true := (isCompFast2200_iff (by omega)).mpr hblk.2.1
        have ha_fast : isCompFast2200 a = true := (isCompFast2200_iff (by omega)).mpr hblk.1
        rw [hb_fast] at hb_chk; simp only [↓reduceIte] at hb_chk
        have hlt_sb : fastLt (hi + 1) b = true := fastLt_iff.mpr (by omega)
        change (if fastLt (hi + 1) b = true then
          allRangeFuel 11 (hi + 1) (b - (hi + 1)) (fun x =>
            if isCompFast2200 x then checkRemPair2102 x b else true) else true) = true at hb_chk
        rw [hlt_sb] at hb_chk; simp only [↓reduceIte] at hb_chk
        have ha_ok := allRangeFuel_sound _ 11 (hi + 1) (b - (hi + 1)) hb_chk (a - (hi + 1)) (by omega)
        have heq_a : hi + 1 + (a - (hi + 1)) = a := by omega
        rw [heq_a, ha_fast] at ha_ok; simp only [↓reduceIte] at ha_ok
        unfold checkRemPair2102 at ha_ok
        dsimp only at ha_ok
        split_ifs at ha_ok with hg12
        · simp only [Bool.or_eq_true, fastEq_iff] at hg12
          rcases hpow with ⟨y, hy⟩
          have hl_dvd_vp : ∀ p, Nat.Prime p → l ∣ vpCompProd2200 p a b := by
            intro p hp
            rw [vpCompProd2200_eq_factorization hp ha4 hab.le (by omega)]
            have hfac := congr_arg (fun n => n.factorization p) hy
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
            exact ⟨y.factorization p, hfac.symm⟩
          have hl_dvd_g : l ∣ gcdFuel 20 (gcdFuel 20 (vpCompProd2200 2 a b) (vpCompProd2200 3 a b))
              (vpCompProd2200 5 a b) :=
            dvd_gcdFuel 20 _ _ (dvd_gcdFuel 20 _ _ (hl_dvd_vp 2 Nat.prime_two) (hl_dvd_vp 3 Nat.prime_three))
              (hl_dvd_vp 5 (by decide))
          rcases hg12 with h1 | h2
          · rw [h1] at hl_dvd_g; have := Nat.le_of_dvd (by decide) hl_dvd_g; omega
          · rw [h2] at hl_dvd_g; have := Nat.le_of_dvd (by decide) hl_dvd_g; omega
        · rcases List.any_eq_true.mp ha_ok with ⟨p, hp_mem, hp_ok⟩
          simp only [Bool.or_eq_true, fastEq_iff] at hp_ok
          have hp := smallWitnessPrimes_all_prime p hp_mem
          rw [vpCompProd2200_eq_factorization hp ha4 hab.le (by omega)] at hp_ok
          exact hnot_pow_of_v12 p hp hp_ok
    · rintro ⟨rfl, rfl, rfl⟩; omega

/-! ## 3. Exact `dmax210` Table for `6 ≤ k ≤ 31` & Unified Bound `dmax210Fast` -/

/-- Exact `dmax210 k` values for `k ≤ 31`, falling back to `O(1)` `dmax210Ub k` for `k ≥ 32`. -/
def dmax210Small (k : ℕ) : ℕ :=
  match k with
  | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 3 | 10 => 3 | 11 => 4 | 12 => 4 | 13 => 4
  | 14 => 4 | 15 => 5 | 16 => 5 | 17 => 5 | 18 => 5 | 19 => 6 | 20 => 6 | 21 => 6
  | 22 => 6 | 23 => 7 | 24 => 7 | 25 => 7 | 26 => 7 | 27 => 7 | 28 => 7 | 29 => 8
  | 30 => 8 | 31 => 8
  | _ => dmax210Ub k

private theorem checkDmax210Small_a :
    ([6, 7, 8, 9, 10, 11, 12, 13, 14].all (fun k => checkDmax210Le k (dmax210Small k))) = true := by
  decide

private theorem checkDmax210Small_b :
    ([15, 16, 17, 18, 19, 20, 21, 22].all (fun k => checkDmax210Le k (dmax210Small k))) = true := by
  decide

private theorem checkDmax210Small_c :
    ([23, 24, 25, 26, 27, 28, 29, 30, 31].all (fun k => checkDmax210Le k (dmax210Small k))) = true := by
  decide

theorem dmax210_le_dmax210Small (k : ℕ) : dmax210 k ≤ dmax210Small k := by
  by_cases h6 : 6 ≤ k ∧ k ≤ 31
  · rcases h6 with ⟨h1, h2⟩
    by_cases h14 : k ≤ 14
    · have hmem : k ∈ [6, 7, 8, 9, 10, 11, 12, 13, 14] := by interval_cases k <;> simp
      exact dmax210_le_of_check (by omega) (List.all_eq_true.mp checkDmax210Small_a k hmem)
    · by_cases h22 : k ≤ 22
      · have hmem : k ∈ [15, 16, 17, 18, 19, 20, 21, 22] := by interval_cases k <;> simp
        exact dmax210_le_of_check (by omega) (List.all_eq_true.mp checkDmax210Small_b k hmem)
      · have hmem : k ∈ [23, 24, 25, 26, 27, 28, 29, 30, 31] := by interval_cases k <;> simp
        exact dmax210_le_of_check (by omega) (List.all_eq_true.mp checkDmax210Small_c k hmem)
  · have heq : dmax210Small k = dmax210Ub k := by
      unfold dmax210Small
      split <;> first | rfl | omega
    rw [heq]
    exact dmax210_le_dmax210Ub k

/-! ## 4. Step 5 of (H1): Pure-Kernel Bound `b ≤ 2102` for Smooth Blocks with `6 ≤ k ≤ 199` -/

/-- Exact `π(k)` for `k ≤ 200` via `sumPrimesCut`. -/
def piFast200 (k : ℕ) : ℕ :=
  sumPrimesCut 0 (k + 1) (fun _ => 1) primeChunks2184

theorem piFast200_eq_card {k : ℕ} (hk : k ≤ 200) :
    piFast200 k = (primesBelowFinset (k + 1)).card := by
  unfold piFast200
  rw [sumPrimesCut_eq_sum_sdiff (by omega : k + 1 ≤ 2184)]
  have h0 : primesBelowFinset 0 = ∅ := by ext p; simp [primesBelowFinset]
  rw [h0, Finset.sdiff_empty, Finset.sum_const, smul_eq_mul, mul_one]

/-- Structural-fuel factorial check (`k ≤ 200`). -/
def checkStep5Span (k : ℕ) : Bool :=
  let pik := piFast200 k
  let h1 := k / 2
  let h2 := (k + 1) / 2
  let okHalf :=
    fastLe (pik + 1) h1 && fastLt (Nat.factorial (h1 - 1)) (953 ^ (h1 - pik)) &&
    fastLe (pik + 1) h2 && fastLt (Nat.factorial (h2 - 1)) (953 ^ (h2 - pik))
  let dm := dmax210Small k
  let okFull :=
    fastLe (dm + pik + 1) k && fastLt (Nat.factorial (k - 1)) (1905 ^ (k - dm - pik))
  okHalf || okFull

private theorem checkStep5_6_100 : allRangeFuel 7 6 95 checkStep5Span = true := by decide
private theorem checkStep5_101_199 : allRangeFuel 7 101 99 checkStep5Span = true := by decide

/-- Helper: if every `x ∈ X` has all prime factors `≤ k` (`X ⊆ [lo, lo + w - 1]`, `1 ≤ lo`),
then `lo ^ (X.card - π(k)) ≤ (w - 1)!`. -/
theorem smooth_deletion_pow_le_factorial {X : Finset ℕ} {lo w k : ℕ}
    (hlo : 1 ≤ lo) (hX : ∀ x ∈ X, lo ≤ x ∧ x ≤ lo + w - 1)
    (hsmooth : ∀ x ∈ X, ∀ p, Nat.Prime p → k < p → ¬ p ∣ x) :
    lo ^ (X.card - (primesBelowFinset (k + 1)).card) ≤ (w - 1).factorial := by
  let P := primesBelowFinset (k + 1)
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_primesBelowFinset.mp hp).2
  obtain ⟨X', hX'_sub, hX'_card, hX'_fac⟩ := erdos_deletion_bound hlo hX hP
  have hprod_dvd : (∏ x ∈ X', x) ∣ (w - 1).factorial := by
    have hX'_ne0 : ∀ x ∈ X', x ≠ 0 := fun x hx => by have := (hX x (hX'_sub hx)).1; omega
    have hprod_ne0 : ∏ x ∈ X', x ≠ 0 := Finset.prod_ne_zero_iff.mpr hX'_ne0
    rw [← Nat.factorization_le_iff_dvd hprod_ne0 (Nat.factorial_ne_zero _)]
    intro p
    rw [Nat.factorization_prod hX'_ne0, Finsupp.finsetSum_apply]
    by_cases hp_prime : Nat.Prime p
    · by_cases hpk : p ≤ k
      · exact hX'_fac p (mem_primesBelowFinset.mpr ⟨by omega, hp_prime⟩)
      · have hzero : ∑ x ∈ X', x.factorization p = 0 :=
          Finset.sum_eq_zero (fun x hx => Nat.factorization_eq_zero_of_not_dvd
            (hsmooth x (hX'_sub hx) p hp_prime (by omega)))
        rw [hzero]; exact Nat.zero_le _
    · have hzero : ∑ x ∈ X', x.factorization p = 0 :=
        Finset.sum_eq_zero (fun x _ => Nat.factorization_eq_zero_of_not_prime x hp_prime)
      rw [hzero]; exact Nat.zero_le _
  have hlo_pow : lo ^ X'.card ≤ ∏ x ∈ X', x := by
    calc
      lo ^ X'.card = ∏ _x ∈ X', lo := by rw [Finset.prod_const]
      _ ≤ ∏ x ∈ X', x := Finset.prod_le_prod' (fun x hx => (hX x (hX'_sub hx)).1)
  exact le_trans (Nat.pow_le_pow_right hlo hX'_card)
    (le_trans hlo_pow (Nat.le_of_dvd (Nat.factorial_pos _) hprod_dvd))

/-- **Step 5 of (H1) in Pure-Kernel Lean 4 (`h1_step5_bound_2102`)**:
If `(a, b)` is a composite block of span `k = b - a + 1` with `6 ≤ k ≤ 199` and every member
`x ∈ compositesFinset a b` is `k`-smooth (no prime factor `> k`), then `b ≤ 2102`. -/
theorem h1_step5_bound_2102 {a b k : ℕ}
    (hblk : IsCompositeBlock a b) (hk_eq : k = b - a + 1)
    (hk6 : 6 ≤ k) (hk199 : k ≤ 199)
    (hsmooth : ∀ x ∈ compositesFinset a b, ∀ p, Nat.Prime p → k < p → ¬ p ∣ x) :
    b ≤ 2102 := by
  by_cases ha12 : a ≤ 1904
  · omega
  · exfalso
    have ha1905 : 1905 ≤ a := by omega
    have hchk : checkStep5Span k = true := by
      by_cases h100 : k ≤ 100
      · simpa [show 6 + (k - 6) = k by omega] using
          allRangeFuel_sound _ 7 6 95 checkStep5_6_100 (k - 6) (by omega)
      · simpa [show 101 + (k - 101) = k by omega] using
          allRangeFuel_sound _ 7 101 99 checkStep5_101_199 (k - 101) (by omega)
    unfold checkStep5Span at hchk
    simp only [Bool.or_eq_true, Bool.and_eq_true, fastLe_iff, fastLt_iff] at hchk
    rw [piFast200_eq_card (by omega)] at hchk
    rcases hchk with ⟨⟨⟨h1ge, h1gt⟩, h2ge⟩, h2gt⟩ | ⟨hfull_ge, hfull_gt⟩
    · -- Even-halves inequality (eq:halfeven)
      let lo := (a + 1) / 2
      let hi := b / 2
      let X := Finset.Icc lo hi
      have hlo953 : 953 ≤ lo := by omega
      have hX_card : X.card = k / 2 ∨ X.card = (k + 1) / 2 := by
        rw [Nat.card_Icc]; omega
      have hX_smooth : ∀ i ∈ X, ∀ p, Nat.Prime p → k < p → ¬ p ∣ i := by
        intro i hi_mem p hp hpk hpi
        have hI := Finset.mem_Icc.mp hi_mem
        have h2i_mem : 2 * i ∈ compositesFinset a b := by
          rw [mem_compositesFinset]
          exact ⟨by omega, by omega, isComposite_of_dvd (by decide) (by omega) (dvd_mul_right 2 i)⟩
        exact hsmooth (2 * i) h2i_mem p hp hpk (dvd_mul_of_dvd_right hpi 2)
      have hX_win : ∀ i ∈ X, lo ≤ i ∧ i ≤ lo + X.card - 1 := by
        intro i hi_mem; have hI := Finset.mem_Icc.mp hi_mem; rw [Nat.card_Icc]; omega
      have hpow := smooth_deletion_pow_le_factorial (by omega) hX_win hX_smooth
      have hpow953 : 953 ^ (X.card - (primesBelowFinset (k + 1)).card) ≤ (X.card - 1).factorial :=
        le_trans (Nat.pow_le_pow_left hlo953 _) hpow
      rcases hX_card with h1 | h2
      · rw [h1] at hpow953; omega
      · rw [h2] at hpow953; omega
    · -- Full members deletion bound: a^(k - D - π(k)) ≤ (k - 1)!
      let M := compositesFinset a b
      have hM_win : ∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1 := by
        intro x hx; rcases mem_compositesFinset.mp hx with ⟨h1, h2, _⟩; omega
      have hpow := smooth_deletion_pow_le_factorial (by omega) hM_win hsmooth
      have hD_le : ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card ≤ dmax210Small k := by
        have h1 := lemmaD_inner_primes_le_dmax210 (m := a) (k := k) (by omega)
        have h2 := dmax210_le_dmax210Small k
        have heq : a + k - 2 = b - 1 := by omega
        rw [heq] at h1
        exact le_trans h1 h2
      have hM_card : k - dmax210Small k ≤ M.card := by
        have hT_sub : (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime ⊆ Finset.Icc a b := by
          intro p hp; have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; rw [Finset.mem_Icc]; omega
        have hM_eq : M = Finset.Icc a b \ (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime := by
          ext x
          simp only [M, mem_compositesFinset, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter,
            not_and]
          constructor
          · rintro ⟨h1, h2, hc⟩
            exact ⟨⟨h1, h2⟩, fun _ hp => hc.2 hp⟩
          · rintro ⟨⟨h1, h2⟩, hnp⟩
            refine ⟨h1, h2, (isComposite_iff_two_le_not_prime x).mpr ⟨by omega, fun hp => ?_⟩⟩
            by_cases hxa : x = a
            · exact hblk.1.2 (hxa ▸ hp)
            · by_cases hxb : x = b
              · exact hblk.2.1.2 (hxb ▸ hp)
              · exact hnp ⟨by omega, by omega⟩ hp
        rw [hM_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, Nat.card_Icc]
        omega
      have hexp_le : k - dmax210Small k - (primesBelowFinset (k + 1)).card ≤
          M.card - (primesBelowFinset (k + 1)).card := by omega
      have hpow1905 : 1905 ^ (k - dmax210Small k - (primesBelowFinset (k + 1)).card) ≤ (k - 1).factorial :=
        le_trans (Nat.pow_le_pow_left ha1905 _) (le_trans (Nat.pow_le_pow_right (by omega) hexp_le) hpow)
      omega

/-! ## 5. (H4) Exponent Bound (`q ≤ 109` for ALL `7 ≤ k ≤ 318`) in Pure-Kernel Lean 4 -/

/-- Exact cutoff `cut` for the first `j` primes (`j ∈ 1..8`): `primesBelowFinset (primeCut j)` has size `j`. -/
def primeCut (j : ℕ) : ℕ :=
  match j with
  | 1 => 3 | 2 => 4 | 3 => 6 | 4 => 8 | 5 => 12 | 6 => 14 | 7 => 18 | 8 => 20 | _ => 2

private theorem card_primesBelow_primeCut :
    ∀ j ∈ [1, 2, 3, 4, 5, 6, 7, 8], (primesBelowFinset (primeCut j)).card = j := by
  decide

/-- Fast `O(r)` descending factorial `n * (n - 1) * ... * (n - r + 1)` without Pascal recursion. -/
def descFacFast : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, r + 1 => n * descFacFast (n - 1) r

theorem descFacFast_eq_descFactorial : ∀ n r : ℕ, descFacFast n r = Nat.descFactorial n r
  | _, 0 => rfl
  | n, r + 1 => by
    rw [descFacFast, descFacFast_eq_descFactorial (n - 1) r]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.succ_descFactorial_succ]

/-- Check whether `j ∈ [1..8]` eliminates all `q ≥ 110` at span `k ∈ [7, 318]`.
Uses `110^j * (N - 1)! < descFacFast (N + 108) (N - 1)`, equivalent to `110^j < C(N + 108, 109)`. -/
def checkH4ExpoJ (k j : ℕ) : Bool :=
  let cut := primeCut j
  if fastLe cut k then
    let dm := dmax210Small k
    let multSum := sumPrimesCut cut k (fun p => (k - 1) / p + 1) primeChunks2184
    if fastLt (dm + multSum) k then
      let N := k - dm - multSum
      fastLt (j + 1) N &&
      fastLe (j * (N - 1)) ((N - 1 - j) * 110) &&
      fastLt (110 ^ j * Nat.factorial (N - 1)) (descFacFast (N + 108) (N - 1))
    else false
  else false

def checkH4ExpoSpan (k : ℕ) : Bool :=
  [1, 2, 3, 4, 5, 6, 7, 8].any (checkH4ExpoJ k)

set_option maxRecDepth 2048 in
private theorem checkH4Expo_7_160 : allRangeFuel 8 7 154 checkH4ExpoSpan = true := by decide
set_option maxRecDepth 2048 in
private theorem checkH4Expo_161_318 : allRangeFuel 8 161 158 checkH4ExpoSpan = true := by decide

/-- **100% Unconditional Pure-Kernel (H4) Exponent Bound (`h4_exponent_le_109_of_span_7_to_318`)**:
For EVERY composite block `(a, b)` of span `k = b - a + 1` with `7 ≤ k ≤ 318`, EVERY exponent `q ≥ 3`
with `a > k ^ q`, if `compositeProd a b` is a perfect `q`-th power, then `q ≤ 109`! -/
theorem h4_exponent_le_109_of_span_7_to_318 {a b k q : ℕ}
    (hblk : IsCompositeBlock a b) (hk_eq : k = b - a + 1)
    (hk7 : 7 ≤ k) (hk318 : k ≤ 318) (hq3 : 3 ≤ q) (ha : k ^ q < a)
    (hpow : IsPerfectPower q (compositeProd a b)) :
    q ≤ 109 := by
  by_contra hq110
  push Not at hq110
  have : NeZero q := ⟨by omega⟩
  have hchk : checkH4ExpoSpan k = true := by
    by_cases h160 : k ≤ 160
    · simpa [show 7 + (k - 7) = k by omega] using
        allRangeFuel_sound _ 8 7 154 checkH4Expo_7_160 (k - 7) (by omega)
    · simpa [show 161 + (k - 161) = k by omega] using
        allRangeFuel_sound _ 8 161 158 checkH4Expo_161_318 (k - 161) (by omega)
  rcases List.any_eq_true.mp hchk with ⟨j, hj_mem, hj_ok⟩
  unfold checkH4ExpoJ at hj_ok
  dsimp only at hj_ok
  split_ifs at hj_ok with hcut_le hdm_lt
  simp only [Bool.and_eq_true, fastLe_iff, fastLt_iff] at hj_ok hcut_le hdm_lt
  rcases hj_ok with ⟨⟨hjN, hcut_mono⟩, hdesc_lt⟩
  let cut := primeCut j
  let S := primesBelowFinset cut
  let O := primesBelowFinset k \ S
  have hS_card : S.card = j := card_primesBelow_primeCut j hj_mem
  have hT_win := compositeBlock_to_roughDeletedWindow hblk hk_eq
    (by have : k ≤ k ^ q := Nat.le_self_pow (by omega) k; omega) hpow
  let T := (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime
  let M := Finset.Icc a (a + k - 1) \ T
  have hm1 : 1 ≤ a := by have := pow_pos (by omega : 0 < k) q; omega
  have hab : a < b := hblk.2.2
  have hM_win : ∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1 :=
    fun x hx => Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  have hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → q ∣ x.factorization p :=
    roughDeleted_rough_dvd hm1 hT_win
  -- Members whose class is supported on S: those divisible by no prime in O
  let F := M.filter (fun x => ∀ p ∈ O, ¬ (p ∣ x))
  have hF_supp : ∀ x ∈ F, classOn q O x = 0 := by
    intro x hx
    have hndvd := (Finset.mem_filter.mp hx).2
    ext ⟨p, hpO⟩
    simp only [classOn, Pi.zero_apply]
    rw [Nat.factorization_eq_zero_of_not_dvd (hndvd p hpO)]
    simp
  have hT_le : T.card ≤ dmax210Small k := by
    have h1 := lemmaD_inner_primes_le_dmax210 (m := a) (k := k)
      (by have : 7 ^ 3 ≤ k ^ q := le_trans (Nat.pow_le_pow_left hk7 3)
            (Nat.pow_le_pow_right (by omega) hq3); omega)
    have h2 := dmax210_le_dmax210Small k
    have heq : a + k - 2 = b - 1 := by omega
    rw [heq] at h1
    exact le_trans h1 h2
  have hM_card : k - dmax210Small k ≤ M.card := by
    have hT_sub : T ⊆ Finset.Icc a (a + k - 1) := by
      intro p hp; have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; rw [Finset.mem_Icc]; omega
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, Nat.card_Icc]; omega
  have hbad_le : (M \ F).card ≤ sumPrimesCut cut k (fun p => (k - 1) / p + 1) primeChunks2184 := by
    rw [sumPrimesCut_eq_sum_sdiff (by omega : k ≤ 2184)]
    have hsub : M \ F ⊆ O.biUnion (fun p => (Finset.Icc a (a + k - 1)).filter (fun x => p ∣ x)) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxM, hxnotF⟩
      have hex : ∃ p ∈ O, p ∣ x := by
        by_contra hnone; push Not at hnone
        exact hxnotF (Finset.mem_filter.mpr ⟨hxM, hnone⟩)
      rcases hex with ⟨p, hpO, hpx⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpO, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxM).1, hpx⟩⟩
    calc
      (M \ F).card ≤ (O.biUnion (fun p => (Finset.Icc a (a + k - 1)).filter (fun x => p ∣ x))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ p ∈ O, ((Finset.Icc a (a + k - 1)).filter (fun x => p ∣ x)).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ O, ((k - 1) / p + 1) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp_prime := (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2
        exact card_multiples_in_window_le a k p (by omega) hp_prime.pos
  let N := k - dmax210Small k - sumPrimesCut cut k (fun p => (k - 1) / p + 1) primeChunks2184
  have hN_le_F : N ≤ F.card := by
    have hF_sub : F ⊆ M := Finset.filter_subset _ M
    have hsd : (M \ F).card = M.card - F.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF_sub]
    omega
  have hjN' : j + 1 < N := hjN
  have hcut_mono' : j * (N - 1) ≤ (N - 1 - j) * 110 := hcut_mono
  have hpow_lt : 110 ^ j < (N + 108).choose 109 := by
    rw [descFacFast_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose] at hdesc_lt
    have hsymm : (N + 108).choose (N - 1) = (N + 108).choose 109 := by
      rw [← Nat.choose_symm (by omega : N - 1 ≤ N + 108)]
      congr 1; omega
    rw [hsymm, mul_comm (Nat.factorial (N - 1))] at hdesc_lt
    exact Nat.lt_of_mul_lt_mul_right hdesc_lt
  -- Pick a subset F' ⊆ F of exact size N
  obtain ⟨F', hF'_sub, hF'_card⟩ := Finset.exists_subset_card_eq hN_le_F
  have hQ_le := lemmaQ_choose_le_pow hq3 (by omega) ha hM_win hM_rough
    (Finset.Subset.trans hF'_sub (Finset.filter_subset _ M)) (by omega)
    (fun x hx => hF_supp x (hF'_sub hx))
  rw [hF'_card, hS_card] at hQ_le
  have hQ_gt := lemmaQ_gt_for_all_ge (N := N) (j := j) (L := 110)
    (by omega) (by decide) hcut_mono' hpow_lt q (by omega)
  omega

end ConsecutiveComposites
