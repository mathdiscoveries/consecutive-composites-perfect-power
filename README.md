# Products of Consecutive Composite Integers as Perfect $\ell$-th Powers ($\ell \ge 3$)

Pure-kernel Lean 4 + Mathlib (`v4.35.0`, zero `sorry` in `Solution.lean` and the `ConsecutiveComposites/` proof library — `Challenge.lean` contains the 18 expected Palomar statement placeholders — zero `native_decide`, standard axioms `propext`, `Quot.sound`, `Classical.choice` only) formalization accompanying [the companion paper on mathdiscoveries.org](https://mathdiscoveries.org/results/consecutive-composites-perfect-power).

## Scope & Claim Coverage (Draft 2 — Zero Compute Certificates)

This repository formalizes **7 of 7 main results** of the companion paper Draft 2 (**8 of 8** proved abstract claims; **16 of 16** proved claims overall, leaving only the two open conjectures), with **385** audited public theorems across the 30-file closure of `ConsecutiveComposites.VerifyDraft2` and **18** compared statements in `comparator.json` (all 16 proved claims of Draft 2's trust boundary plus the interval form of Theorem 1 and the explicit 4-element sharpness witness for Theorem 9):

- **All five Phase-5 computations and all five upstream reductions `(H1)`–`(H5)` are proved inside Lean 4's pure kernel** (from `AtomicLiteratureHyp`: finite kernel ranges cover cubes `6 <= k <= 4199`, `l = 4` on `2185 <= k <= 18499`, and odd `l >= 5` on `319 <= k <= 3199` without `AtomicLiteratureHyp` for blocks with `a > k^l` (the regime supplied by `(H1)`; internal steps of `phase45BaseHyp_of_literature`, not separately compared), while analytic tails beyond `k = 4199`, `18499`, and `3199` use Dusart 2010 Thm 6.9, and explicit Brun–Titchmarsh for `k >= 100000`) (`Phase5CubeExactAndZeroCert.lean`, `Phase45Assembly.lean`, `Step4PrimeGapChain.lean`, `SmallRangeAndExponentBound.lean`, `CollisionAndCountLemmas.lean`, `TailAndAnalyticBounds.lean`, `Phase5LogAndSizeSound.lean`, `Phase5AnalyticTails.lean`, `Phase5ExactCertA/B.lean`, `Phase5GeomKernel.lean`, `Phase5GeomCertA-D.lean`, `Phase5CubeGeomDischarge.lean`, `Phase5CubeCountDischarge.lean`, `Phase5SizeSp30.lean`, `Phase5SizeLogAndPrimes.lean`, `Phase5SizeComp4/5.lean`, `Phase5SizeBoundCerts.lean`).
- **Conditional main results (2 of 7 main results — Proposition 7 and Theorem 1):**
  1. **Proposition 7 (`phase45BaseHyp_of_literature`):** Proves all five fields `(H1)`–`(H5)` of `Phase45BaseHyp` inside Lean 4's pure kernel solely from `AtomicLiteratureHyp` (7 published analytic and Diophantine theorems not yet in Mathlib: Erdős–Selfridge 1975 Thm 1, Bennett 2004 Thm 1.2, Saradha–Shorey one-omitted theorem, Saradha–Shorey 2008 Cor 2, Dusart 2010 Prop 6.8 & Thm 6.9, and explicit Brun–Titchmarsh quoted from Heath-Brown 2002 / Montgomery–Vaughan 1973), with **zero external compute certificates** and **zero unformalized original glue**.
  2. **Theorem 1 (`theorem1_unique_composite_power_from_literature` and interval form `theorem1_interval_endpoints_from_literature`):** For every $\ell \ge 3$ and every composite block $[a, b]$, the product of composites in $[a, b]$ is a perfect $\ell$-th power if and only if $a = 4$, $b = 9$, and $\ell = 3$, depending solely on `AtomicLiteratureHyp`.
- **Conditional reduction interface (1 of 7 main results — Theorem 3 & Corollary 4):**
  3. **Theorem 3 (`theorem5_unique_composite_power_from_phase45`) and Corollary 4 (`theorem5_interval_endpoints_from_phase45`):** Conditional on `Phase45BaseHyp` (which is itself proved from `AtomicLiteratureHyp` by Proposition 7).
- **Hypothesis-free main results and supporting claims (4 of 7 main results + all supporting lemmas):**
  4. **Finite-box exclusion (Theorem 5, `theoremG_unconditional`; Corollary 6, `theorem4_unconditional`):** All `10,658` pairs $(q, k)$ with $q = 4, 5 \le k \le 2184$ or prime $5 \le q \le 109, 5 \le k \le 318$ and $m > k^q$, hypothesis-free in Lean.
  5. **Signed-combination packing (Theorem 8, `lemmaP_packing_bound`) and distinct class sums (Lemma 14, `lemmaS_distinct_class_sums`).**
  6. **Sharp $B_3$-set bound in $(\mathbb{Z}/4\mathbb{Z})^3$ (Theorem 9, `b3Set_zmod4_cube_card_le_four`, and witness `b3Set_zmod4_cube_witness_four`).**
  7. **Counterexample to Bajnok (2017), `arXiv:1705.07444v2`, Theorem C.8 (Proposition 10, `bajnok_thm_C8_refuted`):** $A = \{0, 1, 4\} \subseteq \mathbb{Z}/13\mathbb{Z}$.
  8. **Supporting lemmas (all hypothesis-free):** Lemmas 11 and 13 (`witness_4_9_cube`, `witness_14_21_square`), Proposition 12 (`unique_composite_power_le_500`), and Lemmas 15–17 (`lemmaK_complete`, `lemmaW_complete`, `lemmaC_complete` in `PaperLemmasComplete.lean`).
- **Open questions (not proved):** Conjecture 18 (uniqueness of the square $14 \cdot 15 \cdot 16 \cdot 18 \cdot 20 \cdot 21 = 5040^2$) and Conjecture 19 (rough-deleted windows of arbitrary span).

## Build & Verify

```sh
lake build ConsecutiveComposites ConsecutiveComposites.VerifyDraft2
lake env lean ConsecutiveComposites/VerifyDraft2.lean
```

To verify the Palomar challenge/solution pair locally:

```sh
lake build Challenge Solution
```

## Layout

- `ConsecutiveComposites.lean`: Root module importing the full Draft 2 library closure (including `Phase5CubeExactAndZeroCert` and `PaperLemmasComplete`).
- `ConsecutiveComposites/`: Complete zero-`sorry` pure-kernel Lean 4 + Mathlib library (28 proof modules + `VerifyDraft2.lean` / `Verify.lean`, `axioms-draft2.out`, and `receipt-draft2.json`).
- `Challenge.lean` & `Solution.lean`: Self-contained definitions and 18 compared theorem statements (`ConsecutiveCompositesChallenge.*`) with zero-`sorry` bridges in `Solution.lean`.
- `comparator.json` & `formalization.yaml`: Palomar Registry v0.4 metadata covering all 18 compared statements.

## Provenance & Review Status

AI research agents built and directed by Tyler B. Hughes generated and checked this work. No human mathematician has yet refereed the proof.
