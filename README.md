# Products of Consecutive Composite Integers as Perfect $\ell$-th Powers ($\ell \ge 3$)

Pure-kernel Lean 4 + Mathlib (`v4.35.0`, `0 sorry`, `0 native_decide`, standard axioms `propext`, `Quot.sound`, `Classical.choice` only) formalization accompanying [the companion paper on mathdiscoveries.org](https://mathdiscoveries.org/results/consecutive-composites-perfect-power).

## Scope & Claim Coverage

This repository formalizes **5 of 7 main results** of the companion paper (**6 of 8** proved abstract claims; **11 of 17** proved claims overall), with **193** audited public theorems in `ConsecutiveComposites` and **14** compared theorems in `comparator.json`:

- **Hypothesis-free theorems proved purely in Lean 4:**
  - **Finite-box exclusion (`theoremG_unconditional`, `theorem4_unconditional`):** For all `10,658` pairs `(q, k)` with `q = 4, 5 ≤ k ≤ 2184` or prime `5 ≤ q ≤ 109, 5 ≤ k ≤ 318` and every `m > k ^ q`, no window `[m, m + k - 1]` with an arbitrary interior `< k`-rough subset `T` deleted multiplies to a perfect `q`-th power (and in particular no composite block of span `k` with `a > k ^ q` does).
  - **Signed-combination packing & class sums (`lemmaP_packing_bound`, `lemmaS_distinct_class_sums`):** For `l ≥ 3`, `k ≥ 2`, `m > k ^ l`, every subset `F` of a rough window whose prime-exponent classes modulo `l` are supported on `S` satisfies `|F| ≤ nu l |S|`.
  - **Sharp $B_3$-set bound in $(\mathbb{Z}/4\mathbb{Z})^3$ (`b3Set_zmod4_cube_card_le_four`, `b3Set_zmod4_cube_witness_four`):** Every $B_3$-set in $(\mathbb{Z}/4\mathbb{Z})^3$ has size at most `4` (strictly below `nu 4 3 = 5`), attained by `{0, e_0, e_1, e_2}`.
  - **Counterexample to Bajnok (2017), `arXiv:1705.07444v2`, Theorem C.8 (`bajnok_thm_C8_refuted`):** $A = \{0, 1, 4\} \subseteq \mathbb{Z}/13\mathbb{Z}$ is a $B_3$-set with $|2A - A| + |A - A| = 12 + 7 = 19 > 13$ and $|A|^3 = 27 > 24 = 2 \cdot 13 - 2$. (Scoped to `arXiv:1705.07444v2`; the published 2018 CRC Press print edition has not been checked.)
  - **Small range, short spans, and witnesses (`unique_composite_power_le_500`, `no_composite_power_span_2`, `no_composite_even_power_span_3`, `witness_4_9_cube`, `witness_14_21_square`):** Complete check for `b ≤ 500` and `l ≥ 3`, span-2 and even-power span-3 exclusions, $4 \cdot 6 \cdot 8 \cdot 9 = 12^3$, and $14 \cdot 15 \cdot 16 \cdot 18 \cdot 20 \cdot 21 = 5040^2$.
- **Conditional global reduction (`theorem5_unique_composite_power_from_phase45`, `theorem5_interval_endpoints_from_phase45`):**
  - Lean proves that **assuming `Phase45BaseHyp`** (five upstream hypotheses `(H1)`–`(H5)` covering `a > k ^ l`, the cube case `l = 3`, fourth-power span `k ≤ 2184`, prime-exponent box `9 ≤ k ≤ 318, q ≤ 109`, and span-4 fourth powers), `[4, 9]` is the unique composite block whose product is a perfect `l`-th power for `l ≥ 3`.
  - **`Phase45BaseHyp` is NOT proved in Lean.** It is proved in writing in the companion paper from cited analytic/Diophantine theorems and external computations.
- **Open:** Uniqueness of the square `[14, 21]` for `l = 2` and arbitrary-span rough-deleted windows beyond the finite box.

## Provenance & Review Status

- **Author:** Tyler B. Hughes (`https://mathdiscoveries.org/results/consecutive-composites-perfect-power`)
- **Discovery & formalization:** Generated and checked by AI research agents built and directed by Tyler B. Hughes.
- **Referee status:** No human mathematician has yet refereed the proof. Palomar provides mechanical Lean checking plus automated editorial review, not human peer review.
- **Prior work & attribution:** The identity $4 \cdot 6 \cdot 8 \cdot 9 = 12^3$ was already listed by Saradha and Shorey (*Indag. Math. (N.S.)* 19, 2008, Corollary 2) among two-omission products of consecutive integers and is $a(4)$ of OEIS A036691; $14 \cdot 15 \cdot 16 \cdot 18 \cdot 20 \cdot 21 = 5040^2$ was listed by Mukhopadhyay and Shorey (*Publ. Math. Debrecen* 64, 2004, eq. (11)). The signed-ball polynomials at $\ell = 4, 5$ agree with Bravo, Ruiz, and Trujillo (*Rev. Colombiana Mat.* 46, 2012, Theorems 3 and 7).

## Build & Verify

```sh
lake build
lake env lean ConsecutiveComposites/Verify.lean
```

## Layout

- `Challenge.lean`: Self-contained definitions and 14 theorem statements (`ConsecutiveCompositesChallenge.*`) for Palomar comparison.
- `Solution.lean`: Proofs connecting `ConsecutiveCompositesChallenge.*` to `ConsecutiveComposites.*`.
- `ConsecutiveComposites/`: Complete pure-kernel Lean 4 + Mathlib library (`DefsAndWitnesses.lean`, `LemmaP.lean`, `SpanExclusionsAndMain.lean`, `BhSharpnessAndBajnok.lean`, `Track6ACertDischarge.lean`, `Verify.lean`).
- `comparator.json` & `formalization.yaml`: Palomar Registry v0.4 metadata.
- `.github/workflows/palomar-preflight.yml`: Pinned Palomar mechanical preflight workflow.
