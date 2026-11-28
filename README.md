# Products of Consecutive Composite Integers as Perfect $\ell$-th Powers ($\ell \ge 3$)

Pure-kernel Lean 4 + Mathlib (`v4.35.0`, zero `sorry` in `Solution.lean` and the `ConsecutiveComposites/` proof library — `Challenge.lean` contains the 12 expected Palomar statement placeholders — zero `native_decide`, standard axioms `propext`, `Quot.sound`, `Classical.choice` only) formalization accompanying [the companion paper on mathdiscoveries.org](https://mathdiscoveries.org/results/consecutive-composites-perfect-power).

## Scope & Claim Coverage

This repository formalizes **5 of 7 main results** of the companion paper (**6 of 8** proved abstract claims; **11 of 17** proved claims overall), with **193** audited public theorems in `ConsecutiveComposites` and **12** compared statements in `comparator.json` (matching all 11 Lean-formalized paper claims plus the explicit 4-element sharpness witness for Theorem 9):

- **Four main results proved in Lean on their stated domains without external hypotheses:**
  1. **Finite-box exclusion (Theorem 5, `theoremG_unconditional`):** For all `10,658` pairs `(q, k)` with `q = 4, 5 ≤ k ≤ 2184` or prime `5 ≤ q ≤ 109, 5 ≤ k ≤ 318` and every `m > k ^ q`, no window `[m, m + k - 1]` with an arbitrary interior `< k`-rough subset `T` deleted multiplies to a perfect `q`-th power.
  2. **Signed-combination packing (Theorem 8, `lemmaP_packing_bound`):** For `l ≥ 3`, `k ≥ 2`, `m > k ^ l`, every subset `F` of a rough window whose prime-exponent classes modulo `l` are supported on `S` satisfies `|F| ≤ nu l |S|`.
  3. **Sharp $B_3$-set bound in $(\mathbb{Z}/4\mathbb{Z})^3$ (Theorem 9, `b3Set_zmod4_cube_card_le_four`):** Every $B_3$-set in $(\mathbb{Z}/4\mathbb{Z})^3$ has size at most `4` (strictly below `nu 4 3 = 5`).
  4. **Counterexample to Bajnok (2017), `arXiv:1705.07444v2`, Theorem C.8 (Proposition 10, `bajnok_thm_C8_refuted`):** $A = \{0, 1, 4\} \subseteq \mathbb{Z}/13\mathbb{Z}$ is a $B_3$-set with $|A|^3 = 27 > 24 = 2 \cdot 13 - 2$ (refuting the numerical bound of Theorem C.8 as printed on p. 152) and $|2A - A| + |A - A| = 12 + 7 = 19 > 13$ (refuting the disjointness step of its proof). (In `arXiv:1705.07444v2`, the cited sections—Chapter C pp. 149–172, Chapter G p. 337, and the proofs of Theorem B.8 and Propositions C.36, C.50, and C.51 pp. 385–396—were read in full and v2 was searched in full; p. 158 separately reports from a computer search that cyclic groups of order $\ge 13$ contain $B_3$-sets of size 3 and p. 337 explicitly exhibits the equivalent set $\{1, 3, 9\}$ under $u \mapsto 2u + 1$; this theorem adds the explicit Lean 4 proof verifying both facts. Unrelated chapters of the 488-page preprint and the published 2018 CRC Press print edition have not been checked.)
- **Fifth main result — conditional global reduction (Theorem 3, `theorem5_unique_composite_power_from_phase45`):**
  5. Lean proves that **assuming `Phase45BaseHyp`** (five upstream hypotheses `(H1)`–`(H5)` covering `a > k ^ l`, the cube case `l = 3`, fourth-power span `k ≤ 2184`, prime-exponent box `9 ≤ k ≤ 318, q ≤ 109`, and span-4 fourth powers), `[4, 9]` is the unique composite block whose product is a perfect `l`-th power for `l ≥ 3`.
  - **`Phase45BaseHyp` is NOT proved in Lean.** It is proved in writing in Proposition 7 of the companion paper from cited analytic/Diophantine theorems and external computations.
- **Supporting compared statements (7 additional targets in `comparator.json`):** Corollary 4 (`theorem5_interval_endpoints_from_phase45`, conditional on `Phase45BaseHyp`), Corollary 6 (`theorem4_unconditional`), Lemma 14 (`lemmaS_distinct_class_sums`, adapting Erdős–Selfridge 1975 Lemma 1), Proposition 12 (`unique_composite_power_le_500`, small range `b ≤ 500`), sharpness witness `b3Set_zmod4_cube_witness_four` (`{0, e_0, e_1, e_2}` for Theorem 9), Lemma 11 (`witness_4_9_cube`, $4 \cdot 6 \cdot 8 \cdot 9 = 12^3$), and Lemma 13 (`witness_14_21_square`, $14 \cdot 15 \cdot 16 \cdot 18 \cdot 20 \cdot 21 = 5040^2$).
- **Open:** Uniqueness of the square `[14, 21]` for `l = 2` (Conjecture 18) and arbitrary-span rough-deleted windows beyond the finite box (Conjecture 19).

## Provenance & Review Status

- **Author:** Tyler B. Hughes (`https://mathdiscoveries.org/results/consecutive-composites-perfect-power`)
- **Discovery & formalization:** Generated and checked by AI research agents built and directed by Tyler B. Hughes.
- **Referee status:** No human mathematician has yet refereed the proof. Local build, axiom audit, and Comparator checks passed on this package; Palomar provides mechanical Lean checking plus automated editorial review (not human peer review) and is pending public submission.
- **Prior work & attribution:** Lemma 14 (`lemmaS_distinct_class_sums`) adapts Erdős and Selfridge (*Illinois J. Math.* 19, 1975, Lemma 1). The identity $4 \cdot 6 \cdot 8 \cdot 9 = 12^3$ was already listed by Saradha and Shorey (*Indag. Math. (N.S.)* 19, 2008, Corollary 2) among two-omission products of consecutive integers and is $a(4)$ of OEIS A036691; $14 \cdot 15 \cdot 16 \cdot 18 \cdot 20 \cdot 21 = 5040^2$ was listed by Mukhopadhyay and Shorey (*Publ. Math. Debrecen* 64, 2004, eq. (11)). Overlapping one-omission, zero-deletion (`d = 1`), and packing subcases in the compared domains are also covered by Saradha (*Acta Arith.* 82, 1997, Theorem 1(a)), Saradha and Shorey (*Acta Arith.* 99, 2001, Theorem 1; *Compos. Math.* 138, 2003, Theorem 1), Hanrot, Saradha, and Shorey (*Acta Arith.* 99, 2001, p. 14), Bennett (*Bull. London Math. Soc.* 36, 2004, Corollary 1.5), Bennett, Bruin, Győry, and Hajdu (*Proc. London Math. Soc.* 92, 2006, Theorem 1.1), Győry, Hajdu, and Pintér (*Compos. Math.* 145, 2009, Theorem 1.1), Hajdu, Tengely, and Tijdeman (*Publ. Math. Debrecen* 74, 2009, Theorem 2.1), Hajdu and Kovács (*J. Number Theory* 131, 2011, Theorem 1), Das, Laishram, Saradha, and Sharma (`arXiv:2105.02792v4` / *Int. J. Number Theory* 19, 2023, Theorem 1.1, integer inputs only), Pratt (`arXiv:2512.17821`, 2025, Theorem 1.1), and Bennett (*Acta Arith.* 210, 2023; public IMPAN abstract read verbatim, full text paywalled and unavailable `[to check]`, no unread internal theorem number claimed). Theorem 3 of Bravo, Ruiz, and Trujillo (*Rev. Colomb. Mat.* 46, 2012) gives a general formula for $|2A - A|$. For $A = \{0, 1, 4\} \subseteq \mathbb{Z}/13\mathbb{Z}$, this package independently proves $|2A - A| = 12$ and uses it in `bajnok_thm_C8_refuted`. Their Theorem 7 gives the corresponding formula for $|2A - 2A|$ on nonempty $B_4$-sets.

## Build & Verify

```sh
lake build
lake env lean ConsecutiveComposites/Verify.lean
```

## Layout

- `Challenge.lean`: Self-contained definitions and 12 theorem statements (`ConsecutiveCompositesChallenge.*`) with Palomar `sorry` placeholders for comparison.
- `Solution.lean`: Zero-`sorry` proofs connecting `ConsecutiveCompositesChallenge.*` to `ConsecutiveComposites.*`.
- `ConsecutiveComposites/`: Complete zero-`sorry` pure-kernel Lean 4 + Mathlib library (`DefsAndWitnesses.lean`, `LemmaP.lean`, `SpanExclusionsAndMain.lean`, `BhSharpnessAndBajnok.lean`, `Track6ACertDischarge.lean`, `Verify.lean`).
- `comparator.json` & `formalization.yaml`: Palomar Registry v0.4 metadata.
- `.github/workflows/palomar-preflight.yml`: Pinned Palomar mechanical preflight workflow.
