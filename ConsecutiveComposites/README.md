# `ConsecutiveComposites` — Pure-Kernel Lean 4 Proof Library

This directory contains the 28 proof modules and axiom-verification files for the companion paper (*Products of Consecutive Composite Integers as Perfect $\ell$-th Powers ($\ell \ge 3$): Uniquely $4 \cdot 6 \cdot 8 \cdot 9 = 12^3$*).

See [`../README.md`](../README.md) for the full theorem mapping, build instructions, Palomar comparison package (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` covering all **19** compared statements), and scope summary:

- **Main results:** `4 / 7` proved in pure-kernel Lean 4 with no assumed result, the other `3 / 7` conditionally (Theorem 1 and Proposition 7 on seven published theorems, Theorem 3 on `(H1)`–`(H5)`) (`0 sorry` in `Solution.lean` and `ConsecutiveComposites/`, with 19 intentional `sorry` statement placeholders in `Challenge.lean`; `0 native_decide`; standard axioms `{propext, Classical.choice, Quot.sound}` only; zero external compute certificates).
- **Library closure:** `385` explicitly listed public theorems and lemmas queried via `#print axioms` in `ConsecutiveComposites.VerifyDraft2` (`axioms-draft2.out`, `receipt.json`).
- **External and interface boundaries:** `theorem1_unique_composite_power_from_literature`, `theorem1_interval_endpoints_from_literature`, and `phase45BaseHyp_of_literature` depend solely on `AtomicLiteratureHyp` (7 published analytic and Diophantine theorems not yet in Mathlib). Theorem 3 (`theorem5_unique_composite_power_from_phase45`) and Corollary 4 (`theorem5_interval_endpoints_from_phase45`) retain the reduction interface hypothesis `Phase45BaseHyp` (which `phase45BaseHyp_of_literature` discharges from `AtomicLiteratureHyp`). The remaining 14 compared statements and supporting lemmas (`DefsAndWitnesses.lean`, `LemmaP.lean`, `SpanExclusionsAndMain.lean`, `BhSharpnessAndBajnok.lean`, `Track6ACertDischarge.lean`, `PaperLemmasComplete.lean`) are hypothesis-free.

AI systems generated and checked this work. No human mathematician has yet refereed the proof.
