# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-arithmetic verification engine for consecutive composite perfect powers. | Sections 1, 2, 3, 4, 7 | 4 s |
| `paper/evidence/phase4/code/brute.c` | Every block of consecutive composites [m, n] with n <= N whose product is a perfect power, by exact exponent bookkeeping. | Sections 4, 7 | not run for this page |
| `paper/evidence/phase4/code/thma.py` | See the comment at its top; it also names files that are not here | Section 7 | not run for this page; used by `evidence/replay.py` |
| `paper/evidence/phase5/check/code/count_bound.py` | Checker's recomputation of Corollary C (report sections 3.5 and 3.6). | Section 7 | not run for this page; used by `evidence/phase5/check/code/expo_bound.py`, `evidence/phase5/check/code/size_bound.py` |
| `paper/evidence/phase5/check/code/exact.c` | Checker's search for Lemma E (report section 3.8). | Section 7 | not run for this page |
| `paper/evidence/phase5/check/code/expo_bound.py` | Checker's recomputation of Theorem 3 and the open pairs (report 3.10). | Section 7 | not run for this page |
| `paper/evidence/phase5/check/code/geom.c` | Checker's search for Lemma G (report section 3.7). | Section 7 | not run for this page |
| `paper/evidence/phase5/check/code/k_table.py` | Checker's recomputation of the collision budgets of Lemma K (c). | Section 7 | not run for this page |
| `paper/evidence/phase5/check/code/size_bound.py` | Checker's recomputation of Theorem 2 (report section 3.5), inequality (W1). | Section 7 | not run for this page |
| `paper/evidence/phase5/check/code/tail.py` | Checker's recomputation of Corollary T1 (report section 3.4). | Sections 3, 7 | not run for this page |
| `paper/evidence/replay.py` | Replay the finite computations supporting the written proof. | Section 7 | not run for this page |
| `paper/figures/make_box_coverage_and_packing.py` | The finite box by mechanism, and the packing values against two bounds. | not named in the text | 2 s |
| `paper/figures/make_discovery_architecture.py` | Discovery and proof architecture: what was found, how, and how proved. | not named in the text | 1 s |
| `paper/figures/make_hero_graphic.py` | Page-1 banner: the two blocks, the classification and the proof tiers. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and gmpy2, matplotlib, mpmath, numpy, sympy.
The programs in C need a C compiler.

A folder that the paper names is here inside `paper/`: `evidence/` is `paper/evidence/`.

These files belong to the edition 2026-12-28-v12 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `897783d7a8a1f8801b4e9b9ee867a4a984159038db429fea08b545f87d541c0c`; of this copy: `d6e74585ef02038eafb968db5d69c83bd69631ca43eb76868c3244a261eecc64`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `9b93412ff807f9534ce9848159274d37d081e09284ac2a73c674c40dbc379366`; of this copy: `fd841e3691116ea2b777365c7a9dbbc0b84d3a666b5fb56b97f3e9a94708bcd4`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `3dcad308ae3e242c5ce97f3df8eb2a6c9b0f6b174990496c690be35653bc140a`; of this copy: `45e09b7f8fc52bfba7c4e006171ffb5c92372266510055b00e919f5891ffd5ae`.
