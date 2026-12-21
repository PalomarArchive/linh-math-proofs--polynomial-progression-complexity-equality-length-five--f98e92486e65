# Complexity Equality for Short Polynomial Progressions and Prime-Characteristic Breakdown

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/polynomial-progression-complexity-equality-length-five/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/polynomial-progression-complexity-equality-length-five/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25431903](https://doi.org/10.5281/zenodo.25431903)  
**Source Problem:** [arXiv:2603.18974](https://arxiv.org/abs/2603.18974)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview (page 1)](OVERVIEW-1.png)](OVERVIEW.pdf)
[![Research Overview (page 2)](OVERVIEW-2.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/polynomial-progression-complexity-equality-length-five/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/polynomial-progression-complexity-equality-length-five/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25431903)

We determine the exact degree and characteristic boundaries for low-degree rigidity between scalar and polarized complexity of polynomial progressions, resolving equality through length ℓ = 5 in characteristic 0. First, a box-degree multivariate Hermite–Hasse bound on the ultrametric degree tree yields tropical upper bounds, sharp degree-profile dominance, caterpillar rigidity, and maximal-degree scalar extraction for polarized relations in characteristic 0 or exceeding the maximum partial degree. Second, quadratic and characteristic-0 cubic diagonal-derivative rigidity show that algebraic complexity at most 2 forces equality with polarized complexity in arbitrary length; paired with maximal-degree extraction, all five notions—Weyl, algebraic, polarized, true, and Host–Kra complexity—coincide at every position for all integral progressions of length ℓ ≤ 5, forcing any separation to ℓ ≥ 6. Finally, over F_p[x] for every prime p ≥ 5, we construct progressions separating sub-p algebraic complexity 2 from polarized complexity at least 3, including an explicit 128-term witness over F_5[x].

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 18 Lean modules (8,204 lines total), including the 107-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (107 lines, SHA-256 `9680840cedc08103…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `PolyProgComplexityLengthFive.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `PolyProgComplexityLengthFive.EssentiallyDistinct` | Every a_i (i in Fin ℓ) and every difference a_i - a_j (i != j) has positive degree (nonconstant) |
| `PolyProgComplexityLengthFive.coord` | Shift polynomial tuple (0, a_1, ..., a_ℓ) cast from Z[t] to Q[t] |
| `PolyProgComplexityLengthFive.scalarCoord` | Position j of the progression P_j = m + a_j(n) in Q[m, n] (m = X 0, n = X 1) |
| `PolyProgComplexityLengthFive.polarCoord` | The l-th polarized copy P_j^(l) = m_l + a_j(n_l) in Q[m_1, n_1, ..., m_h, n_h] (m_l = X (l, 0), n_l = X (l, 1)) |
| `PolyProgComplexityLengthFive.IsScalarRelation` | Scalar algebraic relation sum_{j=0}^ℓ Q_j(P_j) = 0 in Q[m, n] with Q_j in Q[t] |
| `PolyProgComplexityLengthFive.IsPolarizedRelation` | Polarized relation sum_{j=0}^ℓ R_j(P_j^(1), ..., P_j^(h)) = 0 in R_0^{tensor h} with R_j in Q[U_1, ..., U_h] |
| `PolyProgComplexityLengthFive.PolarizedDominatedByScalar` | Pi_i <= A_i at every position 0 <= i <= ℓ: every polarized relation with R_i != 0 admits a scalar relation with deg_tot(R_i) <= deg(Q_i) |
| `PolyProgComplexityLengthFive.main_target` | Theorem 1.2 (algebraic core): for all 1 <= ℓ <= 5 and essentially distinct a_1, ..., a_ℓ in Z[t], PolarizedDominatedByScalar a holds over Q |

**Scope:** Formalizes the algebraic core of Theorem 1.2 in Lean with zero custom axioms (PolyProgComplexityLengthFive.main_target): for every 1 <= ℓ <= 5 and every tuple a : Fin ℓ -> Z[t] of essentially distinct integer polynomials (every a_i and every difference a_i - a_j for i != j has positive natDegree), every polarized relation sum_{j=0}^ℓ R_j(P_j^(1), ..., P_j^(h)) = 0 in Q[m_1, n_1, ..., m_h, n_h] with R_i != 0 is dominated at position i by a scalar relation sum_{j=0}^ℓ Q_j(P_j) = 0 in Q[m, n] with totalDegree(R_i) <= natDegree(Q_i), establishing Pi_i <= A_i at every position 0 <= i <= ℓ over Q.

**Mechanization boundary:** The algebraic core of Theorem 1.2 (Pi_i <= A_i over Q at every position, for 1 <= ℓ <= 5 and essentially distinct shifts a_j in Z[t]) is formally verified in Lean using only the standard axioms (PolyProgComplexityLengthFive.main_target). The formal statement covers shifts in Z[t] only; the integer-valued shifts a_j in Q[n] with a_j(Z) ⊆ Z allowed in Theorem 1.2(b) (e.g. n(n-1)/2) follow by a non-mechanized one-line reduction: clear a common denominator λ and apply the Q-algebra automorphisms m -> m/λ, m_l -> m_l/λ, which preserve every deg Q_i, every deg_tot R_i, and essential distinctness. All remaining results in RESEARCH_NOTE.pdf—the general statements of Theorems 1.1 and 1.3, Lemmas 2.2, 3.1, 5.1-5.2, Propositions 3.2 and 5.3, and Settings Poly and Laur over arbitrary fields K—are proved analytically. The ergodic and Gowers-norm equalities in Theorem 1.2(b) invoke Kuca (2023, Theorem 1.18) and Gupta (2026, Theorem 1.2) externally. The covering and avoidance properties of the explicit N = 128 witness over F_5[x] (Proposition 5.3) are established by a direct finite enumeration, fully specified in the proof of Proposition 5.3, over the 1140 three-element subsets of the 20-element set S' and all sums of at most three elements of F ∪ S' using an element of S'; no script is archived, and the identities for f_v are hand-checkable.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=18 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `9680840cedc08103…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/polynomial-progression-complexity-equality-length-five
cd polynomial-progression-complexity-equality-length-five
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms PolyProgComplexityLengthFive.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BadShape.lean`](BadShape.lean), [`Basic.lean`](Basic.lean), [`Clusters.lean`](Clusters.lean), [`Extraction.lean`](Extraction.lean), [`Hasse.lean`](Hasse.lean), [`ParentStep.lean`](ParentStep.lean), +10 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_polynomial_progression_complexity_equality_length_five,
  author       = {Linh V. H. Le},
  title        = {Complexity Equality for Short Polynomial Progressions and Prime-Characteristic Breakdown},
  year         = {2026},
  doi          = {10.5281/zenodo.25431903},
  url          = {https://doi.org/10.5281/zenodo.25431903}
}
```
