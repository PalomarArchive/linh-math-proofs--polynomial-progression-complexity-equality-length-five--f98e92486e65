# Review guide: Complexity Equality for Short Polynomial Progressions and Prime-Characteristic Breakdown

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25431903](https://doi.org/10.5281/zenodo.25431903)
- **Source problem:** [arXiv:2603.18974](https://arxiv.org/abs/2603.18974)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 107 | `9680840cedc08103d1462f7262ca65e64cc80f7fb79a20ad53ce085fa482ce13` |
| [`comparator.json`](comparator.json) | 12 | `087fc9e939f9b13e36e4f403834e4c5e91beb689bc166783777fb87451a31682` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `PolyProgComplexityLengthFive.main_target`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# Polarized = Scalar Algebraic Complexity for Polynomial Progressions of Length `ℓ ≤ 5`

Formalization of the algebraic core of Theorem 1.2 (*Complete complexity equality for length
`≤ 5` in characteristic `0`*) of the standalone sequel
`polynomial-progression-complexity-equality-length-five` to the open problem
`\label{Pr: upper bound on complexity}` (algebraic complexity, Section 6.1) of
Borys Kuca, *Joint ergodicity — 40 years on*, `arXiv:2603.18974` (2026).

Statement formalized: for every integral polynomial progression
`P⃗(m, n) = (m, m + a₁(n), …, m + a_ℓ(n))` with `1 ≤ ℓ ≤ 5` and `a₁, …, a_ℓ ∈ ℤ[t]`
essentially distinct, the *polarized* positional complexity `Π_i(P⃗)` equals the *scalar*
(algebraic) positional complexity `𝒜_i(P⃗)` at every position `0 ≤ i ≤ ℓ`.
Since `𝒜_i ≤ Π_i` holds trivially (take `h = 1`), the content is `Π_i ≤ 𝒜_i`: every
polarized relation is dominated, coordinatewise in total degree, by a scalar relation.
(The ergodic notions `𝒲_i, 𝒯_i, 𝓗𝓚_i` of the spec are not part of this Lean statement.)

Characteristic `0` is realized by working over `K = ℚ` (relations over `ℤ` and over `ℚ`
coincide up to clearing denominators).

## Notation Dictionary
- `a : Fin ℓ → ℤ[t]` : the polynomials `a₁, …, a_ℓ`; `coord a : Fin (ℓ+1) → ℤ[t]` is
  `(0, a₁, …, a_ℓ)`, so position `j` of the progression is `P_j = m + coord a j (n)`.
- `EssentiallyDistinct a` : every `a_i` and every `a_i - a_j` (`i ≠ j`) is nonconstant
  (`arXiv:2603.18974`, Sections 3.2 & 6.1).
- `scalarCoord a j ∈ ℚ[m, n]` (`MvPolynomial (Fin 2) ℚ`, `m = X 0`, `n = X 1`) : `P_j = m + a_j(n)`.
- `polarCoord a h j l ∈ R₀^{⊗h} = ℚ[m₁, n₁, …, m_h, n_h]` (`MvPolynomial (Fin h × Fin 2) ℚ`,
  `m_l = X (l, 0)`, `n_l = X (l, 1)`) : the `l`-th polarized copy `P_j^{(l)} = m_l + a_j(n_l)`.
- `IsScalarRelation a Q` : `∑_{j=0}^{ℓ} Q_j(P_j) = 0` in `ℚ[m, n]` for `Q_j ∈ ℚ[t]`.
- `IsPolarizedRelation a h R` : `∑_{j=0}^{ℓ} R_j(P_j^{(1)}, …, P_j^{(h)}) = 0` in `R₀^{⊗h}`
  for `R_j ∈ ℚ[U₁, …, U_h]`.
- `PolarizedDominatedByScalar a` (`Π_i ≤ 𝒜_i` for all `i`) : for every `h`, every polarized
  relation `R` and every position `i` with `R_i ≠ 0`, there is a scalar relation `Q` with
  `deg_tot R_i ≤ deg Q_i`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

/-- Essentially distinct integer polynomials (`arXiv:2603.18974`, Sections 3.2 & 6.1): every
`a_i` and every difference `a_i - a_j` (`i ≠ j`) is nonconstant. -/
def EssentiallyDistinct {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) : Prop :=
  (∀ i : Fin ℓ, 0 < (a i).natDegree) ∧
  (∀ i j : Fin ℓ, i ≠ j → 0 < (a i - a j).natDegree)

/-- The shift polynomials of the progression `m, m + a₁(n), …, m + a_ℓ(n)`:
position `0` carries `0`, position `j + 1` carries `a_{j+1}`, all cast to `ℚ[t]`. -/
noncomputable def coord {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) (j : Fin (ℓ + 1)) : Polynomial ℚ :=
  Polynomial.map (Int.castRingHom ℚ)
    ((Fin.cons (0 : Polynomial ℤ) a : Fin (ℓ + 1) → Polynomial ℤ) j)

/-- Position `j` of the progression, `P_j = m + a_j(n) ∈ ℚ[m, n]` with `m = X 0`, `n = X 1`. -/
noncomputable def scalarCoord {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) (j : Fin (ℓ + 1)) :
    MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 + Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (coord a j)

/-- The `l`-th polarized copy `P_j^{(l)} = m_l + a_j(n_l)` of position `j`, living in
`R₀^{⊗h} = ℚ[m₁, n₁, …, m_h, n_h]` with `m_l = X (l, 0)`, `n_l = X (l, 1)`. -/
noncomputable def polarCoord {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) (h : ℕ) (j : Fin (ℓ + 1))
    (l : Fin h) : MvPolynomial (Fin h × Fin 2) ℚ :=
  MvPolynomial.X (l, 0) +
    Polynomial.aeval (MvPolynomial.X (l, 1) : MvPolynomial (Fin h × Fin 2) ℚ) (coord a j)

/-- A scalar algebraic relation `∑_{j=0}^{ℓ} Q_j(m + a_j(n)) = 0` in `ℚ[m, n]`
(`arXiv:2603.18974`, eq. `(E: algebraic independence)`). -/
def IsScalarRelation {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) (Q : Fin (ℓ + 1) → Polynomial ℚ) :
    Prop :=
  ∑ j : Fin (ℓ + 1), Polynomial.aeval (scalarCoord a j) (Q j) = 0

/-- A polarized relation `∑_{j=0}^{ℓ} R_j(P_j^{(1)}, …, P_j^{(h)}) = 0` in `R₀^{⊗h}`. -/
def IsPolarizedRelation {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) (h : ℕ)
    (R : Fin (ℓ + 1) → MvPolynomial (Fin h) ℚ) : Prop :=
  ∑ j : Fin (ℓ + 1), MvPolynomial.aeval (polarCoord a h j) (R j) = 0

/-- `Π_i(P⃗) ≤ 𝒜_i(P⃗)` at every position `i`: each polarized relation is dominated at
position `i` (in total degree) by the degree at position `i` of some scalar relation. -/
def PolarizedDominatedByScalar {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) : Prop :=
  ∀ (h : ℕ) (R : Fin (ℓ + 1) → MvPolynomial (Fin h) ℚ), IsPolarizedRelation a h R →
    ∀ i : Fin (ℓ + 1), R i ≠ 0 →
      ∃ Q : Fin (ℓ + 1) → Polynomial ℚ, IsScalarRelation a Q ∧
        (R i).totalDegree ≤ (Q i).natDegree

/-- **Main target** (Theorem 1.2, algebraic core): for every integral polynomial progression
`m, m + a₁(n), …, m + a_ℓ(n)` of length `1 ≤ ℓ ≤ 5` with essentially distinct
`a₁, …, a_ℓ ∈ ℤ[t]`, polarized and scalar algebraic complexities agree at every position
(`Π_i = 𝒜_i`, equivalently `Π_i ≤ 𝒜_i`). -/
theorem main_target :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ 5 →
      ∀ (a : Fin ℓ → Polynomial ℤ), EssentiallyDistinct a → PolarizedDominatedByScalar a := by
  sorry

end PolyProgComplexityLengthFive

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Formalizes the algebraic core of Theorem 1.2 in Lean with zero custom axioms (PolyProgComplexityLengthFive.main_target): for every 1 <= ℓ <= 5 and every tuple a : Fin ℓ -> Z[t] of essentially distinct integer polynomials (every a_i and every difference a_i - a_j for i != j has positive natDegree), every polarized relation sum_{j=0}^ℓ R_j(P_j^(1), ..., P_j^(h)) = 0 in Q[m_1, n_1, ..., m_h, n_h] with R_i != 0 is dominated at position i by a scalar relation sum_{j=0}^ℓ Q_j(P_j) = 0 in Q[m, n] with totalDegree(R_i) <= natDegree(Q_i), establishing Pi_i <= A_i at every position 0 <= i <= ℓ over Q.
- **Mechanization boundary:** The algebraic core of Theorem 1.2 (Pi_i <= A_i over Q at every position, for 1 <= ℓ <= 5 and essentially distinct shifts a_j in Z[t]) is formally verified in Lean using only the standard axioms (PolyProgComplexityLengthFive.main_target). The formal statement covers shifts in Z[t] only; the integer-valued shifts a_j in Q[n] with a_j(Z) ⊆ Z allowed in Theorem 1.2(b) (e.g. n(n-1)/2) follow by a non-mechanized one-line reduction: clear a common denominator λ and apply the Q-algebra automorphisms m -> m/λ, m_l -> m_l/λ, which preserve every deg Q_i, every deg_tot R_i, and essential distinctness. All remaining results in RESEARCH_NOTE.pdf—the general statements of Theorems 1.1 and 1.3, Lemmas 2.2, 3.1, 5.1-5.2, Propositions 3.2 and 5.3, and Settings Poly and Laur over arbitrary fields K—are proved analytically. The ergodic and Gowers-norm equalities in Theorem 1.2(b) invoke Kuca (2023, Theorem 1.18) and Gupta (2026, Theorem 1.2) externally. The covering and avoidance properties of the explicit N = 128 witness over F_5[x] (Proposition 5.3) are established by a direct finite enumeration, fully specified in the proof of Proposition 5.3, over the 1140 three-element subsets of the 20-element set S' and all sums of at most three elements of F ∪ S' using an element of S'; no script is archived, and the identities for f_v are hand-checkable.
- **Statement divergences from source paper:** Challenge.lean formalizes the polynomial progression case P_j = m + a_j(n) with a_j in Z[t] cast to Q[t] (R = Q[t], K = Q, c_j = 1, a_0 = 0), and states the nontrivial direction Pi_i <= A_i (the trivial reverse A_i <= Pi_i follows by taking h = 1). It requires 1 <= ℓ <= 5 (matching the range 2 <= N <= 6 of Theorem 1.2(b)) and assumes essential distinctness in place of the normalization a_j(0) = 0 of Theorem 1.2(b). It covers shifts in Z[t] only, not the integer-valued shifts in Q[n] of Theorem 1.2(b), which follow by the non-mechanized rescaling m -> m/λ. It does not formalize the ergodic/dynamical notions W_i, T_i, HK_i, Settings Poly and Laur over arbitrary fields K, the general statement of Theorem 1.1 for arbitrary N, or the positive-characteristic breakdown in Theorem 1.3 and Proposition 5.3.

## 3. Proof architecture and module map

Section 1 introduces scalar and polarized complexities under Settings Poly (multivariate polynomial rings) and Laur (nonnegative-degree Laurent subalgebras including smooth projective curve coordinate rings), situates the work alongside Kuca (2023, 2026), Gupta (2026), and our companion paper (2026), and states Theorems 1.1-1.3. Section 2 defines tropical tree certificates and tropical capacities B_i^trop (Definition 2.1) and proves the box-degree multivariate Hermite-Hasse shifted-sum bound (Lemma 2.2) requiring only char(K) = 0 or char(K) > max_l q_l. Section 3 proves Theorem 1.1 by lifting Lemma 2.2 up the ultrametric degree tree (Lemma 3.1), establishing caterpillar rigidity, the exact spine weight law, per-factor divisibility, and Lagrange proportionality at maximal degree D = N - 2 (Proposition 3.2), and directly proving 1-dimensional affine-pencil rigidity with a univariate Lagrange identity at L = 0 and uniform-exponent scalar extraction via tensor-slot functionals for all L >= 1 (Theorem 1.1(c)(ii)-(iii)). Section 4 proves Theorem 1.2 by Hasse-differentiating to degree d in {1, 2, 3}, projecting onto minimal tensor support I, resolving the sole cubic obstruction u^2 v - u v^2 in characteristic 0 via derivation-integration, and combining with Theorem 1.1(c) at N = 6 to obtain complete five-way complexity equality for all ℓ <= 5. Section 5 proves Theorem 1.3 via a telescoping mod-p antisymmetric identity realized on disjoint 2-bit character blocks (Lemma 5.1), a probabilistic covering-avoidance set via Janson's lower-tail inequality and 4-disjoint bowties (Lemma 5.2), base-p digit isolation eliminating all scalar relations of degree 3 <= k <= p - 1, and an explicit N = 128 witness on F_2^7 over F_5[x] (Proposition 5.3).

Total Lean source: **18 modules** (**8,204 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BadShape.lean`](BadShape.lean) | 580 | BadShape: mixed top monomials are impossible below the root (Theorem 1.1(3c), `L ≥ 1`) — `bad_shape_contra` (L395) |
| [`Basic.lean`](Basic.lean) | 125 | Basic: general-index polarized and scalar relations, weights, and shift maps — `PRing` (L34), `pc` (L37), `polSum` (L41), `PolRel` (L46), `sc` (L50), `ScalRel` (L54), +15 more |
| [`Challenge.lean`](Challenge.lean) | 107 | Polarized = Scalar Algebraic Complexity for Polynomial Progressions of Length `ℓ ≤ 5` — `EssentiallyDistinct` (L55), `coord` (L61), `scalarCoord` (L66), `polarCoord` (L72), `IsScalarRelation` (L79), `IsPolarizedRelation` (L84), +2 more |
| [`Clusters.lean`](Clusters.lean) | 175 | Clusters: the children of a node of the ultrametric degree tree (Section 1, tree `𝒯`) — `topDeg` (L24), `cluster_decomp` (L27), `cluster_two_children` (L45), `cluster_child_card_lt` (L79), `cluster_child_deg` (L90), `cluster_rep_shape` (L111), +4 more |
| [`Extraction.lean`](Extraction.lean) | 496 | Extraction: from a good polarized top part to a scalar relation (Theorem 1.2(1)) — `extraction` (L362) |
| [`Hasse.lean`](Hasse.lean) | 790 | Hasse: the box-degree multivariate Hermite–Hasse shifted-sum bound (Lemma 2.3) — `diagShift` (L28), `hasse_box_bound` (L703) |
| [`ParentStep.lean`](ParentStep.lean) | 266 | ParentStep: one step of the ultrametric peeling (proof of Theorem 1.1(1), inequality `(†)`) — `parent_step` (L34) |
| [`Pencil.lean`](Pencil.lean) | 306 | Pencil: Lagrange weights and the explicit scalar relation on an affine pencil (Theorem 1.1(3b–c)) — `lagW` (L29), `lagW_ne_zero` (L32), `sum_lagW_mul_pow` (L112), `sum_lagW_mul_pow_top` (L118), `lagW_kernel` (L154), `lagW_affine_kernel` (L185), +1 more |
| [`ProgDefs.lean`](ProgDefs.lean) | 100 | ProgDefs: the problem definitions (verbatim from the challenge statement) — `EssentiallyDistinct` (L57), `coord` (L63), `scalarCoord` (L68), `polarCoord` (L74), `IsScalarRelation` (L81), `IsPolarizedRelation` (L86), +1 more |
| [`Rigidity.lean`](Rigidity.lean) | 112 | Rigidity: polarized degree `4` forces scalar degree `4` for `N = 6` (Theorem 1.1(3), Theorem 1.2(2)) — `rigidity_six` (L33) |
| [`ShiftBound.lean`](ShiftBound.lean) | 436 | ShiftBound: the weighted Hermite–Hasse bound in the polarized ring (Section 3, `(⋆)`) — `ydeg_le_of_slot` (L219), `shift_bound_slot` (L232), `shift_bound` (L294) |
| [`Solution.lean`](Solution.lean) | 77 | Solution: polarized = scalar algebraic complexity for progressions of length `ℓ ≤ 5` — `separated_coord` (L32), `main_target` (L60) |
| [`Spine.lean`](Spine.lean) | 368 | Spine: caterpillar descent in the maximal-degree case (Theorem 1.1(3a)) — `spine_descent` (L33) |
| [`StarPencil.lean`](StarPencil.lean) | 2016 | StarPencil: full-branching pencil rigidity (Theorem 1.1(3b), Setting L) — `star_lagrange` (L526), `star_pencil` (L1923) |
| [`TightStep.lean`](TightStep.lean) | 624 | TightStep: the equality case of the parent step (proof of Theorem 1.1(3a)) — `parent_step_tight` (L138) |
| [`TopForm.lean`](TopForm.lean) | 617 | TopForm: which top homogeneous forms are good (Theorem 1.2(1), algebraic core) — `goodTop_of_totalDegree_le_three` (L311), `goodTop_of_pure_power` (L382), `mixed_of_not_goodTop_four` (L406) |
| [`UpperBound.lean`](UpperBound.lean) | 237 | UpperBound: the polarized upper bound `Π_i ≤ N − 2` (Theorem 1.1(1)–(2)) — `node_invariant` (L40), `upper_bound` (L211) |
| [`WeightLemmas.lean`](WeightLemmas.lean) | 772 | WeightLemmas: translations and weighted degrees in the polarized ring (Section 3 bookkeeping) — `shiftHom_X_left` (L28), `shiftHom_X_right` (L33), `shiftHom_zero` (L42), `shiftHom_comp` (L49), `shiftHom_injective` (L62), `polSum_add_const` (L90), +18 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=18 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms PolyProgComplexityLengthFive.main_target'
```
