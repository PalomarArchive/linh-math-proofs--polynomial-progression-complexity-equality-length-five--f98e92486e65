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
