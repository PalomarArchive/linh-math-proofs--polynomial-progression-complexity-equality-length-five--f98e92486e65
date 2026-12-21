module

public import ProgDefs
public import Extraction
public import TopForm
public import UpperBound
public import Rigidity

@[expose] public section

/-!
# Solution: polarized = scalar algebraic complexity for progressions of length `ℓ ≤ 5`

Formalizes the algebraic core of Theorem 1.2(2) of the sequel to `arXiv:2603.18974`
(Section 6.1): for every integral polynomial progression `m, m + a₁(n), …, m + a_ℓ(n)` with
`1 ≤ ℓ ≤ 5` and essentially distinct `a_j`, every polarized relation is dominated at every
position by a scalar relation (`Π_i ≤ 𝒜_i`).

Assembly (with `N = ℓ + 1 ≤ 6`, `D = deg_tot R_i`):
* `D ≤ 3`: the top part of `R_i` is good (`goodTop_of_totalDegree_le_three`, Theorem 1.2(1)) and
  `extraction` produces the scalar relation;
* `D ≥ 4`: the polarized upper bound (`upper_bound`, Theorem 1.1(1)) gives `D + 2 ≤ N ≤ 6`, so
  `D = 4`, `N = 6`, and maximal-degree rigidity (`rigidity_six`, Theorem 1.1(3)) concludes.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

/-- Essentially distinct integer polynomials give separated rational coordinates
`(0, a₁, …, a_ℓ)`. -/
theorem separated_coord {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) (ha : EssentiallyDistinct a) :
    Separated (coord a) := by
  intro i j hij
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have key : ∀ p : Polynomial ℤ, (Polynomial.map (Int.castRingHom ℚ) p).natDegree = p.natDegree :=
    fun p => Polynomial.natDegree_map_eq_of_injective hinj p
  simp only [coord, ← Polynomial.map_sub, key]
  obtain ⟨h1, h2⟩ := ha
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j =>
      simp only [Fin.cons_zero, Fin.cons_succ, zero_sub, Polynomial.natDegree_neg]
      exact h1 j
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.cons_succ, sub_zero]
      exact h1 i
    | succ j =>
      simp only [Fin.cons_succ]
      exact h2 i j (fun h => hij (by rw [h]))

/-- **Main target** (Theorem 1.2, algebraic core): for every integral polynomial progression
`m, m + a₁(n), …, m + a_ℓ(n)` of length `1 ≤ ℓ ≤ 5` with essentially distinct
`a₁, …, a_ℓ ∈ ℤ[t]`, polarized and scalar algebraic complexities agree at every position
(`Π_i = 𝒜_i`, equivalently `Π_i ≤ 𝒜_i`). -/
theorem main_target :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ 5 →
      ∀ (a : Fin ℓ → Polynomial ℤ), EssentiallyDistinct a → PolarizedDominatedByScalar a := by
  intro ℓ _ h5 a ha h R hR i hi
  have hc : Separated (coord a) := separated_coord a ha
  have hR' : PolRel (coord a) h R := hR
  by_cases hd : (R i).totalDegree ≤ 3
  · exact extraction (coord a) R hR' i (goodTop_of_totalDegree_le_three (R i) hi hd)
  · have hub := upper_bound (coord a) hc R hR' i hi
    have h4 : (R i).totalDegree = 4 := by omega
    have hl : ℓ = 5 := by omega
    subst hl
    obtain ⟨Q, hQ, hdeg⟩ := rigidity_six (coord a) hc R hR' i h4
    exact ⟨Q, hQ, by omega⟩

end PolyProgComplexityLengthFive

end
