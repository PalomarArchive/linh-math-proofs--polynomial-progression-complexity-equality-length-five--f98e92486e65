module

public import ProgDefs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Finsupp.Weight

@[expose] public section

/-!
# Basic: general-index polarized and scalar relations, weights, and shift maps

Shared vocabulary for the formalization of Theorems 1.1–1.2 of the sequel to
`arXiv:2603.18974` (Section 6.1).  Throughout, the base field is `ℚ` (characteristic `0`) and the
coefficient ring is `R = ℚ[t]` (Setting L with `R = K[t]`).

* `PRing h = ℚ[y₁, t₁, …, y_h, t_h]` is the `h`-fold polarized ring `R₀^{⊗h}`, with
  `y_l = X (l, 0)` (the `m`-variable of slot `l`) and `t_l = X (l, 1)` (its `n`-variable).
* `pc c h j l = y_l + c_j(t_l)` is the `l`-th polarized copy of the `j`-th coordinate.
* `polSum C c h R = ∑_{j ∈ C} R_j(y + c_j^{⊗})` is the shifted sum `S_C` of Section 3.
* `wD D` is the `D`-weight (`y` has weight `D`, `t` weight `1`); `wt D F` the weighted degree and
  `topW D F` the top weighted-homogeneous component (`wt_D` and its top part in Section 3).
* `slotWt D` is the per-slot (vector-valued) weight used for per-factor divisibility.
* `shiftHom h β` is the translation `y_l ↦ y_l + β(t_l)`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

/-- The polarized ring `ℚ[y₁, t₁, …, y_h, t_h]` (`y_l = X (l, 0)`, `t_l = X (l, 1)`). -/
abbrev PRing (h : ℕ) := MvPolynomial (Fin h × Fin 2) ℚ

/-- The `l`-th polarized copy `y_l + c_j(t_l)` of the coordinate `c_j`. -/
noncomputable def pc {ι : Type*} (c : ι → ℚ[X]) (h : ℕ) (j : ι) (l : Fin h) : PRing h :=
  MvPolynomial.X (l, 0) + Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) (c j)

/-- The shifted polarized sum `S_C = ∑_{j ∈ C} R_j(y + c_j^{⊗})`. -/
noncomputable def polSum {ι : Type*} (C : Finset ι) (c : ι → ℚ[X]) (h : ℕ)
    (R : ι → MvPolynomial (Fin h) ℚ) : PRing h :=
  ∑ j ∈ C, MvPolynomial.aeval (pc c h j) (R j)

/-- A polarized relation for the coordinates `c : Fin N → ℚ[t]`. -/
def PolRel {N : ℕ} (c : Fin N → ℚ[X]) (h : ℕ) (R : Fin N → MvPolynomial (Fin h) ℚ) : Prop :=
  polSum Finset.univ c h R = 0

/-- The scalar coordinate `m + c_j(n) ∈ ℚ[m, n]` (`m = X 0`, `n = X 1`). -/
noncomputable def sc {ι : Type*} (c : ι → ℚ[X]) (j : ι) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 + Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (c j)

/-- A scalar relation `∑_j Q_j(m + c_j(n)) = 0`. -/
def ScalRel {N : ℕ} (c : Fin N → ℚ[X]) (Q : Fin N → ℚ[X]) : Prop :=
  ∑ j, Polynomial.aeval (sc c j) (Q j) = 0

/-- Pairwise nonconstant differences (`c_i - c_j ∉ ℚ` for `i ≠ j`). -/
def Separated {ι : Type*} (c : ι → ℚ[X]) : Prop :=
  ∀ i j, i ≠ j → 0 < (c i - c j).natDegree

/-- The top homogeneous part (degree `totalDegree F`) of `F`. -/
noncomputable def topPart {h : ℕ} (F : MvPolynomial (Fin h) ℚ) : MvPolynomial (Fin h) ℚ :=
  MvPolynomial.homogeneousComponent F.totalDegree F

/-- A homogeneous form `H` is *good* if some `0/1` vector `e` has `H(e) ≠ 0`, or some slot `l`
with `e_l = 1` has `(∂_l H)(e) ≠ 0`.  (Slot specialization, diagonal multiplication and the
characteristic-`0` derivation-integration trick of Theorem 1.2(1) then extract a scalar relation of
full degree.) -/
def GoodTop {h : ℕ} (H : MvPolynomial (Fin h) ℚ) : Prop :=
  ∃ e : Fin h → ℚ, (∀ l, e l = 0 ∨ e l = 1) ∧
    (MvPolynomial.eval e H ≠ 0 ∨
      ∃ l, e l = 1 ∧ MvPolynomial.eval e (MvPolynomial.pderiv l H) ≠ 0)

/-- The translation `y_l ↦ y_l + β(t_l)` (fixing every `t_l`). -/
noncomputable def shiftHom (h : ℕ) (β : ℚ[X]) : PRing h →ₐ[ℚ] PRing h :=
  MvPolynomial.aeval (fun v : Fin h × Fin 2 =>
    if v.2 = 0 then MvPolynomial.X v + Polynomial.aeval (MvPolynomial.X (v.1, 1) : PRing h) β
    else MvPolynomial.X v)

/-- The embedding `ℚ[U₁, …, U_h] → PRing h`, `U_l ↦ y_l`. -/
noncomputable def embedY (h : ℕ) : MvPolynomial (Fin h) ℚ →ₐ[ℚ] PRing h :=
  MvPolynomial.aeval (fun l : Fin h => (MvPolynomial.X (l, 0) : PRing h))

/-- The `D`-weight: `y_l` has weight `D`, `t_l` has weight `1`. -/
def wD {h : ℕ} (D : ℕ) : Fin h × Fin 2 → ℕ := fun v => if v.2 = 0 then D else 1

/-- Per-slot (vector-valued) `D`-weight: `y_l ↦ D • e_l`, `t_l ↦ e_l`. -/
def slotWt {h : ℕ} (D : ℕ) : Fin h × Fin 2 → (Fin h → ℕ) :=
  fun v => if v.2 = 0 then Pi.single v.1 D else Pi.single v.1 1

/-- The weighted degree `wt_D(F)`. -/
noncomputable def wt {h : ℕ} (D : ℕ) (F : PRing h) : ℕ :=
  MvPolynomial.weightedTotalDegree (wD D) F

/-- The top `D`-weighted-homogeneous component of `F`. -/
noncomputable def topW {h : ℕ} (D : ℕ) (F : PRing h) : PRing h :=
  MvPolynomial.weightedHomogeneousComponent (wD D) (wt D F) F

/-- `y`-degree of a monomial of `PRing h`. -/
def ydeg {h : ℕ} (s : Fin h × Fin 2 →₀ ℕ) : ℕ := ∑ l : Fin h, s (l, 0)

/-- `t`-degree of a monomial of `PRing h`. -/
def tdeg {h : ℕ} (s : Fin h × Fin 2 →₀ ℕ) : ℕ := ∑ l : Fin h, s (l, 1)

/-- The maximal degree on a cluster, with the convention `deg 0 = -1`. -/
noncomputable def maxDeg {ι : Type*} {h : ℕ} (R : ι → MvPolynomial (Fin h) ℚ) (C : Finset ι)
    (hC : C.Nonempty) : ℤ :=
  C.sup' hC (fun j => if R j = 0 then (-1 : ℤ) else ((R j).totalDegree : ℤ))

/-! ## Bridging to the problem definitions -/

theorem polarCoord_eq_pc {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) (h : ℕ) (j : Fin (ℓ + 1))
    (l : Fin h) : polarCoord a h j l = pc (coord a) h j l := rfl

theorem isPolarizedRelation_iff {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) (h : ℕ)
    (R : Fin (ℓ + 1) → MvPolynomial (Fin h) ℚ) :
    IsPolarizedRelation a h R ↔ PolRel (coord a) h R := Iff.rfl

theorem isScalarRelation_iff {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ)
    (Q : Fin (ℓ + 1) → Polynomial ℚ) :
    IsScalarRelation a Q ↔ ScalRel (coord a) Q := Iff.rfl

end PolyProgComplexityLengthFive

end
