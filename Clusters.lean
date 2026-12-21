module

public import WeightLemmas

@[expose] public section

/-!
# Clusters: the children of a node of the ultrametric degree tree (Section 1, tree `𝒯`)

For a cluster `C` with coordinates `b` normalized at a base point (`b_{j₀} = 0`) and pairwise
nonconstant differences, the splitting degree is `D = max_{j ∈ C} deg b_j ≥ 1` (when `|C| ≥ 2`),
and the children of `C` are the fibres of `j ↦ [t^D] b_j`.  Within a child all differences have
degree `< D`; re-normalizing a child at a representative `r` writes
`S_C = ∑_a S_{C_a}(b − b_r)(y + b_r^{⊗})` with `b_r = a t^D + (degree < D)`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

variable {ι : Type*} [DecidableEq ι] {h : ℕ}

/-- The splitting degree of a normalized cluster: `max_{j ∈ C} deg b_j`. -/
noncomputable def topDeg (C : Finset ι) (b : ι → ℚ[X]) : ℕ := C.sup (fun j => (b j).natDegree)

/-- Decomposition of a cluster sum into its children (fibres of the `t^D`-coefficient). -/
theorem cluster_decomp (C : Finset ι) (b : ι → ℚ[X]) (R : ι → MvPolynomial (Fin h) ℚ) (D : ℕ)
    (rep : ℚ → ι) :
    polSum C b h R = ∑ a ∈ C.image (fun j => (b j).coeff D),
      shiftHom h (b (rep a))
        (polSum (C.filter (fun j => (b j).coeff D = a)) (fun j => b j - b (rep a)) h R) := by
  unfold polSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := C) (t := C.image (fun j => (b j).coeff D))
    (g := fun j => (b j).coeff D) (fun _ hj => Finset.mem_image_of_mem _ hj)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hshift := polSum_add_const (h := h)
    (C.filter (fun j => (b j).coeff D = a)) (fun j => b j - b (rep a)) (b (rep a)) R
  have hb_eq : (fun j => (b j - b (rep a)) + b (rep a)) = b := by
    funext j; exact sub_add_cancel (b j) (b (rep a))
  rw [hb_eq] at hshift
  exact hshift

/-- A normalized cluster with at least two elements has splitting degree `≥ 1` and at least two
children. -/
theorem cluster_two_children (C : Finset ι) (b : ι → ℚ[X]) (j₀ : ι) (hj₀ : j₀ ∈ C)
    (hb₀ : b j₀ = 0) (hsep : ∀ j ∈ C, ∀ k ∈ C, j ≠ k → 0 < (b j - b k).natDegree)
    (hC : 2 ≤ C.card) :
    1 ≤ topDeg C b ∧ 2 ≤ (C.image (fun j => (b j).coeff (topDeg C b))).card := by
  have h1 : 1 ≤ topDeg C b := by
    have ⟨j, hj, hne⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) j₀
    have hpos := hsep j hj j₀ hj₀ hne
    rw [hb₀, sub_zero] at hpos
    exact le_trans hpos (Finset.le_sup (f := fun i => (b i).natDegree) hj)
  refine ⟨h1, ?_⟩
  set D := topDeg C b
  rcases Finset.exists_mem_eq_sup C ⟨j₀, hj₀⟩ (fun i => (b i).natDegree) with ⟨j₁, hj₁, hdeg⟩
  have hne0 : (b j₁).coeff D ≠ 0 := by
    have hne : b j₁ ≠ 0 := by
      intro hz
      rw [hz, Polynomial.natDegree_zero] at hdeg
      have : topDeg C b = 0 := hdeg
      omega
    have hlead : (b j₁).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [Polynomial.leadingCoeff, ← hdeg] at hlead
    exact hlead
  have h0 : (b j₀).coeff D = 0 := by simp [hb₀]
  have hsub : {(b j₀).coeff D, (b j₁).coeff D} ⊆ C.image (fun j => (b j).coeff D) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image_of_mem _ hj₀
    · exact Finset.mem_image_of_mem _ hj₁
  have hdist : (b j₀).coeff D ≠ (b j₁).coeff D := by rw [h0]; exact hne0.symm
  calc 2 = ({(b j₀).coeff D, (b j₁).coeff D} : Finset ℚ).card := by
          simp [Finset.card_pair hdist]
    _ ≤ (C.image (fun j => (b j).coeff D)).card := Finset.card_le_card hsub

/-- Every child of a node with at least two children is a proper sub-cluster. -/
theorem cluster_child_card_lt (C : Finset ι) (b : ι → ℚ[X]) (D : ℕ)
    (h2 : 2 ≤ (C.image (fun j => (b j).coeff D)).card) (a : ℚ) :
    (C.filter (fun j => (b j).coeff D = a)).card < C.card := by
  have ⟨a', ha', hne⟩ := Finset.exists_mem_ne (by omega : 1 < (C.image (fun j => (b j).coeff D)).card) a
  rcases Finset.mem_image.mp ha' with ⟨j, hj, rfl⟩
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq => by
      have hmem : j ∈ C.filter (fun k => (b k).coeff D = a) := by rw [heq]; exact hj
      exact hne (Finset.mem_filter.mp hmem).2⟩)

/-- Inside a child, differences have degree `< D`. -/
theorem cluster_child_deg (C : Finset ι) (b : ι → ℚ[X]) (D : ℕ) (hD : 1 ≤ D)
    (hb : ∀ j ∈ C, (b j).natDegree ≤ D) (a : ℚ) :
    ∀ j ∈ C.filter (fun j => (b j).coeff D = a), ∀ k ∈ C.filter (fun j => (b j).coeff D = a),
      (b j - b k).natDegree < D := by
  intro j hj k hk
  rcases Finset.mem_filter.mp hj with ⟨hjC, hja⟩
  rcases Finset.mem_filter.mp hk with ⟨hkC, hka⟩
  have hle : (b j - b k).natDegree ≤ D :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (hb j hjC) (hb k hkC))
  have hc0 : (b j - b k).coeff D = 0 := by
    rw [Polynomial.coeff_sub, hja, hka, sub_self]
  refine lt_of_le_of_ne hle fun heq => ?_
  have hne : b j - b k ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at heq
    omega
  have hlead : (b j - b k).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [Polynomial.leadingCoeff, heq] at hlead
  exact hlead hc0

/-- A representative of the child `a` has the shape `a t^D + (degree < D)`. -/
theorem cluster_rep_shape (b : ℚ[X]) (D : ℕ) (hD : 1 ≤ D) (hb : b.natDegree ≤ D) :
    (b - Polynomial.C (b.coeff D) * Polynomial.X ^ D).natDegree < D := by
  set p : ℚ[X] := b - Polynomial.C (b.coeff D) * Polynomial.X ^ D
  have hle : p.natDegree ≤ D :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le hb (by
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
  have hc0 : p.coeff D = 0 := by
    simp [p, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine lt_of_le_of_ne hle fun heq => ?_
  have hne : p ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at heq
    omega
  have hlead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [Polynomial.leadingCoeff, heq] at hlead
  exact hlead hc0

theorem natDegree_le_topDeg (C : Finset ι) (b : ι → ℚ[X]) :
    ∀ j ∈ C, (b j).natDegree ≤ topDeg C b :=
  fun _ hj => Finset.le_sup (f := fun i => (b i).natDegree) hj

/-- A normalized singleton cluster is the plain embedding of `R_j`. -/
theorem polSum_singleton_normalized (j : ι) (b : ι → ℚ[X]) (hb : b j = 0)
    (R : ι → MvPolynomial (Fin h) ℚ) :
    polSum {j} b h R = embedY h (R j) := by
  have hpc : pc b h j = fun l => (MvPolynomial.X (l, 0) : PRing h) := by
    funext l; simp [pc, hb]
  simp [polSum, embedY, hpc]

/-- The maximal degree of a cluster is the maximum over its children. -/
theorem maxDeg_children (R : ι → MvPolynomial (Fin h) ℚ) (C : Finset ι) (hC : C.Nonempty)
    (b : ι → ℚ[X]) (D : ℕ) (hne : (C.image (fun j => (b j).coeff D)).Nonempty)
    (hne' : ∀ a ∈ C.image (fun j => (b j).coeff D),
      (C.filter (fun j => (b j).coeff D = a)).Nonempty) :
    maxDeg R C hC = (C.image (fun j => (b j).coeff D)).sup' hne
      (fun a => if hA : a ∈ C.image (fun j => (b j).coeff D) then
        maxDeg R (C.filter (fun j => (b j).coeff D = a)) (hne' a hA) else 0) := by
  unfold maxDeg
  apply le_antisymm
  · refine Finset.sup'_le hC _ fun j hj => ?_
    have ha : (b j).coeff D ∈ C.image (fun k => (b k).coeff D) := Finset.mem_image_of_mem _ hj
    refine le_trans ?_ (Finset.le_sup'
      (fun a => if hA : a ∈ C.image (fun k => (b k).coeff D) then
        (C.filter (fun k => (b k).coeff D = a)).sup' (hne' a hA)
          (fun k => if R k = 0 then (-1 : ℤ) else ((R k).totalDegree : ℤ)) else 0) ha)
    rw [dite_eq_left ha]
    have hmem : j ∈ C.filter (fun k => (b k).coeff D = (b j).coeff D) :=
      Finset.mem_filter.mpr ⟨hj, rfl⟩
    exact Finset.le_sup' (fun k => if R k = 0 then (-1 : ℤ) else ((R k).totalDegree : ℤ)) hmem
  · refine Finset.sup'_le hne _ fun a ha => ?_
    rw [dite_eq_left ha]
    refine Finset.sup'_le (hne' a ha) _ fun j hj => ?_
    exact Finset.le_sup' (fun k => if R k = 0 then (-1 : ℤ) else ((R k).totalDegree : ℤ))
      (Finset.mem_filter.mp hj).1

theorem card_children (C : Finset ι) (b : ι → ℚ[X]) (D : ℕ) :
    ∑ a ∈ C.image (fun j => (b j).coeff D), ((C.filter (fun j => (b j).coeff D = a)).card : ℤ) =
      C.card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := C) (t := C.image (fun j => (b j).coeff D))
    (f := fun j => (b j).coeff D) (fun _ hj => Finset.mem_image_of_mem _ hj)
  exact_mod_cast h.symm

end PolyProgComplexityLengthFive

end
