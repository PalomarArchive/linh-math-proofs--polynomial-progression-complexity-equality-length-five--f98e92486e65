module

public import ShiftBound

@[expose] public section

/-!
# ParentStep: one step of the ultrametric peeling (proof of Theorem 1.1(1), inequality `(†)`)

Abstract parent step.  Children `u ∈ s` of a node with splitting degree `D ≥ 1` carry cluster
sums `G_u` (normalized at a base point, so their shifts have degree `< D`), cluster sizes `n_u`
and maximal degrees `M_u` (with `deg 0 = −1`), satisfying the inductive invariants

* `G_u = 0 ⇒ M_u + 2 ≤ n_u`                                               (invariant (i));
* `G_u ≠ 0 ⇒` every top-`D` monomial of `G_u` has `y`-degree `≥ M_u − n_u + 1` (invariant (ii*));
* every monomial of `G_u` has `(D−1)`-weight `≤ (D−1)·M_u` and `y`-degree `≤ M_u`.

The node sum is `G = ∑_u G_u(y + β_u^{⊗})` with `β_u = α_u t^D + (degree < D)` and pairwise
distinct `α_u`.  Then (with `M = max_u M_u`, `n = ∑_u n_u`):
`G = 0 ⇒ M + 2 ≤ n`, and `G ≠ 0 ⇒` some top-`D` monomial of `G` has `y`-degree `≥ M − n + 1`.

Proof: the weight-`W_*` component of `G` is `Z = ∑_{u ∈ U_*} (top G_u)(y + α_u t^D)`
(`shift_component`); apply `shift_bound` to `Z` and the counting argument `(†)` (if the child
`u₀` attaining `M` is not in `U_*`, its size is at least `M − q + 1`).
-/

namespace PolyProgComplexityLengthFive

open Polynomial

variable {h : ℕ}

/-- **Parent step** of the peeling induction (inequality `(†)` of Theorem 1.1(1)). -/
theorem parent_step (D : ℕ) (hD : 1 ≤ D) {U : Type*} (s : Finset U) (hs : s.Nonempty)
    (G : U → PRing h) (β : U → ℚ[X]) (α : U → ℚ) (hα : Set.InjOn α s)
    (hβ : ∀ u ∈ s, (β u - Polynomial.C (α u) * Polynomial.X ^ D).natDegree < D)
    (n : U → ℕ) (M : U → ℤ)
    (h0 : ∀ u ∈ s, G u = 0 → M u + 2 ≤ n u)
    (h1 : ∀ u ∈ s, G u ≠ 0 → ∀ m ∈ (topW D (G u)).support, M u - n u + 1 ≤ (ydeg m : ℤ))
    (h2 : ∀ u ∈ s, ∀ m ∈ (G u).support,
      (Finsupp.weight (wD (D - 1)) m : ℤ) ≤ ((D - 1 : ℕ) : ℤ) * M u)
    (h3 : ∀ u ∈ s, ∀ m ∈ (G u).support, (ydeg m : ℤ) ≤ M u) :
    ((∑ u ∈ s, shiftHom h (β u) (G u)) = 0 →
        s.sup' hs M + 2 ≤ ∑ u ∈ s, (n u : ℤ)) ∧
    ((∑ u ∈ s, shiftHom h (β u) (G u)) ≠ 0 →
        ∃ m ∈ (topW D (∑ u ∈ s, shiftHom h (β u) (G u))).support,
          s.sup' hs M - ∑ u ∈ s, (n u : ℤ) + 1 ≤ (ydeg m : ℤ)) := by
  classical
  let Gs : PRing h := ∑ u ∈ s, shiftHom h (β u) (G u)
  let Mx : ℤ := s.sup' hs M
  let n' : ℤ := ∑ u ∈ s, (n u : ℤ)
  let U_nz : Finset U := s.filter (fun u => G u ≠ 0)
  obtain ⟨u₀, hu₀, hMu₀⟩ := Finset.exists_mem_eq_sup' hs M
  have hMu₀' : M u₀ = Mx := hMu₀.symm
  by_cases hUnz : U_nz.Nonempty
  · -- Nonempty case: some child has G u ≠ 0.
    let W : ℕ := U_nz.sup' hUnz (fun u => wt D (G u))
    let U_star : Finset U := U_nz.filter (fun u => wt D (G u) = W)
    obtain ⟨uW, huW_nz, huW_eq⟩ := Finset.exists_mem_eq_sup' hUnz (fun u => wt D (G u))
    have hUstar : U_star.Nonempty := ⟨uW, Finset.mem_filter.mpr ⟨huW_nz, huW_eq.symm⟩⟩
    have hUstar_sub_nz : U_star ⊆ U_nz := Finset.filter_subset _ _
    have hUnz_sub_s : U_nz ⊆ s := Finset.filter_subset _ _
    have hUstar_sub_s : U_star ⊆ s := hUstar_sub_nz.trans hUnz_sub_s
    let q : ℕ := W / D
    -- Fact (a): for u ∈ U_star, q ≤ M u.
    have hq_le : ∀ u ∈ U_star, (q : ℤ) ≤ M u := by
      intro u hu
      have hu_nz : u ∈ U_nz := hUstar_sub_nz hu
      have hu_s : u ∈ s := hUnz_sub_s hu_nz
      have hGu_ne : G u ≠ 0 := (Finset.mem_filter.mp hu_nz).2
      have hwt_eq : wt D (G u) = W := (Finset.mem_filter.mp hu).2
      have htop_ne : topW D (G u) ≠ 0 := topW_ne_zero D (G u) hGu_ne
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr htop_ne
      have ⟨hm_supp, hm_wt, _⟩ := mem_support_topW D (G u) m hm
      have hDm : (Finsupp.weight (wD D) m : ℤ) ≤ (D : ℤ) * M u := by
        have hwD : Finsupp.weight (wD D) m = Finsupp.weight (wD (D - 1)) m + ydeg m := by
          rw [weight_wD, weight_wD]
          have : D = (D - 1) + 1 := by omega
          nlinarith
        have h2m := h2 u hu_s m hm_supp
        have h3m := h3 u hu_s m hm_supp
        have hDcast : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := by omega
        have hwDz : (Finsupp.weight (wD D) m : ℤ) =
            (Finsupp.weight (wD (D - 1)) m : ℤ) + (ydeg m : ℤ) := by
          exact_mod_cast hwD
        rw [hDcast] at h2m
        linarith
      have hDq : (D : ℤ) * (q : ℤ) ≤ (W : ℤ) := by
        exact_mod_cast Nat.mul_div_le W D
      have hWm : (W : ℤ) = (Finsupp.weight (wD D) m : ℤ) := by
        rw [← hwt_eq, ← hm_wt]
      have hDpos : (0 : ℤ) < (D : ℤ) := by omega
      nlinarith
    -- Degree bound on β u for u ∈ s.
    have hβ_le : ∀ u ∈ s, (β u).natDegree ≤ D := by
      intro u hu
      have hsub := hβ u hu
      have hlead : (Polynomial.C (α u) * Polynomial.X ^ D).natDegree ≤ D :=
        (Polynomial.natDegree_C_mul_X_pow_le (α u) D)
      have hsplit : β u = (β u - Polynomial.C (α u) * Polynomial.X ^ D) +
          Polynomial.C (α u) * Polynomial.X ^ D := by ring
      rw [hsplit]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (le_of_lt hsub) hlead)
    -- Fact (b): all monomials of G u and shiftHom (β u) (G u) have D-weight ≤ W.
    have hG_le_W : ∀ u ∈ s, ∀ m ∈ (G u).support, Finsupp.weight (wD D) m ≤ W := by
      intro u hu m hm
      have hGu_ne : G u ≠ 0 := by
        intro hz; simp [hz] at hm
      have hu_nz : u ∈ U_nz := Finset.mem_filter.mpr ⟨hu, hGu_ne⟩
      exact (le_wt D (G u) m hm).trans (Finset.le_sup' (fun v => wt D (G v)) hu_nz)
    have hGs_le_W : ∀ m ∈ Gs.support, Finsupp.weight (wD D) m ≤ W := by
      intro m hm
      have hmem := MvPolynomial.support_sum hm
      obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp hmem
      exact shift_weight_le D (β u) (hβ_le u hu) (G u) W (hG_le_W u hu) m hmu
    -- Weight-W component of Gs equals Z.
    let Z : PRing h :=
      ∑ u ∈ U_star, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (topW D (G u))
    have hcomp_Gs : MvPolynomial.weightedHomogeneousComponent (wD D) W Gs = Z := by
      change MvPolynomial.weightedHomogeneousComponent (wD D) W
        (∑ u ∈ s, shiftHom h (β u) (G u)) = Z
      rw [map_sum]
      have hstep : ∀ u ∈ s,
          MvPolynomial.weightedHomogeneousComponent (wD D) W (shiftHom h (β u) (G u)) =
            shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D)
              (MvPolynomial.weightedHomogeneousComponent (wD D) W (G u)) := fun u hu =>
        shift_component D hD (β u) (α u) (hβ u hu) (G u) W (hG_le_W u hu)
      rw [Finset.sum_congr rfl hstep]
      have hzero : ∀ u ∈ s, u ∉ U_star →
          MvPolynomial.weightedHomogeneousComponent (wD D) W (G u) = 0 := by
        intro u hu hnot
        ext m
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hw
        · by_contra hc
          have hm_supp : m ∈ (G u).support := MvPolynomial.mem_support_iff.mpr hc
          have hGu_ne : G u ≠ 0 := by intro hz; simp [hz] at hm_supp
          have hu_nz : u ∈ U_nz := Finset.mem_filter.mpr ⟨hu, hGu_ne⟩
          have hle : wt D (G u) ≤ W := Finset.le_sup' (fun v => wt D (G v)) hu_nz
          have hne : wt D (G u) ≠ W := by
            intro heq; exact hnot (Finset.mem_filter.mpr ⟨hu_nz, heq⟩)
          have hm_le : Finsupp.weight (wD D) m ≤ wt D (G u) := le_wt D (G u) m hm_supp
          omega
        · rfl
      rw [← Finset.sum_subset hUstar_sub_s (by
        intro u hu hnot
        rw [hzero u hu hnot, map_zero])]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hwt_eq : wt D (G u) = W := (Finset.mem_filter.mp hu).2
      rw [topW, hwt_eq]
    -- Fact (c): apply shift_bound to Z with p u = (M u - n u + 1).toNat.
    let p : U → ℕ := fun u => (M u - (n u : ℤ) + 1).toNat
    have hsb := shift_bound D hD U_star hUstar α (hα.mono hUstar_sub_s)
      (fun u => topW D (G u)) W
      (fun u hu => topW_ne_zero D (G u) (Finset.mem_filter.mp (hUstar_sub_nz hu)).2)
      (fun u hu => by
        have hwt_eq : wt D (G u) = W := (Finset.mem_filter.mp hu).2
        rw [topW, hwt_eq]
        exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous W (G u))
      p
      (fun u hu m hm => by
        have hu_nz : u ∈ U_nz := hUstar_sub_nz hu
        have h1m := h1 u (hUnz_sub_s hu_nz) (Finset.mem_filter.mp hu_nz).2 m hm
        change (M u - (n u : ℤ) + 1).toNat ≤ ydeg m
        omega)
    change (Z = 0 → ((q : ℤ) + 1 - ∑ u ∈ U_star, ((q : ℤ) - (p u : ℤ) + 1)) ≤ -1) ∧
           (Z ≠ 0 → ∃ m ∈ Z.support,
             ((q : ℤ) + 1 - ∑ u ∈ U_star, ((q : ℤ) - (p u : ℤ) + 1)) ≤ (ydeg m : ℤ)) at hsb
    -- Counting (†): Mx - n' + 1 ≤ B.
    let B : ℤ := (q : ℤ) + 1 - ∑ u ∈ U_star, ((q : ℤ) - (p u : ℤ) + 1)
    have hsum_le : ∑ u ∈ U_star, ((q : ℤ) - (p u : ℤ) + 1) ≤
        (∑ u ∈ U_star, ((q : ℤ) - M u)) + (∑ u ∈ U_star, (n u : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      have hp_ge : M u - (n u : ℤ) + 1 ≤ (p u : ℤ) := by
        change M u - (n u : ℤ) + 1 ≤ ((M u - (n u : ℤ) + 1).toNat : ℤ)
        omega
      linarith
    have hB_ge : Mx - n' + 1 ≤ B := by
      by_cases hu0_star : u₀ ∈ U_star
      · -- u₀ ∈ U_star
        have hterm_le : ∑ u ∈ U_star, ((q : ℤ) - M u) ≤ (q : ℤ) - Mx := by
          rw [← Finset.add_sum_erase U_star (fun u => (q : ℤ) - M u) hu0_star, hMu₀']
          have hrest : ∑ u ∈ U_star.erase u₀, ((q : ℤ) - M u) ≤ 0 :=
            Finset.sum_nonpos fun u hu => by
              linarith [hq_le u (Finset.mem_of_mem_erase hu)]
          linarith
        have hn_le : ∑ u ∈ U_star, (n u : ℤ) ≤ n' :=
          Finset.sum_le_sum_of_subset_of_nonneg hUstar_sub_s (fun _ _ _ => Int.natCast_nonneg _)
        dsimp only [B]
        linarith
      · -- u₀ ∉ U_star
        have hnu0_ge : Mx - (q : ℤ) + 1 ≤ (n u₀ : ℤ) := by
          by_cases hGu0 : G u₀ = 0
          · have h0u := h0 u₀ hu₀ hGu0
            rw [hMu₀'] at h0u
            linarith [Int.natCast_nonneg q]
          · have hu0_nz : u₀ ∈ U_nz := Finset.mem_filter.mpr ⟨hu₀, hGu0⟩
            have hwt_le : wt D (G u₀) ≤ W := Finset.le_sup' (fun v => wt D (G v)) hu0_nz
            have hwt_ne : wt D (G u₀) ≠ W := fun heq =>
              hu0_star (Finset.mem_filter.mpr ⟨hu0_nz, heq⟩)
            have hwt_lt : wt D (G u₀) < W := lt_of_le_of_ne hwt_le hwt_ne
            have htop_ne : topW D (G u₀) ≠ 0 := topW_ne_zero D (G u₀) hGu0
            obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr htop_ne
            have ⟨_, hm_wt, _⟩ := mem_support_topW D (G u₀) m hm
            have h1m := h1 u₀ hu₀ hGu0 m hm
            rw [hMu₀'] at h1m
            have hDy_lt : D * ydeg m < D * (q + 1) := by
              calc D * ydeg m ≤ D * ydeg m + tdeg m := Nat.le_add_right _ _
                _ = Finsupp.weight (wD D) m := (weight_wD D m).symm
                _ = wt D (G u₀) := hm_wt
                _ < W := hwt_lt
                _ < D * (W / D + 1) := Nat.lt_mul_div_succ W (by omega)
            have hy_le : ydeg m ≤ q := by
              have : ydeg m < q + 1 := Nat.lt_of_mul_lt_mul_left hDy_lt
              omega
            have hy_le_z : (ydeg m : ℤ) ≤ (q : ℤ) := by exact_mod_cast hy_le
            linarith
        have hterm_le : ∑ u ∈ U_star, ((q : ℤ) - M u) ≤ 0 :=
          Finset.sum_nonpos fun u hu => by linarith [hq_le u hu]
        have hn_le : ∑ u ∈ U_star, (n u : ℤ) + (n u₀ : ℤ) ≤ n' := by
          have hu0_s_erase : u₀ ∉ U_star := hu0_star
          have hsub : insert u₀ U_star ⊆ s := Finset.insert_subset hu₀ hUstar_sub_s
          calc ∑ u ∈ U_star, (n u : ℤ) + (n u₀ : ℤ)
              = ∑ u ∈ insert u₀ U_star, (n u : ℤ) := by
                rw [Finset.sum_insert hu0_s_erase, add_comm]
            _ ≤ ∑ u ∈ s, (n u : ℤ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Int.natCast_nonneg _)
        dsimp only [B]
        linarith
    -- Combine cases Z = 0 and Z ≠ 0.
    by_cases hZ : Z = 0
    · have hB_le : B ≤ -1 := hsb.1 hZ
      have hMx_le : Mx + 2 ≤ n' := by linarith
      refine ⟨fun _ => hMx_le, fun hGs_ne => ?_⟩
      have htop_ne : topW D Gs ≠ 0 := topW_ne_zero D Gs hGs_ne
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr htop_ne
      exact ⟨m, hm, by linarith [Int.natCast_nonneg (ydeg m)]⟩
    · have htop_eq : wt D Gs = W ∧ topW D Gs = Z := by
        have h := topW_eq_component D Gs W hGs_le_W (by rwa [hcomp_Gs])
        exact ⟨h.1, h.2.trans hcomp_Gs⟩
      have hGs_ne : Gs ≠ 0 := by
        intro hz
        apply hZ
        rw [← hcomp_Gs, hz, map_zero]
      refine ⟨fun hz => absurd hz hGs_ne, fun _ => ?_⟩
      obtain ⟨m, hm, hmy⟩ := hsb.2 hZ
      exact ⟨m, by rw [htop_eq.2]; exact hm, by linarith⟩
  · -- Empty case: G u = 0 for all u ∈ s.
    have hall : ∀ u ∈ s, G u = 0 := by
      intro u hu
      by_contra hne
      exact hUnz ⟨u, Finset.mem_filter.mpr ⟨hu, hne⟩⟩
    have hGs_zero : Gs = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [hall u hu, map_zero]
    refine ⟨fun _ => ?_, fun hne => absurd hGs_zero hne⟩
    have h0u := h0 u₀ hu₀ (hall u₀ hu₀)
    rw [hMu₀'] at h0u
    have hnu0_le : (n u₀ : ℤ) ≤ n' :=
      Finset.single_le_sum (fun _ _ => Int.natCast_nonneg _) hu₀
    linarith

end PolyProgComplexityLengthFive

end
