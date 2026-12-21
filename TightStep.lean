module

public import ShiftBound

@[expose] public section

/-!
# TightStep: the equality case of the parent step (proof of Theorem 1.1(3a))

Same setting as `parent_step`, with at least two children, and assume the conclusion of the
parent step is *tight*: either `G = 0` and `M + 2 = n` (the root, inequality (i) tight), or
`G ≠ 0` and every top-`D` monomial of `G` has `y`-degree `≤ M − n + 1` (inequality (ii) tight).
Then every inequality in `(⋆)` and `(†)` is an equality, which forces (Theorem 1.1(3a)):

* every child is active with the same top weight `W_* = q·D` (so `δ = 0`);
* a distinguished child `u₀` attains `M`, and every other child has `n_u = 1` and `M_u = q`;
* **per-factor divisibility**: every top-`D` monomial of every child has all slot `t`-exponents
  divisible by `D` (from `q_w = q` for every slot weight `w`);
* the top part of `G_{u₀}` has a monomial of `y`-degree `≤ M − n_{u₀} + 1` (tightness of `p_{u₀}`);
* the shifted top sum `Z = ∑_u (top G_u)(y + α_u t^D)` has all `y`-degrees `≤ M − n + 1`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

variable {h : ℕ}

private lemma weight_wD_eq_add (D : ℕ) (hD : 1 ≤ D) (m : Fin h × Fin 2 →₀ ℕ) :
    Finsupp.weight (wD D) m = Finsupp.weight (wD (D - 1)) m + ydeg m := by
  rw [weight_wD, weight_wD]
  have h1 : (D - 1) + 1 = D := Nat.sub_add_cancel hD
  calc D * ydeg m + tdeg m
      = ((D - 1) + 1) * ydeg m + tdeg m := by rw [h1]
    _ = (D - 1) * ydeg m + tdeg m + ydeg m := by ring

private lemma natDegree_le_of_sub_leading {β : ℚ[X]} {a : ℚ} {D : ℕ}
    (hβ : (β - Polynomial.C a * Polynomial.X ^ D).natDegree < D) :
    β.natDegree ≤ D := by
  have heq : β = (β - Polynomial.C a * Polynomial.X ^ D) + Polynomial.C a * Polynomial.X ^ D := by
    ring
  rw [heq]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le hβ.le ?_)
  exact Polynomial.natDegree_C_mul_X_pow_le a D

private lemma weightedHomogeneousComponent_eq_zero_of_lt {D W : ℕ} {F : PRing h}
    (hF : ∀ m ∈ F.support, Finsupp.weight (wD D) m < W) :
    MvPolynomial.weightedHomogeneousComponent (wD D) W F = 0 := by
  ext m
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hm
  · by_contra hne
    exact absurd (hF m (MvPolynomial.mem_support_iff.mpr hne)) (by omega)
  · rfl

private lemma weightedHomogeneousComponent_slot_shift (D : ℕ) (a : ℚ) (F : PRing h)
    (w : Fin h → ℕ) :
    MvPolynomial.weightedHomogeneousComponent (slotWt D) w
        (shiftHom h (Polynomial.C a * Polynomial.X ^ D) F) =
      shiftHom h (Polynomial.C a * Polynomial.X ^ D)
        (MvPolynomial.weightedHomogeneousComponent (slotWt D) w F) := by
  let S := F.support.image (Finsupp.weight (slotWt D))
  have hsum : F = ∑ w' ∈ S, MvPolynomial.weightedHomogeneousComponent (slotWt D) w' F := by
    ext m
    rw [MvPolynomial.coeff_sum]
    by_cases hm : m ∈ F.support
    · rw [Finset.sum_eq_single (Finsupp.weight (slotWt D) m)]
      · simp [MvPolynomial.coeff_weightedHomogeneousComponent]
      · intro w' _ hw'
        simp [MvPolynomial.coeff_weightedHomogeneousComponent, hw'.symm]
      · intro hnot
        exact absurd (Finset.mem_image_of_mem _ hm) hnot
    · simp only [MvPolynomial.notMem_support_iff.mp hm]
      symm
      apply Finset.sum_eq_zero
      intro w' _
      rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      split_ifs with hwm
      · exact MvPolynomial.notMem_support_iff.mp hm
      · rfl
  conv_lhs => rw [hsum, map_sum, map_sum]
  by_cases hw : w ∈ S
  · rw [Finset.sum_eq_single w]
    · have hhom := shift_isWeightedHomogeneous_slot D a
        (MvPolynomial.weightedHomogeneousComponent (slotWt D) w F) w
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous w F)
      ext m
      rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      split_ifs with hm
      · rfl
      · by_contra hne
        exact hm (hhom (Ne.symm hne))
    · intro w' _ hw'
      have hhom := shift_isWeightedHomogeneous_slot D a
        (MvPolynomial.weightedHomogeneousComponent (slotWt D) w' F) w'
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous w' F)
      ext m
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hm
      · by_contra hne
        exact hw' ((hhom hne).symm.trans hm)
      · rfl
    · intro hnot; exact absurd hw hnot
  · have hcomp0 : MvPolynomial.weightedHomogeneousComponent (slotWt D) w F = 0 := by
      ext m
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hm
      · by_contra hne
        exact hw (hm ▸ Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hne))
      · rfl
    rw [hcomp0, map_zero]
    apply Finset.sum_eq_zero
    intro w' hw'
    have hne_w : w' ≠ w := fun heq => hw (heq ▸ hw')
    have hhom := shift_isWeightedHomogeneous_slot D a
      (MvPolynomial.weightedHomogeneousComponent (slotWt D) w' F) w'
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous w' F)
    ext m
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hm
    · by_contra hne
      exact hne_w ((hhom hne).symm.trans hm)
    · rfl

private lemma dvd_of_sum_div_eq {D q : ℕ} (_hD : 1 ≤ D) (w : Fin h → ℕ)
    (hsum : ∑ l : Fin h, w l = q * D) (hq : ∑ l : Fin h, w l / D = q) :
    ∀ l : Fin h, D ∣ w l := by
  have hle : ∀ l ∈ (Finset.univ : Finset (Fin h)), D * (w l / D) ≤ w l :=
    fun l _ => Nat.mul_div_le (w l) D
  have hsum_eq : ∑ l : Fin h, D * (w l / D) = ∑ l : Fin h, w l := by
    rw [← Finset.mul_sum, hq, hsum, mul_comm]
  intro l
  have hterm : D * (w l / D) = w l :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq l (Finset.mem_univ l)
  exact ⟨w l / D, hterm.symm⟩

/-- **Tight parent step** (equality analysis behind Theorem 1.1(3a)). -/
theorem parent_step_tight (D : ℕ) (hD : 1 ≤ D) {U : Type*} (s : Finset U) (hs2 : 2 ≤ s.card)
    (hs : s.Nonempty)
    (G : U → PRing h) (β : U → ℚ[X]) (α : U → ℚ) (hα : Set.InjOn α s)
    (hβ : ∀ u ∈ s, (β u - Polynomial.C (α u) * Polynomial.X ^ D).natDegree < D)
    (n : U → ℕ) (M : U → ℤ) (hn : ∀ u ∈ s, 1 ≤ n u)
    (h0 : ∀ u ∈ s, G u = 0 → M u + 2 ≤ n u)
    (h1 : ∀ u ∈ s, G u ≠ 0 → ∀ m ∈ (topW D (G u)).support, M u - n u + 1 ≤ (ydeg m : ℤ))
    (h2 : ∀ u ∈ s, ∀ m ∈ (G u).support,
      (Finsupp.weight (wD (D - 1)) m : ℤ) ≤ ((D - 1 : ℕ) : ℤ) * M u)
    (h3 : ∀ u ∈ s, ∀ m ∈ (G u).support, (ydeg m : ℤ) ≤ M u)
    (htight :
      ((∑ u ∈ s, shiftHom h (β u) (G u)) = 0 ∧ s.sup' hs M + 2 = ∑ u ∈ s, (n u : ℤ)) ∨
      ((∑ u ∈ s, shiftHom h (β u) (G u)) ≠ 0 ∧
        ∀ m ∈ (topW D (∑ u ∈ s, shiftHom h (β u) (G u))).support,
          (ydeg m : ℤ) ≤ s.sup' hs M - ∑ u ∈ s, (n u : ℤ) + 1)) :
    ∃ q : ℕ, ∃ u₀ ∈ s, M u₀ = s.sup' hs M ∧
      (∀ u ∈ s, G u ≠ 0 ∧ wt D (G u) = q * D) ∧
      (∀ u ∈ s, u ≠ u₀ → n u = 1 ∧ M u = q) ∧
      (∀ u ∈ s, ∀ m ∈ (topW D (G u)).support, ∀ l : Fin h, D ∣ m (l, 1)) ∧
      (∃ m ∈ (topW D (G u₀)).support, (ydeg m : ℤ) ≤ M u₀ - n u₀ + 1) ∧
      (∀ m ∈ (∑ u ∈ s, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D)
            (topW D (G u))).support,
          (ydeg m : ℤ) ≤ s.sup' hs M - ∑ u ∈ s, (n u : ℤ) + 1) := by
  classical
  set Mx : ℤ := s.sup' hs M with hMx_def
  set n' : ℤ := ∑ u ∈ s, (n u : ℤ) with hn'_def
  set Gs : PRing h := ∑ u ∈ s, shiftHom h (β u) (G u) with hGs_def
  obtain ⟨u₀, hu₀, hu₀M⟩ := Finset.exists_mem_eq_sup' hs M
  have hMu₀ : M u₀ = Mx := hu₀M.symm
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le Nat.zero_lt_one hD
  have hD_pos_Z : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
  -- Step 1: Some child is nonzero (U_nz is nonempty).
  set Unz : Finset U := s.filter (fun u => G u ≠ 0) with hUnz_def
  have hUnz : Unz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ u ∈ s, G u = 0 := by
      intro u hu
      by_contra hne
      have : u ∈ Unz := Finset.mem_filter.mpr ⟨hu, hne⟩
      simp [hemp] at this
    have hGs0 : Gs = 0 := Finset.sum_eq_zero fun u hu => by rw [hall0 u hu, map_zero]
    rcases htight with ⟨_, heq⟩ | ⟨hne, _⟩
    · have hu₀_bd : Mx + 2 ≤ (n u₀ : ℤ) := by rw [← hMu₀]; exact h0 u₀ hu₀ (hall0 u₀ hu₀)
      have hcard_er : 0 < (s.erase u₀).card := by
        rw [Finset.card_erase_of_mem hu₀]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_er
      have hv_mem : v ∈ s := Finset.mem_of_mem_erase hv
      have hsum_ge : (n u₀ : ℤ) + (n v : ℤ) ≤ n' := by
        have hpair : ({u₀, v} : Finset U) ⊆ s := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hu₀
          · exact (Finset.mem_singleton.mp hx) ▸ hv_mem
        have hv_ne : u₀ ≠ v := (Finset.ne_of_mem_erase hv).symm
        calc (n u₀ : ℤ) + (n v : ℤ)
            = ∑ x ∈ ({u₀, v} : Finset U), (n x : ℤ) := by rw [Finset.sum_pair hv_ne]
          _ ≤ ∑ x ∈ s, (n x : ℤ) := Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ => by omega
      have hnv : 1 ≤ (n v : ℤ) := by exact_mod_cast hn v hv_mem
      omega
    · exact hne hGs0
  -- Step 2: Maximal weight W, active set U*, and quotient q = W / D.
  set W : ℕ := Unz.sup' hUnz (fun u => wt D (G u)) with hW_def
  set Ustar : Finset U := Unz.filter (fun u => wt D (G u) = W) with hUstar_def
  have hUstar : Ustar.Nonempty := by
    obtain ⟨u, hu, huW⟩ := Finset.exists_mem_eq_sup' hUnz (fun u => wt D (G u))
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, huW.symm⟩⟩
  have hUstar_sub : Ustar ⊆ s :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hUstar_ne : ∀ u ∈ Ustar, G u ≠ 0 :=
    fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
  have hUstar_wt : ∀ u ∈ Ustar, wt D (G u) = W :=
    fun u hu => (Finset.mem_filter.mp hu).2
  set q : ℕ := W / D with hq_def
  have hqD_le : q * D ≤ W := Nat.div_mul_le_self W D
  -- Actual minimal y-degree on each active top part.
  let p : U → ℕ := fun u =>
    if hu : (topW D (G u)).support.Nonempty then (topW D (G u)).support.inf' hu ydeg else 0
  have hp_spec : ∀ u ∈ Ustar,
      (∀ m ∈ (topW D (G u)).support, p u ≤ ydeg m) ∧
      (∃ m ∈ (topW D (G u)).support, ydeg m = p u) := by
    intro u hu
    have hne_top : (topW D (G u)).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr (topW_ne_zero D (G u) (hUstar_ne u hu))
    simp only [p, dite_eq_left hne_top]
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_inf' hne_top ydeg
    exact ⟨fun m' hm' => Finset.inf'_le ydeg hm', m, hm, hmeq.symm⟩
  have hW_le_DM : ∀ u ∈ Ustar, (W : ℤ) ≤ (D : ℤ) * M u := by
    intro u hu
    obtain ⟨m, hm, _⟩ := (hp_spec u hu).2
    have ⟨hmG, hmw, _⟩ := mem_support_topW D (G u) m hm
    have hsplit : (W : ℤ) = (Finsupp.weight (wD (D - 1)) m : ℤ) + (ydeg m : ℤ) := by
      have h1' : W = Finsupp.weight (wD (D - 1)) m + ydeg m := by
        rw [← hUstar_wt u hu, ← hmw, weight_wD_eq_add D hD m]
      exact_mod_cast h1'
    have hb2 := h2 u (hUstar_sub hu) m hmG
    have hb3 := h3 u (hUstar_sub hu) m hmG
    have hDm : ((D - 1 : ℕ) : ℤ) * M u + M u = (D : ℤ) * M u := by
      have : ((D - 1 : ℕ) : ℤ) + 1 = (D : ℤ) := by omega
      rw [← this]; ring
    linarith
  have hq_le_M : ∀ u ∈ Ustar, (q : ℤ) ≤ M u := by
    intro u hu
    have h1' : (q : ℤ) * (D : ℤ) ≤ (W : ℤ) := by exact_mod_cast hqD_le
    have h2' := hW_le_DM u hu
    nlinarith
  have hp_le_q : ∀ u ∈ Ustar, p u ≤ q := by
    intro u hu
    obtain ⟨m, hm, hmp⟩ := (hp_spec u hu).2
    have ⟨_, hmw, _⟩ := mem_support_topW D (G u) m hm
    have hDy : D * ydeg m ≤ W := by
      rw [← hUstar_wt u hu, ← hmw, weight_wD]
      omega
    rw [← hmp]
    exact (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact hDy)
  have hp_lb : ∀ u ∈ Ustar, M u - (n u : ℤ) + 1 ≤ (p u : ℤ) := by
    intro u hu
    obtain ⟨m, hm, hmp⟩ := (hp_spec u hu).2
    rw [← hmp]
    exact h1 u (hUstar_sub hu) (hUstar_ne u hu) m hm
  -- Helper: if u₀ ∉ Ustar then q - Mx + n u₀ ≥ 1.
  have hgap_of_out : 1 ≤ (q : ℤ) - Mx + (n u₀ : ℤ) := by
    by_cases hGu₀ : G u₀ = 0
    · have h0u := h0 u₀ hu₀ hGu₀
      have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
      linarith [hMu₀]
    · have hu₀_nz : u₀ ∈ Unz := Finset.mem_filter.mpr ⟨hu₀, hGu₀⟩
      have hwt_le : wt D (G u₀) ≤ W := Finset.le_sup' (fun x => wt D (G x)) hu₀_nz
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (topW_ne_zero D (G u₀) hGu₀)
      have ⟨_, hmw, _⟩ := mem_support_topW D (G u₀) m hm
      have hDy : D * ydeg m ≤ W := by
        have : D * ydeg m ≤ wt D (G u₀) := by rw [← hmw, weight_wD]; omega
        exact this.trans hwt_le
      have hy_le_q : ydeg m ≤ q := (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact hDy)
      have hlb := h1 u₀ hu₀ hGu₀ m hm
      have hy_le_q_Z : (ydeg m : ℤ) ≤ (q : ℤ) := by exact_mod_cast hy_le_q
      rw [← hMu₀]; omega
  -- Step 3: Weight-W component of Gs equals the shifted top sum Z.
  set Z : PRing h :=
    ∑ u ∈ Ustar, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (topW D (G u)) with hZ_def
  have hGs_wt : ∀ m ∈ Gs.support, Finsupp.weight (wD D) m ≤ W := by
    intro m hm
    have hmem_sum := MvPolynomial.support_sum hm
    obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp hmem_sum
    have hGu_le : ∀ m' ∈ (G u).support, Finsupp.weight (wD D) m' ≤ W := by
      intro m' hm'
      have hGu_ne : G u ≠ 0 := by
        intro hz; simp [hz] at hmu
      have hu_nz : u ∈ Unz := Finset.mem_filter.mpr ⟨hu, hGu_ne⟩
      exact (le_wt D (G u) m' hm').trans (Finset.le_sup' (fun x => wt D (G x)) hu_nz)
    exact shift_weight_le D (β u) (natDegree_le_of_sub_leading (hβ u hu)) (G u) W hGu_le m hmu
  have hGs_comp : MvPolynomial.weightedHomogeneousComponent (wD D) W Gs = Z := by
    rw [hGs_def, map_sum]
    have hstep : ∀ u ∈ s,
        MvPolynomial.weightedHomogeneousComponent (wD D) W (shiftHom h (β u) (G u)) =
          shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D)
            (MvPolynomial.weightedHomogeneousComponent (wD D) W (G u)) := by
      intro u hu
      have hGu_le : ∀ m' ∈ (G u).support, Finsupp.weight (wD D) m' ≤ W := by
        intro m' hm'
        have hGu_ne : G u ≠ 0 := by
          intro hz; simp [hz] at hm'
        have hu_nz : u ∈ Unz := Finset.mem_filter.mpr ⟨hu, hGu_ne⟩
        exact (le_wt D (G u) m' hm').trans (Finset.le_sup' (fun x => wt D (G x)) hu_nz)
      exact shift_component D hD (β u) (α u) (hβ u hu) (G u) W hGu_le
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_subset hUstar_sub]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [topW, hUstar_wt u hu]
    · intro u hu hnot
      have hcomp0 : MvPolynomial.weightedHomogeneousComponent (wD D) W (G u) = 0 := by
        by_cases hGu : G u = 0
        · simp [hGu]
        · have hu_nz : u ∈ Unz := Finset.mem_filter.mpr ⟨hu, hGu⟩
          have hlt : wt D (G u) < W := by
            have hle : wt D (G u) ≤ W := Finset.le_sup' (fun x => wt D (G x)) hu_nz
            have hne : wt D (G u) ≠ W := fun heq => hnot (Finset.mem_filter.mpr ⟨hu_nz, heq⟩)
            omega
          exact weightedHomogeneousComponent_eq_zero_of_lt fun m' hm' =>
            (le_wt D (G u) m' hm').trans_lt hlt
      rw [hcomp0, map_zero]
  -- Step 4: Bound B from below by Mx - n' + 1 and from above via shift_bound + htight.
  set B : ℤ := (q : ℤ) + 1 - ∑ u ∈ Ustar, ((q : ℤ) - p u + 1) with hB_def
  have hB_diff_eq :
      B - (Mx - n' + 1) =
        ((q : ℤ) - Mx + ∑ u ∈ Ustar, (M u - (q : ℤ))) +
        (∑ u ∈ s \ Ustar, (n u : ℤ)) +
        (∑ u ∈ Ustar, ((p u : ℤ) - (M u - (n u : ℤ) + 1))) := by
    have hns : n' = (∑ u ∈ Ustar, (n u : ℤ)) + (∑ u ∈ s \ Ustar, (n u : ℤ)) := by
      rw [hn'_def, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUstar_sub]
    have hsum1 :
        ∑ u ∈ Ustar, ((q : ℤ) - p u + 1) =
          (∑ u ∈ Ustar, (n u : ℤ)) - (∑ u ∈ Ustar, (M u - (q : ℤ))) -
            (∑ u ∈ Ustar, ((p u : ℤ) - (M u - (n u : ℤ) + 1))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hB_def, hns, hsum1]
    ring
  have hslack_ge : ∀ u ∈ s \ Ustar, 0 ≤ (n u : ℤ) := fun _ _ => by omega
  have hslack_p : ∀ u ∈ Ustar, 0 ≤ (p u : ℤ) - (M u - (n u : ℤ) + 1) :=
    fun u hu => by linarith [hp_lb u hu]
  have hslack_M : ∀ u ∈ Ustar, 0 ≤ M u - (q : ℤ) :=
    fun u hu => by linarith [hq_le_M u hu]
  have hB_ge : Mx - n' + 1 ≤ B := by
    have hsum_sdiff : 0 ≤ ∑ u ∈ s \ Ustar, (n u : ℤ) := Finset.sum_nonneg hslack_ge
    have hsum_p : 0 ≤ ∑ u ∈ Ustar, ((p u : ℤ) - (M u - (n u : ℤ) + 1)) := Finset.sum_nonneg hslack_p
    have hsum_M : 0 ≤ ∑ u ∈ Ustar, (M u - (q : ℤ)) := Finset.sum_nonneg hslack_M
    by_cases hu₀_in : u₀ ∈ Ustar
    · have hpart : ∑ u ∈ Ustar, (M u - (q : ℤ)) =
          (Mx - (q : ℤ)) + ∑ u ∈ Ustar.erase u₀, (M u - (q : ℤ)) := by
        rw [← hMu₀, ← Finset.add_sum_erase _ _ hu₀_in]
      have hsum_er : 0 ≤ ∑ u ∈ Ustar.erase u₀, (M u - (q : ℤ)) :=
        Finset.sum_nonneg fun u hu => hslack_M u (Finset.mem_of_mem_erase hu)
      linarith [hB_diff_eq, hpart]
    · have hu₀_sd : u₀ ∈ s \ Ustar := Finset.mem_sdiff.mpr ⟨hu₀, hu₀_in⟩
      have hpart_n : ∑ u ∈ s \ Ustar, (n u : ℤ) =
          (n u₀ : ℤ) + ∑ u ∈ (s \ Ustar).erase u₀, (n u : ℤ) := by
        rw [← Finset.add_sum_erase _ _ hu₀_sd]
      have hsum_n_er : 0 ≤ ∑ u ∈ (s \ Ustar).erase u₀, (n u : ℤ) :=
        Finset.sum_nonneg fun u hu => hslack_ge u (Finset.mem_of_mem_erase hu)
      linarith [hB_diff_eq, hpart_n, hgap_of_out]
  have hsb := shift_bound D hD Ustar hUstar α (hα.mono hUstar_sub)
    (fun u => topW D (G u)) W
    (fun u hu => topW_ne_zero D (G u) (hUstar_ne u hu))
    (fun u hu => by rw [topW, hUstar_wt u hu]; exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous W (G u))
    p (fun u hu => (hp_spec u hu).1)
  have hB_le_and_Z :
      B ≤ Mx - n' + 1 ∧
      (∀ m ∈ Z.support, (ydeg m : ℤ) ≤ Mx - n' + 1) ∧
      (Z = 0 → B = -1) := by
    rcases htight with ⟨hGs0, hMx_eq⟩ | ⟨hGs_ne, htop_le⟩
    · have hZ0 : Z = 0 := by rw [← hGs_comp, hGs0, map_zero]
      have hB_le1 : B ≤ -1 := by rw [hB_def, hq_def]; exact hsb.1 hZ0
      refine ⟨by omega, fun m hm => by simp [hZ0] at hm, fun _ => by omega⟩
    · have htop_ne : (topW D Gs).support.Nonempty :=
        MvPolynomial.support_nonempty.mpr (topW_ne_zero D Gs hGs_ne)
      obtain ⟨m₀, hm₀⟩ := htop_ne
      have hMx_nn : 0 ≤ Mx - n' + 1 := (Int.natCast_nonneg (ydeg m₀)).trans (htop_le m₀ hm₀)
      have hZ_ne : Z ≠ 0 := by
        intro hZ0
        have hB_le1 : B ≤ -1 := by rw [hB_def, hq_def]; exact hsb.1 hZ0
        omega
      have ⟨_, htop_eq⟩ := topW_eq_component D Gs W hGs_wt (hGs_comp.symm ▸ hZ_ne)
      have htop_Z : topW D Gs = Z := htop_eq.trans hGs_comp
      obtain ⟨m₁, hm₁, hm₁_ge⟩ := hsb.2 hZ_ne
      have hm₁_le : (ydeg m₁ : ℤ) ≤ Mx - n' + 1 := htop_le m₁ (htop_Z.symm ▸ hm₁)
      exact ⟨hm₁_ge.trans hm₁_le, fun m hm => htop_le m (htop_Z.symm ▸ hm), fun hZ0 => absurd hZ0 hZ_ne⟩
  have hB_eq : B = Mx - n' + 1 := le_antisymm hB_le_and_Z.1 hB_ge
  -- Step 5: Vanishing of all slacks.
  have hu₀_in : u₀ ∈ Ustar := by
    by_contra hu₀_out
    have hu₀_sd : u₀ ∈ s \ Ustar := Finset.mem_sdiff.mpr ⟨hu₀, hu₀_out⟩
    have hpart_n : ∑ u ∈ s \ Ustar, (n u : ℤ) =
        (n u₀ : ℤ) + ∑ u ∈ (s \ Ustar).erase u₀, (n u : ℤ) := by
      rw [← Finset.add_sum_erase _ _ hu₀_sd]
    have hsum_n_er : 0 ≤ ∑ u ∈ (s \ Ustar).erase u₀, (n u : ℤ) :=
      Finset.sum_nonneg fun u hu => hslack_ge u (Finset.mem_of_mem_erase hu)
    have hsum_p : 0 ≤ ∑ u ∈ Ustar, ((p u : ℤ) - (M u - (n u : ℤ) + 1)) := Finset.sum_nonneg hslack_p
    have hsum_M : 0 ≤ ∑ u ∈ Ustar, (M u - (q : ℤ)) := Finset.sum_nonneg hslack_M
    linarith [hB_diff_eq, hpart_n, hgap_of_out]
  have hzero_sum :
      (∑ u ∈ Ustar.erase u₀, (M u - (q : ℤ))) +
      (∑ u ∈ s \ Ustar, (n u : ℤ)) +
      (∑ u ∈ Ustar, ((p u : ℤ) - (M u - (n u : ℤ) + 1))) = 0 := by
    have hpart : ∑ u ∈ Ustar, (M u - (q : ℤ)) =
        (Mx - (q : ℤ)) + ∑ u ∈ Ustar.erase u₀, (M u - (q : ℤ)) := by
      rw [← hMu₀, ← Finset.add_sum_erase _ _ hu₀_in]
    linarith [hB_diff_eq, hpart, hB_eq]
  have hsum_er_nn : 0 ≤ ∑ u ∈ Ustar.erase u₀, (M u - (q : ℤ)) :=
    Finset.sum_nonneg fun u hu => hslack_M u (Finset.mem_of_mem_erase hu)
  have hsum_sd_nn : 0 ≤ ∑ u ∈ s \ Ustar, (n u : ℤ) := Finset.sum_nonneg hslack_ge
  have hsum_p_nn : 0 ≤ ∑ u ∈ Ustar, ((p u : ℤ) - (M u - (n u : ℤ) + 1)) := Finset.sum_nonneg hslack_p
  have hsum_er0 : ∑ u ∈ Ustar.erase u₀, (M u - (q : ℤ)) = 0 := by linarith
  have hsum_sd0 : ∑ u ∈ s \ Ustar, (n u : ℤ) = 0 := by linarith
  have hsum_p0 : ∑ u ∈ Ustar, ((p u : ℤ) - (M u - (n u : ℤ) + 1)) = 0 := by linarith
  have hUstar_eq_s : Ustar = s := by
    refine Finset.Subset.antisymm hUstar_sub fun u hu => ?_
    by_contra hnot
    have hsd : u ∈ s \ Ustar := Finset.mem_sdiff.mpr ⟨hu, hnot⟩
    have hnu0 : (n u : ℤ) = 0 := (Finset.sum_eq_zero_iff_of_nonneg hslack_ge).mp hsum_sd0 u hsd
    have hnu1 : 1 ≤ (n u : ℤ) := by exact_mod_cast hn u hu
    omega
  have hM_other : ∀ u ∈ s, u ≠ u₀ → M u = (q : ℤ) := by
    intro u hu hne
    have hmem : u ∈ Ustar.erase u₀ := Finset.mem_erase.mpr ⟨hne, hUstar_eq_s.symm ▸ hu⟩
    have h0' : M u - (q : ℤ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x hx => hslack_M x (Finset.mem_of_mem_erase hx)).mp
        hsum_er0 u hmem
    linarith
  have hp_eq : ∀ u ∈ s, (p u : ℤ) = M u - (n u : ℤ) + 1 := by
    intro u hu
    have h0' := (Finset.sum_eq_zero_iff_of_nonneg hslack_p).mp hsum_p0 u (hUstar_eq_s.symm ▸ hu)
    linarith
  -- Step 6: W = q * D and n_u = 1 for u ≠ u₀.
  have hW_eq : W = q * D := by
    have hcard_er : 0 < (s.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_er
    have hv_s : v ∈ s := Finset.mem_of_mem_erase hv
    have hv_ne : v ≠ u₀ := Finset.ne_of_mem_erase hv
    have hle : (W : ℤ) ≤ (q : ℤ) * (D : ℤ) := by
      have := hW_le_DM v (hUstar_eq_s.symm ▸ hv_s)
      rw [hM_other v hv_s hv_ne] at this
      linarith
    have hge : (q : ℤ) * (D : ℤ) ≤ (W : ℤ) := by exact_mod_cast hqD_le
    exact_mod_cast le_antisymm hle hge
  have hn_other : ∀ u ∈ s, u ≠ u₀ → n u = 1 := by
    intro u hu hne
    have hMu : M u = (q : ℤ) := hM_other u hu hne
    obtain ⟨m, hm, hmp⟩ := (hp_spec u (hUstar_eq_s.symm ▸ hu)).2
    have ⟨hmG, hmw, _⟩ := mem_support_topW D (G u) m hm
    have hsplit : (q : ℤ) * (D : ℤ) = (Finsupp.weight (wD (D - 1)) m : ℤ) + (ydeg m : ℤ) := by
      have h1' : Finsupp.weight (wD D) m = q * D := by
        rw [hmw, hUstar_wt u (hUstar_eq_s.symm ▸ hu), hW_eq]
      have h1'' : Finsupp.weight (wD D) m = Finsupp.weight (wD (D - 1)) m + ydeg m :=
        weight_wD_eq_add D hD m
      have : q * D = Finsupp.weight (wD (D - 1)) m + ydeg m := h1'.symm.trans h1''
      exact_mod_cast this
    have hb2 := h2 u hu m hmG
    rw [hMu] at hb2
    have hq_le_y : (q : ℤ) ≤ (ydeg m : ℤ) := by
      have hDm : ((D - 1 : ℕ) : ℤ) * (q : ℤ) + (q : ℤ) = (q : ℤ) * (D : ℤ) := by
        have : ((D - 1 : ℕ) : ℤ) + 1 = (D : ℤ) := by omega
        rw [← this]; ring
      linarith
    have hp_val := hp_eq u hu
    rw [hMu] at hp_val
    have hnu_le : n u ≤ 1 := by omega
    exact le_antisymm hnu_le (hn u hu)
  -- Step 7: Per-factor divisibility via shift_bound_slot.
  have hdiv : ∀ u ∈ s, ∀ m ∈ (topW D (G u)).support, ∀ l : Fin h, D ∣ m (l, 1) := by
    intro u hu m hm
    set w : Fin h → ℕ := Finsupp.weight (slotWt D) m with hw_def
    have hw_sum : ∑ l : Fin h, w l = q * D := by
      have ⟨_, hmw, _⟩ := mem_support_topW D (G u) m hm
      calc ∑ l : Fin h, w l
          = ∑ l : Fin h, (D * m (l, 0) + m (l, 1)) :=
              Finset.sum_congr rfl fun l _ => weight_slotWt D m l
        _ = D * ydeg m + tdeg m := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        _ = Finsupp.weight (wD D) m := (weight_wD D m).symm
        _ = q * D := by rw [hmw, hUstar_wt u (hUstar_eq_s.symm ▸ hu), hW_eq]
    let F : U → PRing h := fun u' =>
      MvPolynomial.weightedHomogeneousComponent (slotWt D) w (topW D (G u'))
    set sw : Finset U := s.filter (fun u' => F u' ≠ 0) with hsw_def
    have hu_sw : u ∈ sw := by
      refine Finset.mem_filter.mpr ⟨hu, ?_⟩
      intro hzero
      have hcm : (F u).coeff m = 0 := by rw [hzero]; simp
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hcm
      exact (MvPolynomial.mem_support_iff.mp hm) hcm
    have hsw : sw.Nonempty := ⟨u, hu_sw⟩
    set qw : ℕ := ∑ l : Fin h, w l / D with hqw_def
    have hqw_le_q : qw ≤ q := by
      have hmul : qw * D ≤ q * D := by
        rw [← hw_sum, hqw_def, Finset.sum_mul]
        exact Finset.sum_le_sum fun l _ => Nat.div_mul_le_self (w l) D
      exact Nat.le_of_mul_le_mul_right hmul hD_pos
    set Zw : PRing h :=
      ∑ u' ∈ sw, shiftHom h (Polynomial.C (α u') * Polynomial.X ^ D) (F u') with hZw_def
    have hZ_comp : MvPolynomial.weightedHomogeneousComponent (slotWt D) w Z = Zw := by
      rw [hZ_def, hUstar_eq_s, map_sum]
      have hstep : ∀ u' ∈ s,
          MvPolynomial.weightedHomogeneousComponent (slotWt D) w
            (shiftHom h (Polynomial.C (α u') * Polynomial.X ^ D) (topW D (G u'))) =
          shiftHom h (Polynomial.C (α u') * Polynomial.X ^ D) (F u') :=
        fun u' _ => weightedHomogeneousComponent_slot_shift D (α u') (topW D (G u')) w
      rw [Finset.sum_congr rfl hstep,
        ← Finset.sum_subset (Finset.filter_subset (fun u' => F u' ≠ 0) s)]
      intro u' hu' hnot
      have hF0 : F u' = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hu', hne⟩)
      rw [hF0, map_zero]
    have hsbs := shift_bound_slot D hD sw hsw α (hα.mono (Finset.filter_subset _ _)) F w
      (fun u' hu' => (Finset.mem_filter.mp hu').2)
      (fun u' _ => MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous w (topW D (G u')))
      p (fun u' hu' m' hm' => by
        have hm'_top : m' ∈ (topW D (G u')).support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_weightedHomogeneousComponent] at hm'
          rw [MvPolynomial.mem_support_iff]
          split_ifs at hm' with h
          · exact hm'
          · exact absurd rfl hm'
        exact (hp_spec u' (hUstar_eq_s.symm ▸ (Finset.mem_filter.mp hu').1)).1 m' hm'_top)
    set Bw : ℤ := (qw : ℤ) + 1 - ∑ u' ∈ sw, ((qw : ℤ) - p u' + 1) with hBw_def
    have hBw_diff :
        Bw - B =
          ((q : ℤ) - (qw : ℤ)) * ((sw.card : ℤ) - 1) +
          ∑ u' ∈ s \ sw, ((q : ℤ) - p u' + 1) := by
      have hsum_split :
          ∑ u' ∈ s, ((q : ℤ) - p u' + 1) =
            (∑ u' ∈ sw, ((q : ℤ) - p u' + 1)) + ∑ u' ∈ s \ sw, ((q : ℤ) - p u' + 1) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hsw_diff :
          (∑ u' ∈ sw, ((q : ℤ) - p u' + 1)) - (∑ u' ∈ sw, ((qw : ℤ) - p u' + 1)) =
            (sw.card : ℤ) * ((q : ℤ) - (qw : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ u' ∈ sw, (((q : ℤ) - p u' + 1) - ((qw : ℤ) - p u' + 1))
            = ∑ _u' ∈ sw, ((q : ℤ) - (qw : ℤ)) := Finset.sum_congr rfl fun _ _ => by ring
          _ = (sw.card : ℤ) * ((q : ℤ) - (qw : ℤ)) := by simp [mul_sub]
      rw [hBw_def, hB_def, hUstar_eq_s, hsum_split]
      linarith
    have hsw_term_ge : ∀ u' ∈ s \ sw, 1 ≤ (q : ℤ) - p u' + 1 := by
      intro u' hu'
      have hu'_s : u' ∈ s := (Finset.mem_sdiff.mp hu').1
      have hpq := hp_le_q u' (hUstar_eq_s.symm ▸ hu'_s)
      omega
    have hBw_ge : B ≤ Bw := by
      have h1' : 0 ≤ ((q : ℤ) - (qw : ℤ)) * ((sw.card : ℤ) - 1) := by
        have ha : 0 ≤ (q : ℤ) - (qw : ℤ) := by omega
        have hb : 0 ≤ (sw.card : ℤ) - 1 := by
          have : 1 ≤ sw.card := hsw.card_pos
          omega
        exact mul_nonneg ha hb
      have h2' : 0 ≤ ∑ u' ∈ s \ sw, ((q : ℤ) - p u' + 1) :=
        Finset.sum_nonneg fun u' hu' => by linarith [hsw_term_ge u' hu']
      linarith [hBw_diff]
    have hBw_le : Bw ≤ B := by
      rcases htight with ⟨hGs0, _⟩ | ⟨hGs_ne, htop_le⟩
      · have hZ0 : Z = 0 := by rw [← hGs_comp, hGs0, map_zero]
        have hZw0 : Zw = 0 := by rw [← hZ_comp, hZ0, map_zero]
        have h1' : Bw ≤ -1 := hsbs.1 hZw0
        have h2' : B = -1 := hB_le_and_Z.2.2 hZ0
        linarith
      · by_cases hZw0 : Zw = 0
        · have h1' : Bw ≤ -1 := hsbs.1 hZw0
          have htop_ne : (topW D Gs).support.Nonempty :=
            MvPolynomial.support_nonempty.mpr (topW_ne_zero D Gs hGs_ne)
          obtain ⟨m₀, hm₀⟩ := htop_ne
          have hMx_nn : 0 ≤ Mx - n' + 1 :=
            (Int.natCast_nonneg (ydeg m₀)).trans (htop_le m₀ hm₀)
          linarith [hB_eq]
        · obtain ⟨m₁, hm₁, hm₁_ge⟩ := hsbs.2 hZw0
          have hm₁_Z : m₁ ∈ Z.support := by
            change m₁ ∈ Zw.support at hm₁
            rw [← hZ_comp, MvPolynomial.mem_support_iff,
              MvPolynomial.coeff_weightedHomogeneousComponent] at hm₁
            rw [MvPolynomial.mem_support_iff]
            split_ifs at hm₁ with h
            · exact hm₁
            · exact absurd rfl hm₁
          have hm₁_le : (ydeg m₁ : ℤ) ≤ Mx - n' + 1 := hB_le_and_Z.2.1 m₁ hm₁_Z
          linarith [hB_eq]
    have hBw_eq : Bw = B := le_antisymm hBw_le hBw_ge
    have hprod_nn : 0 ≤ ((q : ℤ) - (qw : ℤ)) * ((sw.card : ℤ) - 1) := by
      have ha : 0 ≤ (q : ℤ) - (qw : ℤ) := by omega
      have hb : 0 ≤ (sw.card : ℤ) - 1 := by
        have : 1 ≤ sw.card := hsw.card_pos
        omega
      exact mul_nonneg ha hb
    have hsum_sw_nn : 0 ≤ ∑ u' ∈ s \ sw, ((q : ℤ) - p u' + 1) :=
      Finset.sum_nonneg fun u' hu' => by linarith [hsw_term_ge u' hu']
    have hsum_sw0 : ∑ u' ∈ s \ sw, ((q : ℤ) - p u' + 1) = 0 := by linarith [hBw_diff, hBw_eq]
    have hprod0 : ((q : ℤ) - (qw : ℤ)) * ((sw.card : ℤ) - 1) = 0 := by linarith [hBw_diff, hBw_eq]
    have hsw_eq_s : sw = s := by
      refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun u' hu' => ?_
      by_contra hnot
      have hsd : u' ∈ s \ sw := Finset.mem_sdiff.mpr ⟨hu', hnot⟩
      have h0' : (q : ℤ) - p u' + 1 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x hx => by linarith [hsw_term_ge x hx]).mp
          hsum_sw0 u' hsd
      have h1' := hsw_term_ge u' hsd
      omega
    have hqw_eq_q : qw = q := by
      have hcard_pos : (sw.card : ℤ) - 1 ≠ 0 := by rw [hsw_eq_s]; omega
      have := (mul_eq_zero.mp hprod0).resolve_right hcard_pos
      omega
    have hdvd_w := dvd_of_sum_div_eq hD w hw_sum hqw_eq_q
    intro l
    have hwl := hdvd_w l
    rw [hw_def, weight_slotWt] at hwl
    exact (Nat.dvd_add_right ⟨m (l, 0), rfl⟩).mp hwl
  -- Step 8: Assemble all conclusions.
  refine ⟨q, u₀, hu₀, hMu₀, ?_, ?_, hdiv, ?_, ?_⟩
  · intro u hu
    exact ⟨hUstar_ne u (hUstar_eq_s.symm ▸ hu),
      (hUstar_wt u (hUstar_eq_s.symm ▸ hu)).trans hW_eq⟩
  · intro u hu hne
    exact ⟨hn_other u hu hne, hM_other u hu hne⟩
  · obtain ⟨m, hm, hmp⟩ := (hp_spec u₀ (hUstar_eq_s.symm ▸ hu₀)).2
    exact ⟨m, hm, by rw [hmp]; exact (hp_eq u₀ hu₀).le⟩
  · rw [← hUstar_eq_s]
    exact hB_le_and_Z.2.1

end PolyProgComplexityLengthFive

end
