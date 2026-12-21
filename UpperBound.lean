module

public import ParentStep
public import Clusters

@[expose] public section

/-!
# UpperBound: the polarized upper bound `Π_i ≤ N − 2` (Theorem 1.1(1)–(2))

Strong induction on the cluster size along the ultrametric degree tree.  For a cluster `C`
normalized at `j₀ ∈ C` (`b_{j₀} = 0`) with pairwise nonconstant differences:

* (i) if `S_C = 0` then `M_C + 2 ≤ |C|`;
* (ii*) for every scale `D` exceeding all `deg b_j`, if `S_C ≠ 0` then every top-`D` monomial of
  `S_C` has `y`-degree `≥ M_C − |C| + 1`

(`M_C` = maximal total degree on `C`, `deg 0 = −1`).  Singletons are immediate; an internal node
is decomposed into its children (`cluster_decomp`), the children's invariants feed `parent_step`
at the splitting degree, and `ydeg_upgrade` passes from the splitting degree to larger scales.

Main results: `node_invariant`, `upper_bound`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

/-- Left-inverse proof that `embedY h` is injective. -/
private lemma embedY_injective {h : ℕ} : Function.Injective (embedY h) := by
  let inv : PRing h →ₐ[ℚ] MvPolynomial (Fin h) ℚ :=
    MvPolynomial.aeval (fun v : Fin h × Fin 2 => MvPolynomial.X v.1)
  have hcomp : inv.comp (embedY h) = AlgHom.id ℚ (MvPolynomial (Fin h) ℚ) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp [inv, embedY, MvPolynomial.aeval_X]
  exact Function.LeftInverse.injective (g := inv) (fun p => AlgHom.congr_fun hcomp p)

/-- The peeling invariant `(i) ∧ (ii*)` of Theorem 1.1(1), for every normalized cluster. -/
theorem node_invariant {ι : Type*} [DecidableEq ι] {h : ℕ} (R : ι → MvPolynomial (Fin h) ℚ)
    (C : Finset ι) (hC : C.Nonempty) (b : ι → ℚ[X]) (j₀ : ι) (hj₀ : j₀ ∈ C) (hb₀ : b j₀ = 0)
    (hsep : ∀ j ∈ C, ∀ k ∈ C, j ≠ k → 0 < (b j - b k).natDegree) :
    (polSum C b h R = 0 → maxDeg R C hC + 2 ≤ C.card) ∧
    (∀ D : ℕ, (∀ j ∈ C, (b j).natDegree < D) → polSum C b h R ≠ 0 →
      ∀ m ∈ (topW D (polSum C b h R)).support, maxDeg R C hC - C.card + 1 ≤ (ydeg m : ℤ)) := by
  classical
  induction hcard : C.card using Nat.strong_induction_on generalizing C b j₀ with
  | _ n ih =>
    by_cases hC2 : 2 ≤ C.card
    · -- Inductive case: |C| ≥ 2, decompose along splitting degree d = topDeg C b.
      let d : ℕ := topDeg C b
      have htwo := cluster_two_children C b j₀ hj₀ hb₀ hsep hC2
      have hd1 : 1 ≤ d := htwo.1
      let A : Finset ℚ := C.image (fun j => (b j).coeff d)
      have hA2 : 2 ≤ A.card := htwo.2
      have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
      let Ca : ℚ → Finset ι := fun a => C.filter (fun j => (b j).coeff d = a)
      have hCa_ne : ∀ a ∈ A, (Ca a).Nonempty := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, hja⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hja⟩⟩
      let rep : ℚ → ι := fun a =>
        if ha : a ∈ A then (Finset.mem_image.mp ha).choose else j₀
      have hrep_C : ∀ a ∈ A, rep a ∈ C := by
        intro a ha
        have hspec := (Finset.mem_image.mp ha).choose_spec
        simp only [rep, dite_eq_left ha]
        exact hspec.1
      have hrep_coeff : ∀ a ∈ A, (b (rep a)).coeff d = a := by
        intro a ha
        have hspec := (Finset.mem_image.mp ha).choose_spec
        simp only [rep, dite_eq_left ha]
        exact hspec.2
      have hrep_Ca : ∀ a ∈ A, rep a ∈ Ca a := fun a ha =>
        Finset.mem_filter.mpr ⟨hrep_C a ha, hrep_coeff a ha⟩
      let ba : ℚ → ι → ℚ[X] := fun a j => b j - b (rep a)
      let G : ℚ → PRing h := fun a => polSum (Ca a) (ba a) h R
      let β : ℚ → ℚ[X] := fun a => b (rep a)
      let nfn : ℚ → ℕ := fun a => (Ca a).card
      let Mfn : ℚ → ℤ := fun a =>
        if ha : a ∈ A then maxDeg R (Ca a) (hCa_ne a ha) else 0
      -- Apply induction hypothesis to each child.
      have hIH : ∀ a ∈ A,
          (G a = 0 → Mfn a + 2 ≤ nfn a) ∧
          (∀ D : ℕ, (∀ j ∈ Ca a, (ba a j).natDegree < D) → G a ≠ 0 →
            ∀ m ∈ (topW D (G a)).support, Mfn a - nfn a + 1 ≤ (ydeg m : ℤ)) := by
        intro a ha
        have hlt : (Ca a).card < n := hcard ▸ cluster_child_card_lt C b d hA2 a
        have hsep_a : ∀ j ∈ Ca a, ∀ k ∈ Ca a, j ≠ k → 0 < (ba a j - ba a k).natDegree := by
          intro j hj k hk hjk
          have hsub : ba a j - ba a k = b j - b k := by dsimp [ba]; ring
          rw [hsub]
          exact hsep j (Finset.mem_of_mem_filter j hj) k (Finset.mem_of_mem_filter k hk) hjk
        have hres := ih (Ca a).card hlt (Ca a) (hCa_ne a ha) (ba a) (rep a)
          (hrep_Ca a ha) (by simp [ba]) hsep_a rfl
        simpa [G, Mfn, nfn, dite_eq_left ha] using hres
      have hdeg_le : ∀ j ∈ C, (b j).natDegree ≤ d := natDegree_le_topDeg C b
      have hchild_deg : ∀ a ∈ A, ∀ j ∈ Ca a, (ba a j).natDegree < d := fun a ha j hj =>
        cluster_child_deg C b d hd1 hdeg_le a j hj (rep a) (hrep_Ca a ha)
      have hβ : ∀ a ∈ A, (β a - Polynomial.C a * Polynomial.X ^ d).natDegree < d := by
        intro a ha
        have hc := hrep_coeff a ha
        have hb_le := hdeg_le (rep a) (hrep_C a ha)
        simpa [β, hc] using cluster_rep_shape (b (rep a)) d hd1 hb_le
      have h0 : ∀ a ∈ A, G a = 0 → Mfn a + 2 ≤ nfn a := fun a ha => (hIH a ha).1
      have h1 : ∀ a ∈ A, G a ≠ 0 → ∀ m ∈ (topW d (G a)).support, Mfn a - nfn a + 1 ≤ (ydeg m : ℤ) :=
        fun a ha => (hIH a ha).2 d (hchild_deg a ha)
      have h23 : ∀ a ∈ A, ∀ m ∈ (G a).support,
          (Finsupp.weight (wD (d - 1)) m : ℤ) ≤ ((d - 1 : ℕ) : ℤ) * Mfn a ∧ (ydeg m : ℤ) ≤ Mfn a := by
        intro a ha m hm
        have hM_nonneg : 0 ≤ Mfn a := by
          by_contra hneg
          have hG0 : G a = 0 := by
            unfold G polSum
            refine Finset.sum_eq_zero fun j hj => ?_
            have hRj : R j = 0 := by
              by_contra hne
              have hle : ((R j).totalDegree : ℤ) ≤ Mfn a := by
                have := Finset.le_sup'
                  (f := fun k => if R k = 0 then (-1 : ℤ) else ((R k).totalDegree : ℤ)) hj
                simp only [hne, ↓reduceIte] at this
                simpa only [Mfn, dite_eq_left ha, maxDeg] using this
              omega
            simp [hRj]
          simp [hG0] at hm
        let Mnat : ℕ := (Mfn a).toNat
        have hMcast : (Mnat : ℤ) = Mfn a := Int.toNat_of_nonneg hM_nonneg
        have hR_le : ∀ j ∈ Ca a, (R j).totalDegree ≤ Mnat := by
          intro j hj
          by_cases hRj : R j = 0
          · simp [hRj]
          · have hle : ((R j).totalDegree : ℤ) ≤ (Mnat : ℤ) := by
              rw [hMcast]
              have := Finset.le_sup'
                (f := fun k => if R k = 0 then (-1 : ℤ) else ((R k).totalDegree : ℤ)) hj
              simp only [hRj, ↓reduceIte] at this
              simpa only [Mfn, dite_eq_left ha, maxDeg] using this
            exact_mod_cast hle
        have hbd : ∀ j ∈ Ca a, (ba a j).natDegree ≤ d - 1 := by
          intro j hj
          have := hchild_deg a ha j hj
          omega
        have hpw := polSum_weight_le (Ca a) (ba a) R (d - 1) Mnat hbd hR_le m hm
        constructor
        · have : ((Finsupp.weight (wD (d - 1)) m : ℕ) : ℤ) ≤ (((d - 1) * Mnat : ℕ) : ℤ) :=
            Nat.cast_le.mpr hpw.1
          simpa [Nat.cast_mul, hMcast] using this
        · have : ((ydeg m : ℕ) : ℤ) ≤ (Mnat : ℤ) := Nat.cast_le.mpr hpw.2
          simpa [hMcast] using this
      have hps := parent_step d hd1 A hA_ne G β id (Set.injOn_id (A : Set ℚ)) hβ nfn Mfn h0 h1
        (fun a ha m hm => (h23 a ha m hm).1) (fun a ha m hm => (h23 a ha m hm).2)
      have hsum_eq : ∑ a ∈ A, shiftHom h (β a) (G a) = polSum C b h R :=
        (cluster_decomp C b R d rep).symm
      have hmax_eq : A.sup' hA_ne Mfn = maxDeg R C hC :=
        (maxDeg_children R C hC b d hA_ne hCa_ne).symm
      have hcard_eq : ∑ a ∈ A, (nfn a : ℤ) = C.card := card_children C b d
      rw [hsum_eq, hmax_eq, hcard_eq] at hps
      rw [← hcard]
      refine ⟨hps.1, ?_⟩
      intro D hD hS_ne m hm
      have hD_pos : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) (hD j₀ hj₀)
      have hdD : d < D := (Finset.sup_lt_iff hD_pos).mpr hD
      obtain ⟨m₀, hm₀, hm₀y⟩ := hps.2 hS_ne
      by_cases hbound : maxDeg R C hC - C.card + 1 ≤ 0
      · linarith [Int.natCast_nonneg (ydeg m)]
      · let k : ℕ := (maxDeg R C hC - C.card + 1).toNat
        have hk_cast : (k : ℤ) = maxDeg R C hC - C.card + 1 :=
          Int.toNat_of_nonneg (by omega)
        have hkm₀ : k ≤ ydeg m₀ := by
          have : (k : ℤ) ≤ (ydeg m₀ : ℤ) := by linarith
          exact_mod_cast this
        have hkm : k ≤ ydeg m := ydeg_upgrade (polSum C b h R) d D hdD k ⟨m₀, hm₀, hkm₀⟩ m hm
        have : (k : ℤ) ≤ (ydeg m : ℤ) := by exact_mod_cast hkm
        linarith
    · -- Base case: C = {j₀}.
      have hcard1 : C.card = 1 := by
        have hpos : 0 < C.card := Finset.card_pos.mpr hC
        omega
      have hC_eq : C = {j₀} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have : j₀ = x := Finset.mem_singleton.mp (hx ▸ hj₀)
        rw [hx, this]
      have hpol : polSum C b h R = embedY h (R j₀) := by
        rw [hC_eq]
        exact polSum_singleton_normalized j₀ b hb₀ R
      have hmax_val : maxDeg R C hC =
          if R j₀ = 0 then (-1 : ℤ) else ((R j₀).totalDegree : ℤ) := by
        subst hC_eq
        simp [maxDeg]
      constructor
      · intro hzero
        rw [hpol] at hzero
        have hR0 : R j₀ = 0 := embedY_injective (by simpa [map_zero] using hzero)
        rw [hmax_val, ← hcard, hcard1]
        simp [hR0]
      · intro D hD hne m hm
        have hD1 : 1 ≤ D := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hD j₀ hj₀))
        rw [hpol] at hne hm
        have hR_ne : R j₀ ≠ 0 := by intro hz; simp [hz] at hne
        rw [(topW_embedY D hD1 (R j₀)).1] at hm
        obtain ⟨_, k, hk, hy, _⟩ := embedY_support m hm
        rw [topPart, MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hk
        split_ifs at hk with hkdeg
        · rw [hmax_val, ← hcard, hcard1]
          simp only [hR_ne, ↓reduceIte, hy, hkdeg]
          omega
        · exact (hk rfl).elim

/-- **Theorem 1.1(1)–(2)** (polarized upper bound): for separated coordinates, every nonzero
`R_j` in a polarized relation has total degree `≤ N − 2`. -/
theorem upper_bound {N : ℕ} (c : Fin N → ℚ[X]) (hc : Separated c) {h : ℕ}
    (R : Fin N → MvPolynomial (Fin h) ℚ) (hR : PolRel c h R) (j : Fin N) (hj : R j ≠ 0) :
    (R j).totalDegree + 2 ≤ N := by
  let b : Fin N → ℚ[X] := fun k => c k - c j
  have hsep : ∀ k₁ ∈ (Finset.univ : Finset (Fin N)), ∀ k₂ ∈ (Finset.univ : Finset (Fin N)),
      k₁ ≠ k₂ → 0 < (b k₁ - b k₂).natDegree := by
    intro k₁ _ k₂ _ hk
    have : b k₁ - b k₂ = c k₁ - c k₂ := by dsimp [b]; ring
    rw [this]
    exact hc k₁ k₂ hk
  have hinv := (node_invariant R Finset.univ ⟨j, Finset.mem_univ j⟩ b j (Finset.mem_univ j)
    (sub_self (c j)) hsep).1
  have hsum0 : polSum Finset.univ b h R = 0 := by
    have hb_eq : b = fun k => c k + (-c j) := funext fun k => sub_eq_add_neg (c k) (c j)
    rw [hb_eq, polSum_add_const, show polSum Finset.univ c h R = 0 from hR, map_zero]
  have hbound : maxDeg R Finset.univ ⟨j, Finset.mem_univ j⟩ + 2 ≤
      ((Finset.univ : Finset (Fin N)).card : ℤ) := hinv hsum0
  have hle : ((R j).totalDegree : ℤ) ≤ maxDeg R Finset.univ ⟨j, Finset.mem_univ j⟩ := by
    have := Finset.le_sup'
      (f := fun k => if R k = 0 then (-1 : ℤ) else ((R k).totalDegree : ℤ)) (Finset.mem_univ j)
    simpa [maxDeg, hj] using this
  have hcard : (Finset.univ : Finset (Fin N)).card = N := Fintype.card_fin N
  omega

end PolyProgComplexityLengthFive

end
