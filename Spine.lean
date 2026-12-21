module

public import TightStep
public import UpperBound

@[expose] public section

/-!
# Spine: caterpillar descent in the maximal-degree case (Theorem 1.1(3a))

If a normalized cluster `C` with maximal degree `M` is *tight* — either the root case
(`S_C = 0`, `M + 2 = |C|`) or the spine case (`S_C ≠ 0`, and at some larger scale `D` the top
`D`-part of `S_C` has all slot `t`-exponents divisible by `D` and a monomial of `y`-degree
`≤ M − |C| + 1`) — then `parent_step_tight` at the splitting degree shows that all children but
one are singletons of degree `q < M`, and the remaining child is again tight.  Descending, we reach
the bottom spine cluster `C^{(L)} = Cs` (all children singletons of degree `M`):

* `Cs` is a star: `b_j − b_{js} = α_j t^{ds} + (degree < ds)` with distinct `α_j`;
* every `j ∈ Cs` has `deg R_j = M`, every `j ∈ C \ Cs` has `deg R_j < M`;
* the shifted top sum `∑_{j ∈ Cs} H_j(y + α_j t^{ds})` has all `y`-degrees `≤ M − |Cs| + 1`;
* either `Cs = C` is the root (`L = 0`), or the parent scale `D' > ds` gives per-factor
  divisibility of the top `D'`-part of `S_{Cs}` together with a monomial of `y`-degree
  `≤ M − |Cs| + 1` there.

Main result: `spine_descent`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

/-- **Caterpillar descent** (Theorem 1.1(3a)) down to the bottom spine cluster. -/
theorem spine_descent {ι : Type*} [DecidableEq ι] {h : ℕ} (R : ι → MvPolynomial (Fin h) ℚ)
    (M : ℕ) (hM1 : 1 ≤ M) (C : Finset ι) (hC2 : 2 ≤ C.card) (b : ι → ℚ[X]) (j₀ : ι) (hj₀ : j₀ ∈ C)
    (hb₀ : b j₀ = 0) (hsep : ∀ j ∈ C, ∀ k ∈ C, j ≠ k → 0 < (b j - b k).natDegree)
    (hdeg : ∀ j ∈ C, (R j).totalDegree ≤ M) (hM : ∃ j ∈ C, R j ≠ 0 ∧ (R j).totalDegree = M)
    (htight : (polSum C b h R = 0 ∧ M + 2 = C.card) ∨
      (∃ D : ℕ, (∀ j ∈ C, (b j).natDegree < D) ∧ polSum C b h R ≠ 0 ∧
        (∀ m ∈ (topW D (polSum C b h R)).support, ∀ l : Fin h, D ∣ m (l, 1)) ∧
        (∃ m ∈ (topW D (polSum C b h R)).support, ydeg m + C.card ≤ M + 1))) :
    ∃ (Cs : Finset ι) (js : ι) (ds : ℕ) (α : ι → ℚ),
      Cs ⊆ C ∧ js ∈ Cs ∧ 2 ≤ Cs.card ∧ 1 ≤ ds ∧ Set.InjOn α Cs ∧
      (∀ j ∈ Cs, (b j - b js - Polynomial.C (α j) * Polynomial.X ^ ds).natDegree < ds) ∧
      (∀ j ∈ Cs, R j ≠ 0 ∧ (R j).totalDegree = M) ∧
      (∀ j ∈ C, j ∉ Cs → (R j).totalDegree < M) ∧
      (∀ m ∈ (∑ j ∈ Cs, shiftHom h (Polynomial.C (α j) * Polynomial.X ^ ds)
            (embedY h (MvPolynomial.homogeneousComponent M (R j)))).support,
          ydeg m + Cs.card ≤ M + 1) ∧
      ((Cs = C ∧ M + 2 = C.card) ∨
        (∃ D' : ℕ, ds < D' ∧
          (∀ m ∈ (topW D' (polSum Cs (fun j => b j - b js) h R)).support,
            ∀ l : Fin h, D' ∣ m (l, 1)) ∧
          (∃ m ∈ (topW D' (polSum Cs (fun j => b j - b js) h R)).support,
            ydeg m + Cs.card ≤ M + 1))) := by
  classical
  induction hcard : C.card using Nat.strong_induction_on generalizing C b j₀ with
  | _ n ih =>
    have hC : C.Nonempty := Finset.card_pos.mp (by omega)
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
    have hdeg_le : ∀ j ∈ C, (b j).natDegree ≤ d := natDegree_le_topDeg C b
    have hchild_deg : ∀ a ∈ A, ∀ j ∈ Ca a, (ba a j).natDegree < d := fun a ha j hj =>
      cluster_child_deg C b d hd1 hdeg_le a j hj (rep a) (hrep_Ca a ha)
    have hβ : ∀ a ∈ A, (β a - Polynomial.C a * Polynomial.X ^ d).natDegree < d := by
      intro a ha
      have hc := hrep_coeff a ha
      have hb_le := hdeg_le (rep a) (hrep_C a ha)
      simpa [β, hc] using cluster_rep_shape (b (rep a)) d hd1 hb_le
    have hn : ∀ a ∈ A, 1 ≤ nfn a := fun a ha => Finset.card_pos.mpr (hCa_ne a ha)
    have hsep_a : ∀ a ∈ A, ∀ j ∈ Ca a, ∀ k ∈ Ca a, j ≠ k → 0 < (ba a j - ba a k).natDegree := by
      intro a _ j hj k hk hjk
      have hsub : ba a j - ba a k = b j - b k := by dsimp [ba]; ring
      rw [hsub]
      exact hsep j (Finset.mem_of_mem_filter j hj) k (Finset.mem_of_mem_filter k hk) hjk
    have hIH : ∀ a ∈ A,
        (G a = 0 → Mfn a + 2 ≤ nfn a) ∧
        (∀ D : ℕ, (∀ j ∈ Ca a, (ba a j).natDegree < D) → G a ≠ 0 →
          ∀ m ∈ (topW D (G a)).support, Mfn a - nfn a + 1 ≤ (ydeg m : ℤ)) := by
      intro a ha
      have hres := node_invariant R (Ca a) (hCa_ne a ha) (ba a) (rep a) (hrep_Ca a ha)
        (by simp [ba]) (hsep_a a ha)
      simpa [G, Mfn, nfn, dite_eq_left ha] using hres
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
              have := Finset.le_sup' (s := Ca a)
                (f := fun k => if R k = 0 then (-1 : ℤ) else ((R k).totalDegree : ℤ)) hj
              simp only [hne, ↓reduceIte] at this
              change _ ≤ if ha' : a ∈ A then maxDeg R (Ca a) (hCa_ne a ha') else 0
              rw [dite_eq_left ha]
              exact this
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
            have := Finset.le_sup' (s := Ca a)
              (f := fun k => if R k = 0 then (-1 : ℤ) else ((R k).totalDegree : ℤ)) hj
            simp only [hRj, ↓reduceIte] at this
            change _ ≤ if ha' : a ∈ A then maxDeg R (Ca a) (hCa_ne a ha') else 0
            rw [dite_eq_left ha]
            exact this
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
    have hmaxC : maxDeg R C hC = (M : ℤ) := by
      unfold maxDeg
      apply le_antisymm
      · refine Finset.sup'_le hC _ fun j hj => ?_
        split_ifs
        · omega
        · exact_mod_cast hdeg j hj
      · obtain ⟨jM, hjM, hjM_ne, hjM_deg⟩ := hM
        have := Finset.le_sup' (s := C)
          (f := fun k => if R k = 0 then (-1 : ℤ) else ((R k).totalDegree : ℤ)) hjM
        simp only [hjM_ne, ↓reduceIte, hjM_deg] at this
        exact this
    have hsum_eq : ∑ a ∈ A, shiftHom h (β a) (G a) = polSum C b h R :=
      (cluster_decomp C b R d rep).symm
    have hmax_eq : A.sup' hA_ne Mfn = (M : ℤ) :=
      (maxDeg_children R C hC b d hA_ne hCa_ne).symm.trans hmaxC
    have hcard_eq : ∑ a ∈ A, (nfn a : ℤ) = (C.card : ℤ) := card_children C b d
    have htight_ps :
        ((∑ a ∈ A, shiftHom h (β a) (G a)) = 0 ∧ A.sup' hA_ne Mfn + 2 = ∑ a ∈ A, (nfn a : ℤ)) ∨
        ((∑ a ∈ A, shiftHom h (β a) (G a)) ≠ 0 ∧
          ∀ m ∈ (topW d (∑ a ∈ A, shiftHom h (β a) (G a))).support,
            (ydeg m : ℤ) ≤ A.sup' hA_ne Mfn - ∑ a ∈ A, (nfn a : ℤ) + 1) := by
      rw [hsum_eq, hmax_eq, hcard_eq]
      rcases htight with ⟨hS0, hM2⟩ | ⟨D, hD, hS_ne, _, ⟨m₀, hm₀, hm₀y⟩⟩
      · exact Or.inl ⟨hS0, by exact_mod_cast hM2⟩
      · refine Or.inr ⟨hS_ne, fun m hm => ?_⟩
        have hD_pos : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) (hD j₀ hj₀)
        have hdD : d < D := (Finset.sup_lt_iff hD_pos).mpr hD
        have hle_M : C.card ≤ M + 1 := by omega
        have hk : ydeg m₀ ≤ M + 1 - C.card := by omega
        have hdm : ydeg m ≤ M + 1 - C.card :=
          ydeg_downgrade (polSum C b h R) d D hdD (M + 1 - C.card) ⟨m₀, hm₀, hk⟩ m hm
        omega
    obtain ⟨q, a₀, ha₀, hMa₀, hT12, hT3, hT4, ⟨m_small, hm_small, hm_small_y⟩, hT6⟩ :=
      parent_step_tight d hd1 A hA2 hA_ne G β id (Set.injOn_id (A : Set ℚ)) hβ nfn Mfn hn h0 h1
        (fun a ha m hm => (h23 a ha m hm).1) (fun a ha m hm => (h23 a ha m hm).2) htight_ps
    rw [hmax_eq] at hMa₀ hT6
    rw [hcard_eq] at hT6
    -- Helper: for any singleton child `Ca a = {j}`, extract `G a = embedY (R j)`, `R j ≠ 0`, `deg = q`.
    have hsing_info : ∀ a ∈ A, ∀ j : ι, Ca a = {j} →
        G a = embedY h (R j) ∧ R j ≠ 0 ∧ (R j).totalDegree = q ∧
          topW d (G a) = embedY h (MvPolynomial.homogeneousComponent (R j).totalDegree (R j)) := by
      intro a ha j hCa_eq
      have hrep_eq : rep a = j := Finset.mem_singleton.mp (hCa_eq ▸ hrep_Ca a ha)
      have hG_eq : G a = embedY h (R j) := by
        dsimp [G]
        rw [hCa_eq]
        exact polSum_singleton_normalized j (ba a) (by simp [ba, hrep_eq]) R
      have hG_ne : G a ≠ 0 := (hT12 a ha).1
      have hRj_ne : R j ≠ 0 := by
        intro hz
        apply hG_ne
        simp [hG_eq, hz]
      have htop := topW_embedY d hd1 (R j)
      have hwt_eq : d * (R j).totalDegree = q * d := by
        rw [← htop.2, ← hG_eq]
        exact (hT12 a ha).2
      have hdeg_eq : (R j).totalDegree = q := by
        rw [mul_comm q d] at hwt_eq
        exact Nat.eq_of_mul_eq_mul_left (by omega) hwt_eq
      exact ⟨hG_eq, hRj_ne, hdeg_eq, by rw [hG_eq, htop.1, topPart]⟩
    by_cases hCa0_sing : (Ca a₀).card = 1
    · -- Case (A): `C_{a₀}` is a singleton, so every child is a singleton and `q = M`.
      have hchild_sing : ∀ a ∈ A, (Ca a).card = 1 := by
        intro a ha
        by_cases ha_eq : a = a₀
        · rwa [ha_eq]
        · exact (hT3 a ha ha_eq).1
      have hq_eq_M : q = M := by
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hCa0_sing
        obtain ⟨_, hRj_ne, hdeg_q, _⟩ := hsing_info a₀ ha₀ j hj
        have hmax_a₀ : Mfn a₀ = ((R j).totalDegree : ℤ) := by
          simp only [Mfn, dite_eq_left ha₀, maxDeg, hj, Finset.sup'_singleton, hRj_ne, ↓reduceIte]
        have : ((R j).totalDegree : ℤ) = (M : ℤ) := hmax_a₀.symm.trans hMa₀
        omega
      let α : ι → ℚ := fun j => (b j).coeff d
      have hα_inj : Set.InjOn α C := by
        intro j₁ hj₁ j₂ hj₂ heq
        have ha₁ : α j₁ ∈ A := Finset.mem_image_of_mem _ hj₁
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hchild_sing (α j₁) ha₁)
        have h1' : j₁ ∈ Ca (α j₁) := Finset.mem_filter.mpr ⟨hj₁, rfl⟩
        have h2' : j₂ ∈ Ca (α j₁) := Finset.mem_filter.mpr ⟨hj₂, heq.symm⟩
        rw [hx] at h1' h2'
        exact (Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm
      have hCa_self : ∀ j ∈ C, Ca (α j) = {j} := by
        intro j hj
        have ha : α j ∈ A := Finset.mem_image_of_mem _ hj
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hchild_sing (α j) ha)
        have hmem : j ∈ Ca (α j) := Finset.mem_filter.mpr ⟨hj, rfl⟩
        rw [hx] at hmem
        rw [hx, Finset.mem_singleton.mp hmem]
      have hdegM : ∀ j ∈ C, R j ≠ 0 ∧ (R j).totalDegree = M := by
        intro j hj
        have ha : α j ∈ A := Finset.mem_image_of_mem _ hj
        obtain ⟨_, hRj_ne, hdeg_q, _⟩ := hsing_info (α j) ha j (hCa_self j hj)
        exact ⟨hRj_ne, hdeg_q.trans hq_eq_M⟩
      have hsum_bij :
          ∑ j ∈ C, shiftHom h (Polynomial.C (α j) * Polynomial.X ^ d)
            (embedY h (MvPolynomial.homogeneousComponent M (R j))) =
          ∑ a ∈ A, shiftHom h (Polynomial.C a * Polynomial.X ^ d) (topW d (G a)) := by
        refine Finset.sum_bij (fun j _ => α j) (fun j hj => Finset.mem_image_of_mem _ hj)
          (fun j₁ hj₁ j₂ hj₂ heq => hα_inj hj₁ hj₂ heq) ?_ ?_
        · intro a ha
          rcases Finset.mem_image.mp ha with ⟨j, hj, hja⟩
          exact ⟨j, hj, hja⟩
        · intro j hj
          have ha : α j ∈ A := Finset.mem_image_of_mem _ hj
          obtain ⟨_, _, hdeg_q, htop_eq⟩ := hsing_info (α j) ha j (hCa_self j hj)
          rw [htop_eq, hdeg_q.trans hq_eq_M]
      refine ⟨C, j₀, d, α, Finset.Subset.rfl, hj₀, hC2, hd1, hα_inj, ?_, hdegM,
        fun _ h1 h2 => (h2 h1).elim, ?_, ?_⟩
      · intro j hj
        simpa [hb₀, α] using cluster_rep_shape (b j) d hd1 (hdeg_le j hj)
      · intro m hm
        rw [hsum_bij] at hm
        have := hT6 m hm
        omega
      · rcases htight with ⟨_, hM2⟩ | ⟨D, hD, _, hdivD, ⟨m₀, hm₀, hm₀y⟩⟩
        · exact Or.inl ⟨rfl, hcard ▸ hM2⟩
        · have hD_pos : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) (hD j₀ hj₀)
          have hdD : d < D := (Finset.sup_lt_iff hD_pos).mpr hD
          have hb_sub : (fun j => b j - b j₀) = b := funext fun j => by simp [hb₀]
          refine Or.inr ⟨D, hdD, ?_, ?_⟩
          · rw [hb_sub]; exact hdivD
          · rw [hb_sub]; exact ⟨m₀, hm₀, hm₀y⟩
    · -- Case (B): `|C_{a₀}| ≥ 2`, so `q < M` and we recurse into `C_{a₀}`.
      have hCa0_2 : 2 ≤ (Ca a₀).card := by
        have := hn a₀ ha₀
        dsimp [nfn] at this
        omega
      have hq_lt_M : q < M := by
        obtain ⟨hm_supp, hm_wt, _⟩ := mem_support_topW d (G a₀) m_small hm_small
        have hwt_q : Finsupp.weight (wD d) m_small = q * d := by
          rw [hm_wt]; exact (hT12 a₀ ha₀).2
        have hwt_split : Finsupp.weight (wD d) m_small =
            Finsupp.weight (wD (d - 1)) m_small + ydeg m_small := by
          rw [weight_wD, weight_wD]
          have hd_eq : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd_eq]
          ring
        have h2_a₀ : (Finsupp.weight (wD (d - 1)) m_small : ℤ) ≤ ((d - 1 : ℕ) : ℤ) * (M : ℤ) := by
          rw [← hMa₀]; exact (h23 a₀ ha₀ m_small hm_supp).1
        have hy_a₀ : (ydeg m_small : ℤ) ≤ (M : ℤ) - 1 := by
          have : (2 : ℤ) ≤ (nfn a₀ : ℤ) := by exact_mod_cast hCa0_2
          omega
        have hmul_lt : (q : ℤ) * (d : ℤ) < (M : ℤ) * (d : ℤ) := by
          have hcast : ((q * d : ℕ) : ℤ) =
              (Finsupp.weight (wD (d - 1)) m_small : ℤ) + (ydeg m_small : ℤ) := by
            exact_mod_cast hwt_q.symm.trans hwt_split
          have hd_cast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
          rw [hd_cast] at h2_a₀
          push_cast at hcast
          linarith
        have hlt_z : (q : ℤ) < (M : ℤ) := lt_of_mul_lt_mul_right hmul_lt (by omega)
        exact_mod_cast hlt_z
      have hM_a₀ : ∃ j ∈ Ca a₀, R j ≠ 0 ∧ (R j).totalDegree = M := by
        have hmax_val : maxDeg R (Ca a₀) (hCa_ne a₀ ha₀) = (M : ℤ) := by
          simpa [Mfn, dite_eq_left ha₀] using hMa₀
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' (hCa_ne a₀ ha₀)
          (fun k => if R k = 0 then (-1 : ℤ) else ((R k).totalDegree : ℤ))
        have hjval : (if R j = 0 then (-1 : ℤ) else ((R j).totalDegree : ℤ)) = (M : ℤ) :=
          hjeq.symm.trans hmax_val
        by_cases hz : R j = 0
        · simp only [hz, ↓reduceIte] at hjval
          omega
        · simp only [hz, ↓reduceIte] at hjval
          exact ⟨j, hj, hz, by exact_mod_cast hjval⟩
      have hlt_card : (Ca a₀).card < n := hcard ▸ cluster_child_card_lt C b d hA2 a₀
      have htight_a₀ :
          (polSum (Ca a₀) (ba a₀) h R = 0 ∧ M + 2 = (Ca a₀).card) ∨
          (∃ D : ℕ, (∀ j ∈ Ca a₀, (ba a₀ j).natDegree < D) ∧ polSum (Ca a₀) (ba a₀) h R ≠ 0 ∧
            (∀ m ∈ (topW D (polSum (Ca a₀) (ba a₀) h R)).support, ∀ l : Fin h, D ∣ m (l, 1)) ∧
            (∃ m ∈ (topW D (polSum (Ca a₀) (ba a₀) h R)).support, ydeg m + (Ca a₀).card ≤ M + 1)) :=
        Or.inr ⟨d, hchild_deg a₀ ha₀, (hT12 a₀ ha₀).1, hT4 a₀ ha₀, m_small, hm_small, by
          dsimp [nfn] at hm_small_y; omega⟩
      obtain ⟨Cs, js, ds, α, hCs_sub, hjs_Cs, hCs2, hds1, hα_inj, hstar, hdegM, hdeg_lt_rec,
          hZ, hfinal⟩ :=
        ih (Ca a₀).card hlt_card (Ca a₀) hCa0_2 (ba a₀) (rep a₀) (hrep_Ca a₀ ha₀) (by simp [ba])
          (hsep_a a₀ ha₀) (fun j hj => hdeg j (Finset.mem_of_mem_filter j hj)) hM_a₀ htight_a₀ rfl
      have hba_sub : ∀ j : ι, ba a₀ j - ba a₀ js = b j - b js := fun j => by dsimp [ba]; ring
      refine ⟨Cs, js, ds, α, hCs_sub.trans (Finset.filter_subset _ _), hjs_Cs, hCs2, hds1, hα_inj,
        ?_, hdegM, ?_, hZ, ?_⟩
      · intro j hj
        simpa [hba_sub j] using hstar j hj
      · intro j hjC hj_not_Cs
        by_cases hj_a₀ : j ∈ Ca a₀
        · exact hdeg_lt_rec j hj_a₀ hj_not_Cs
        · let a : ℚ := (b j).coeff d
          have ha : a ∈ A := Finset.mem_image_of_mem _ hjC
          have ha_ne : a ≠ a₀ := fun heq => hj_a₀ (Finset.mem_filter.mpr ⟨hjC, heq⟩)
          have hsing : (Ca a).card = 1 := (hT3 a ha ha_ne).1
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsing
          have hmem : j ∈ Ca a := Finset.mem_filter.mpr ⟨hjC, rfl⟩
          rw [hx] at hmem
          have hCa_eq : Ca a = {j} := by rw [hx, Finset.mem_singleton.mp hmem]
          obtain ⟨_, _, hdeg_q, _⟩ := hsing_info a ha j hCa_eq
          omega
      · rcases hfinal with ⟨_, hcontra⟩ | ⟨D', hdsD', hdivD', hmD'⟩
        · exfalso
          dsimp [nfn] at hm_small_y
          omega
        · have hfn : (fun j => ba a₀ j - ba a₀ js) = (fun j => b j - b js) := funext hba_sub
          rw [hfn] at hdivD' hmD'
          exact Or.inr ⟨D', hdsD', hdivD', hmD'⟩

end PolyProgComplexityLengthFive

end
