module

public import Hasse
public import WeightLemmas

@[expose] public section

/-!
# ShiftBound: the weighted Hermite–Hasse bound in the polarized ring (Section 3, `(⋆)`)

At an internal node of the ultrametric degree tree with splitting degree `D ≥ 1`, the children's
top `D`-weight parts `F_u` are shifted by `y ↦ y + α_u t^D`.  Decomposing by the per-slot weight
vector `w` (`w_l = D·k_l + a_l` for a monomial `y^k t^a`) and substituting `y_l = T_l t_l^D`
identifies the slot-`w` part of `F_u` with `t^w · P_{u,w}(T)` where `deg_{T_l} P_{u,w} ≤ ⌊w_l/D⌋`,
and the shift with `T ↦ T + α_u`.  Lemma 2.3 then bounds the `y`-degree of the shifted sum.

Main results:
* `shift_bound_slot` — the per-slot-weight bound (`(⋆)` for one `w`);
* `shift_bound` — the aggregated bound for `D`-weighted-homogeneous `F_u` of common weight `W`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

variable {h : ℕ}

/-- Dehomogenization `y_l ↦ T_l`, `t_l ↦ 1` from `PRing h` to `ℚ[T₁, …, T_h]`. -/
private noncomputable def dehom (h : ℕ) : PRing h →ₐ[ℚ] MvPolynomial (Fin h) ℚ :=
  MvPolynomial.aeval (fun v : Fin h × Fin 2 =>
    if v.2 = 0 then MvPolynomial.X v.1 else 1)

/-- Extract the `y`-exponent vector of a monomial in `PRing h`. -/
private noncomputable def yPart {h : ℕ} (m : Fin h × Fin 2 →₀ ℕ) : Fin h →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun l => m (l, 0))

@[simp]
private lemma yPart_apply (m : Fin h × Fin 2 →₀ ℕ) (l : Fin h) : yPart m l = m (l, 0) := by
  simp [yPart]

private lemma yPart_degree (m : Fin h × Fin 2 →₀ ℕ) : (yPart m).degree = ydeg m := by
  rw [ydeg]
  change ∑ i ∈ (yPart m).support, yPart m i = ∑ l, m (l, 0)
  rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by
    exact Finsupp.notMem_support_iff.mp hx)]
  simp [yPart_apply]

private lemma dehom_monomial (m : Fin h × Fin 2 →₀ ℕ) (c : ℚ) :
    dehom h (MvPolynomial.monomial m c) = MvPolynomial.monomial (yPart m) c := by
  rw [dehom, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Fin.prod_univ_two]
  simp

private lemma eq_of_slotWt_eq_of_yPart_eq {D : ℕ} {w : Fin h → ℕ}
    {m₁ m₂ : Fin h × Fin 2 →₀ ℕ}
    (h₁ : Finsupp.weight (slotWt D) m₁ = w)
    (h₂ : Finsupp.weight (slotWt D) m₂ = w)
    (hy : yPart m₁ = yPart m₂) : m₁ = m₂ := by
  ext ⟨l, i⟩
  have hl0 : m₁ (l, 0) = m₂ (l, 0) := by
    simpa [yPart_apply] using congrFun (congrArg DFunLike.coe hy) l
  fin_cases i
  · exact hl0
  · have hw₁ := congrFun h₁ l
    have hw₂ := congrFun h₂ l
    rw [weight_slotWt] at hw₁ hw₂
    rw [hl0] at hw₁
    change m₁ (l, 1) = m₂ (l, 1)
    omega

private lemma dehom_coeff_of_slotHom {D : ℕ} {w : Fin h → ℕ} {G : PRing h}
    (hhom : MvPolynomial.IsWeightedHomogeneous (slotWt D) G w)
    {m₀ : Fin h × Fin 2 →₀ ℕ} (hm₀ : Finsupp.weight (slotWt D) m₀ = w) :
    (dehom h G).coeff (yPart m₀) = G.coeff m₀ := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  simp_rw [dehom_monomial]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ m ∈ G.support,
      (MvPolynomial.monomial (yPart m) (G.coeff m)).coeff (yPart m₀) =
        if m = m₀ then G.coeff m else 0 := by
    intro m hm
    rw [MvPolynomial.coeff_monomial]
    by_cases heq : m = m₀
    · simp [heq]
    · have hne : yPart m ≠ yPart m₀ := by
        intro hy
        apply heq
        have hw : Finsupp.weight (slotWt D) m = w := hhom (by rwa [MvPolynomial.mem_support_iff] at hm)
        exact eq_of_slotWt_eq_of_yPart_eq hw hm₀ hy
      simp [heq, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm₀s : m₀ ∈ G.support
  · simp [hm₀s]
  · simp [hm₀s, MvPolynomial.notMem_support_iff.mp hm₀s]

private lemma dehom_eq_zero_iff_of_slotHom {D : ℕ} {w : Fin h → ℕ} {G : PRing h}
    (hhom : MvPolynomial.IsWeightedHomogeneous (slotWt D) G w) :
    dehom h G = 0 ↔ G = 0 := by
  constructor
  · intro h0
    ext m
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hm : G.coeff m = 0
    · exact hm
    · exfalso
      have hw : Finsupp.weight (slotWt D) m = w := hhom hm
      have := dehom_coeff_of_slotHom hhom hw
      rw [h0] at this
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
      exact hm this.symm
  · rintro rfl; exact map_zero _

private lemma exists_of_mem_support_dehom {G : PRing h} {k : Fin h →₀ ℕ}
    (hk : k ∈ (dehom h G).support) :
    ∃ m ∈ G.support, yPart m = k := by
  by_contra hnone
  push Not at hnone
  rw [MvPolynomial.mem_support_iff] at hk
  apply hk
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  simp_rw [dehom_monomial]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [MvPolynomial.coeff_monomial]
  simp [hnone m hm]

private lemma dehom_shiftHom (a : ℚ) (D : ℕ) (G : PRing h) :
    dehom h (shiftHom h (Polynomial.C a * Polynomial.X ^ D) G) = diagShift a (dehom h G) := by
  have hhom_eq : (dehom h).comp (shiftHom h (Polynomial.C a * Polynomial.X ^ D)) =
      (diagShift a).comp (dehom h) := by
    apply MvPolynomial.algHom_ext
    intro ⟨l, i⟩
    simp only [AlgHom.comp_apply, dehom, shiftHom, diagShift]
    fin_cases i
    · simp
    · simp
  exact AlgHom.congr_fun hhom_eq G

private lemma isWeightedHomogeneous_sum {M ι : Type*} [AddCommMonoid M]
    (wt : Fin h × Fin 2 → M) (s : Finset ι) (f : ι → PRing h) (w : M)
    (hf : ∀ i ∈ s, MvPolynomial.IsWeightedHomogeneous wt (f i) w) :
    MvPolynomial.IsWeightedHomogeneous wt (∑ i ∈ s, f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isWeightedHomogeneous_zero ℚ wt w
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma shiftHom_slotComponent (D : ℕ) (a : ℚ) (w : Fin h → ℕ) (G : PRing h) :
    MvPolynomial.weightedHomogeneousComponent (slotWt D) w
        (shiftHom h (Polynomial.C a * Polynomial.X ^ D) G) =
      shiftHom h (Polynomial.C a * Polynomial.X ^ D)
        (MvPolynomial.weightedHomogeneousComponent (slotWt D) w G) := by
  have hG : ∀ m : Fin h × Fin 2 →₀ ℕ,
      MvPolynomial.weightedHomogeneousComponent (slotWt D) w
        (shiftHom h (Polynomial.C a * Polynomial.X ^ D)
          (MvPolynomial.monomial m (G.coeff m))) =
      shiftHom h (Polynomial.C a * Polynomial.X ^ D)
        (MvPolynomial.weightedHomogeneousComponent (slotWt D) w
          (MvPolynomial.monomial m (G.coeff m))) := by
    intro m
    have hcomp_mon : MvPolynomial.weightedHomogeneousComponent (slotWt D) w
        (MvPolynomial.monomial m (G.coeff m)) =
        if Finsupp.weight (slotWt D) m = w then MvPolynomial.monomial m (G.coeff m) else 0 := by
      ext m'
      rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      by_cases hw : Finsupp.weight (slotWt D) m = w
      · rw [ite_eq_left hw]
        split_ifs with hm'
        · rfl
        · rw [MvPolynomial.coeff_monomial]
          split_ifs with hmeq
          · subst hmeq; exact absurd hw hm'
          · rfl
      · rw [ite_eq_right hw]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hm'
        · rw [MvPolynomial.coeff_monomial]
          split_ifs with hmeq
          · subst hmeq; exact absurd hm' hw
          · rfl
        · rfl
    rw [hcomp_mon]
    by_cases hw : Finsupp.weight (slotWt D) m = w
    · rw [ite_eq_left hw]
      have hhom : MvPolynomial.IsWeightedHomogeneous (slotWt D)
          (MvPolynomial.monomial m (G.coeff m)) w :=
        MvPolynomial.isWeightedHomogeneous_monomial (slotWt D) m (G.coeff m) hw
      have hsh := shift_isWeightedHomogeneous_slot D a _ w hhom
      exact hsh.weightedHomogeneousComponent_same
    · rw [ite_eq_right hw, map_zero]
      have hhom : MvPolynomial.IsWeightedHomogeneous (slotWt D)
          (MvPolynomial.monomial m (G.coeff m)) (Finsupp.weight (slotWt D) m) :=
        MvPolynomial.isWeightedHomogeneous_monomial (slotWt D) m (G.coeff m) rfl
      have hsh := shift_isWeightedHomogeneous_slot D a _ (Finsupp.weight (slotWt D) m) hhom
      ext m'
      rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hm'
      · by_contra hc
        exact hw ((hsh hc).symm.trans hm')
      · rfl
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp_rw [map_sum]
  exact Finset.sum_congr rfl (fun m _ => hG m)

/-- Monomials of a slot-homogeneous polynomial of slot weight `w` have `y`-degree
`≤ ∑_l ⌊w_l / D⌋`. -/
theorem ydeg_le_of_slot (D : ℕ) (hD : 1 ≤ D) (F : PRing h) (w : Fin h → ℕ)
    (hhom : MvPolynomial.IsWeightedHomogeneous (slotWt D) F w) :
    ∀ m ∈ F.support, ydeg m ≤ ∑ l, w l / D := by
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  have hw := hhom hm
  refine Finset.sum_le_sum fun l _ => ?_
  have hl := congrFun hw l
  rw [weight_slotWt] at hl
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)

/-- Per-slot-weight form of `(⋆)`: all `F_u` slot-homogeneous of slot weight `w`, nonzero, with
monomials of `y`-degree `≥ p_u`; `q_w = ∑_l ⌊w_l / D⌋`. -/
theorem shift_bound_slot (D : ℕ) (hD : 1 ≤ D) {U : Type*} (s : Finset U) (hs : s.Nonempty)
    (α : U → ℚ) (hα : Set.InjOn α s) (F : U → PRing h) (w : Fin h → ℕ)
    (hF : ∀ u ∈ s, F u ≠ 0)
    (hhom : ∀ u ∈ s, MvPolynomial.IsWeightedHomogeneous (slotWt D) (F u) w)
    (p : U → ℕ) (hp : ∀ u ∈ s, ∀ m ∈ (F u).support, p u ≤ ydeg m) :
    ((∑ u ∈ s, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (F u)) = 0 →
        ((∑ l, w l / D : ℕ) : ℤ) + 1 - ∑ u ∈ s, (((∑ l, w l / D : ℕ) : ℤ) - p u + 1) ≤ -1) ∧
    ((∑ u ∈ s, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (F u)) ≠ 0 →
        ∃ m ∈ (∑ u ∈ s, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (F u)).support,
          ((∑ l, w l / D : ℕ) : ℤ) + 1 - ∑ u ∈ s, (((∑ l, w l / D : ℕ) : ℤ) - p u + 1) ≤
            (ydeg m : ℤ)) := by
  let qv : Fin h → ℕ := fun l => w l / D
  let P : U → MvPolynomial (Fin h) ℚ := fun u => dehom h (F u)
  have hP0 : ∀ u ∈ s, P u ≠ 0 := fun u hu h0 =>
    hF u hu ((dehom_eq_zero_iff_of_slotHom (hhom u hu)).mp h0)
  have hbox : ∀ u ∈ s, ∀ k ∈ (P u).support, ∀ l, k l ≤ qv l := by
    intro u hu k hk l
    obtain ⟨m, hm, rfl⟩ := exists_of_mem_support_dehom hk
    rw [yPart_apply]
    have hw := hhom u hu (MvPolynomial.mem_support_iff.mp hm)
    have hl := congrFun hw l
    rw [weight_slotWt] at hl
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hp' : ∀ u ∈ s, ∀ k ∈ (P u).support, p u ≤ k.degree := by
    intro u hu k hk
    obtain ⟨m, hm, rfl⟩ := exists_of_mem_support_dehom hk
    rw [yPart_degree]
    exact hp u hu m hm
  have hhasse := hasse_box_bound qv s hs α hα P p hP0 hbox hp'
  set Z := ∑ u ∈ s, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (F u)
  have hZhom : MvPolynomial.IsWeightedHomogeneous (slotWt D) Z w :=
    isWeightedHomogeneous_sum (slotWt D) s _ w
      (fun u hu => shift_isWeightedHomogeneous_slot D (α u) (F u) w (hhom u hu))
  have hdehomZ : dehom h Z = ∑ u ∈ s, diagShift (α u) (P u) := by
    simp only [Z, map_sum, dehom_shiftHom, P]
  constructor
  · intro hZ0
    exact hhasse.1 (by rw [← hdehomZ, hZ0, map_zero])
  · intro hZne
    have hdehomZ_ne : ∑ u ∈ s, diagShift (α u) (P u) ≠ 0 := by
      rw [← hdehomZ]
      intro h0
      exact hZne ((dehom_eq_zero_iff_of_slotHom hZhom).mp h0)
    have hdeg := hhasse.2 hdehomZ_ne
    rw [← hdehomZ] at hdeg
    have hsupp_ne : (dehom h Z).support.Nonempty := by
      rw [MvPolynomial.support_nonempty]
      rwa [hdehomZ]
    have hsup : ∃ k ∈ (dehom h Z).support, k.degree = (dehom h Z).totalDegree := by
      obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup (dehom h Z).support hsupp_ne
        (fun k => k.sum fun _ e => e)
      refine ⟨k, hk, ?_⟩
      change k.sum (fun _ e => e) = (dehom h Z).totalDegree
      rw [MvPolynomial.totalDegree, hmax]
    obtain ⟨k, hk, hkd⟩ := hsup
    obtain ⟨m, hm, rfl⟩ := exists_of_mem_support_dehom hk
    refine ⟨m, hm, ?_⟩
    rw [← yPart_degree, hkd]
    exact hdeg

/-- Aggregated form of `(⋆)`: all `F_u` nonzero and `D`-weighted homogeneous of weight `W`, with
monomials of `y`-degree `≥ p_u`; `q = ⌊W / D⌋`. -/
theorem shift_bound (D : ℕ) (hD : 1 ≤ D) {U : Type*} (s : Finset U) (hs : s.Nonempty)
    (α : U → ℚ) (hα : Set.InjOn α s) (F : U → PRing h) (W : ℕ)
    (hF : ∀ u ∈ s, F u ≠ 0)
    (hhom : ∀ u ∈ s, MvPolynomial.IsWeightedHomogeneous (wD D) (F u) W)
    (p : U → ℕ) (hp : ∀ u ∈ s, ∀ m ∈ (F u).support, p u ≤ ydeg m) :
    ((∑ u ∈ s, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (F u)) = 0 →
        ((W / D : ℕ) : ℤ) + 1 - ∑ u ∈ s, (((W / D : ℕ) : ℤ) - p u + 1) ≤ -1) ∧
    ((∑ u ∈ s, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (F u)) ≠ 0 →
        ∃ m ∈ (∑ u ∈ s, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (F u)).support,
          ((W / D : ℕ) : ℤ) + 1 - ∑ u ∈ s, (((W / D : ℕ) : ℤ) - p u + 1) ≤ (ydeg m : ℤ)) := by
  classical
  set Z := ∑ u ∈ s, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (F u)
  have hpu_le : ∀ u ∈ s, p u ≤ W / D := by
    intro u hu
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (hF u hu)
    have h1 : p u ≤ ydeg m := hp u hu m hm
    have hw : Finsupp.weight (wD D) m = W := hhom u hu (MvPolynomial.mem_support_iff.mp hm)
    rw [weight_wD] at hw
    have h2 : ydeg m ≤ W / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  have hcomp_bound : ∀ w : Fin h → ℕ,
      let Fw : U → PRing h := fun u => MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u)
      let sw : Finset U := s.filter (fun u => Fw u ≠ 0)
      sw.Nonempty →
        ((∑ l, w l) = W) ∧
        (((W / D : ℕ) : ℤ) + 1 - ∑ u ∈ s, (((W / D : ℕ) : ℤ) - p u + 1) ≤
          ((∑ l, w l / D : ℕ) : ℤ) + 1 - ∑ u ∈ sw, (((∑ l, w l / D : ℕ) : ℤ) - p u + 1)) := by
    intro w Fw sw hsw
    have hsum_w : ∑ l, w l = W := by
      obtain ⟨u, hu⟩ := hsw
      have hu_s : u ∈ s := (Finset.mem_filter.mp hu).1
      have hne : Fw u ≠ 0 := (Finset.mem_filter.mp hu).2
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_weightedHomogeneousComponent] at hm
      split_ifs at hm with hmw
      · have hW : Finsupp.weight (wD D) m = W := hhom u hu_s hm
        rw [← hmw]
        simp_rw [weight_slotWt]
        rw [weight_wD] at hW
        calc ∑ l : Fin h, (D * m (l, 0) + m (l, 1))
            = ∑ l : Fin h, D * m (l, 0) + ∑ l : Fin h, m (l, 1) := Finset.sum_add_distrib
          _ = D * ∑ l : Fin h, m (l, 0) + ∑ l : Fin h, m (l, 1) := by rw [← Finset.mul_sum]
          _ = D * ydeg m + tdeg m := rfl
          _ = W := hW
      · exact absurd rfl hm
    refine ⟨hsum_w, ?_⟩
    have hqw_nat : ∑ l, w l / D ≤ W / D := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      calc (∑ l, w l / D) * D = ∑ l, (w l / D) * D := Finset.sum_mul _ _ _
        _ ≤ ∑ l, w l := Finset.sum_le_sum fun l _ => Nat.div_mul_le_self (w l) D
        _ = W := hsum_w
    set q : ℤ := ((W / D : ℕ) : ℤ)
    set qw : ℤ := ((∑ l, w l / D : ℕ) : ℤ)
    have hqw : qw ≤ q := Int.ofNat_le.mpr hqw_nat
    have hsub : ∑ u ∈ sw, (q - p u + 1) ≤ ∑ u ∈ s, (q - p u + 1) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => ?_
      have : (p u : ℤ) ≤ q := Int.ofNat_le.mpr (hpu_le u hu)
      omega
    have hdiff : ∑ u ∈ sw, (qw - p u + 1) - ∑ u ∈ sw, (q - p u + 1) =
        (sw.card : ℤ) * (qw - q) := by
      rw [← Finset.sum_sub_distrib]
      have : ∀ u ∈ sw, (qw - p u + 1) - (q - p u + 1) = qw - q := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hcard : (1 : ℤ) ≤ (sw.card : ℤ) := Int.ofNat_le.mpr hsw.card_pos
    nlinarith
  have hZw_eq : ∀ w : Fin h → ℕ,
      let Fw : U → PRing h := fun u => MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u)
      let sw : Finset U := s.filter (fun u => Fw u ≠ 0)
      MvPolynomial.weightedHomogeneousComponent (slotWt D) w Z =
        ∑ u ∈ sw, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (Fw u) := by
    intro w Fw sw
    simp only [Z, map_sum, shiftHom_slotComponent]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hne
    · rfl
    · push Not at hne
      simp [Fw, hne]
  have hslot_call : ∀ (w : Fin h → ℕ)
      (hsw : (s.filter (fun u => MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u) ≠ 0)).Nonempty),
      let Fw : U → PRing h := fun u => MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u)
      let sw : Finset U := s.filter (fun u => Fw u ≠ 0)
      ((∑ u ∈ sw, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (Fw u)) = 0 →
          ((∑ l, w l / D : ℕ) : ℤ) + 1 - ∑ u ∈ sw, (((∑ l, w l / D : ℕ) : ℤ) - p u + 1) ≤ -1) ∧
      ((∑ u ∈ sw, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (Fw u)) ≠ 0 →
          ∃ m ∈ (∑ u ∈ sw, shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D) (Fw u)).support,
            ((∑ l, w l / D : ℕ) : ℤ) + 1 - ∑ u ∈ sw, (((∑ l, w l / D : ℕ) : ℤ) - p u + 1) ≤
              (ydeg m : ℤ)) := by
    intro w hsw Fw sw
    refine shift_bound_slot D hD sw hsw α
      (hα.mono (Finset.filter_subset _ _)) Fw w
      (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun u _ => MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous w (F u))
      p ?_
    intro u hu m hm
    have hu_s : u ∈ s := (Finset.mem_filter.mp hu).1
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with hmw
    · exact hp u hu_s m (MvPolynomial.mem_support_iff.mpr hm)
    · exact absurd rfl hm
  constructor
  · intro hZ0
    obtain ⟨u₀, hu₀⟩ := hs
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr (hF u₀ hu₀)
    let w := Finsupp.weight (slotWt D) m₀
    have hm₀_comp : m₀ ∈ (MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u₀)).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left rfl]
      exact MvPolynomial.mem_support_iff.mp hm₀
    have hsw : (s.filter (fun u => MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u) ≠ 0)).Nonempty :=
      ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, fun h0 => by simp [h0] at hm₀_comp⟩⟩
    have hZw0 : ∑ u ∈ s.filter (fun u => MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u) ≠ 0),
        shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D)
          (MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u)) = 0 := by
      rw [← hZw_eq w, hZ0, map_zero]
    exact le_trans (hcomp_bound w hsw).2 ((hslot_call w hsw).1 hZw0)
  · intro hZne
    obtain ⟨m₁, hm₁⟩ := MvPolynomial.support_nonempty.mpr hZne
    let w := Finsupp.weight (slotWt D) m₁
    have hm₁_comp : m₁ ∈ (MvPolynomial.weightedHomogeneousComponent (slotWt D) w Z).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left rfl]
      exact MvPolynomial.mem_support_iff.mp hm₁
    have hZw_ne : ∑ u ∈ s.filter (fun u => MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u) ≠ 0),
        shiftHom h (Polynomial.C (α u) * Polynomial.X ^ D)
          (MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u)) ≠ 0 := by
      rw [← hZw_eq w]
      intro h0
      simp [h0] at hm₁_comp
    have hsw : (s.filter (fun u => MvPolynomial.weightedHomogeneousComponent (slotWt D) w (F u) ≠ 0)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hZw_ne
      exact hZw_ne rfl
    obtain ⟨m, hm, hdeg⟩ := (hslot_call w hsw).2 hZw_ne
    have hm_Z : m ∈ Z.support := by
      rw [← hZw_eq w, MvPolynomial.mem_support_iff, MvPolynomial.coeff_weightedHomogeneousComponent] at hm
      split_ifs at hm with hmw
      · exact MvPolynomial.mem_support_iff.mpr hm
      · exact absurd rfl hm
    exact ⟨m, hm_Z, le_trans (hcomp_bound w hsw).2 hdeg⟩

end PolyProgComplexityLengthFive

end
