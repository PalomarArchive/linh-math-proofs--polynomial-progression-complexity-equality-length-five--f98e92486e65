module

public import Basic

@[expose] public section

/-!
# WeightLemmas: translations and weighted degrees in the polarized ring (Section 3 bookkeeping)

Elementary facts used by the ultrametric peeling of Theorem 1.1:

* translation invariance `S_C(b + β) = S_C(b)(y + β^{⊗})` (`polSum_add_const`);
* the `d`-weight bound for a cluster sum with `deg b_j ≤ d` (`polSum_weight_le`);
* the shift `y ↦ y + β` with `β = a t^D + (lower)` preserves `D`-weights from above and acts on
  the top component by `y ↦ y + a t^D` (`shift_component`);
* the "upgrade" from scale `d` to any larger scale `D` (`ydeg_upgrade`, the passage
  `(ii) ⇒ (ii*)` in the proof of Theorem 1.1(1)).
-/

namespace PolyProgComplexityLengthFive

open Polynomial

variable {h : ℕ}

/-! ## Translations -/

theorem shiftHom_X_left (β : ℚ[X]) (l : Fin h) :
    shiftHom h β (MvPolynomial.X (l, 0)) =
      MvPolynomial.X (l, 0) + Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) β := by
  simp [shiftHom, MvPolynomial.aeval_X]

theorem shiftHom_X_right (β : ℚ[X]) (l : Fin h) :
    shiftHom h β (MvPolynomial.X (l, 1)) = MvPolynomial.X (l, 1) := by
  simp [shiftHom, MvPolynomial.aeval_X]

private theorem shiftHom_aeval_t (β γ : ℚ[X]) (l : Fin h) :
    shiftHom h β (Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) γ) =
      Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) γ := by
  rw [← Polynomial.aeval_algHom_apply, shiftHom_X_right]

theorem shiftHom_zero : shiftHom h 0 = AlgHom.id ℚ (PRing h) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨l, i⟩
  fin_cases i
  · simp [shiftHom_X_left]
  · simp [shiftHom_X_right]

theorem shiftHom_comp (β γ : ℚ[X]) :
    (shiftHom h β).comp (shiftHom h γ) = shiftHom h (β + γ) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨l, i⟩
  fin_cases i
  · change shiftHom h β (shiftHom h γ (MvPolynomial.X (l, 0))) =
      shiftHom h (β + γ) (MvPolynomial.X (l, 0))
    rw [shiftHom_X_left, map_add, shiftHom_X_left, shiftHom_aeval_t,
      shiftHom_X_left, map_add, add_assoc, add_comm (Polynomial.aeval _ β)]
  · change shiftHom h β (shiftHom h γ (MvPolynomial.X (l, 1))) =
      shiftHom h (β + γ) (MvPolynomial.X (l, 1))
    rw [shiftHom_X_right, shiftHom_X_right, shiftHom_X_right]

theorem shiftHom_injective (β : ℚ[X]) : Function.Injective (shiftHom h β) := by
  intro p q hpq
  have h1 := congrArg (shiftHom h (-β)) hpq
  have hcomp : ∀ x : PRing h, shiftHom h (-β) (shiftHom h β x) = x := by
    intro x
    have := AlgHom.congr_fun (shiftHom_comp (h := h) (-β) β) x
    simp [shiftHom_zero] at this
    exact this
  rwa [hcomp, hcomp] at h1

private theorem shiftHom_pc {ι : Type*} (b : ι → ℚ[X]) (β : ℚ[X]) (j : ι) (l : Fin h) :
    shiftHom h β (pc b h j l) = pc (fun i => b i + β) h j l := by
  unfold pc
  rw [map_add, shiftHom_X_left, shiftHom_aeval_t, map_add, add_assoc,
    add_comm (Polynomial.aeval _ β)]

private theorem shiftHom_aeval_pc {ι : Type*} (b : ι → ℚ[X]) (β : ℚ[X]) (j : ι)
    (R : MvPolynomial (Fin h) ℚ) :
    shiftHom h β (MvPolynomial.aeval (pc b h j) R) =
      MvPolynomial.aeval (pc (fun i => b i + β) h j) R := by
  have hhom : (shiftHom h β).comp (MvPolynomial.aeval (pc b h j)) =
      MvPolynomial.aeval (pc (fun i => b i + β) h j) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp [MvPolynomial.aeval_X, shiftHom_pc]
  exact AlgHom.congr_fun hhom R

/-- Translation invariance of cluster sums: `S_C(b + β) = S_C(b)(y + β^{⊗})`. -/
theorem polSum_add_const {ι : Type*} (C : Finset ι) (b : ι → ℚ[X]) (β : ℚ[X])
    (R : ι → MvPolynomial (Fin h) ℚ) :
    polSum C (fun j => b j + β) h R = shiftHom h β (polSum C b h R) := by
  unfold polSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (shiftHom_aeval_pc b β j (R j)).symm

/-- A cluster sum is the sum of the shifted embeddings `R_j(y + b_j^{⊗})`. -/
theorem polSum_eq_sum_shift {ι : Type*} (C : Finset ι) (b : ι → ℚ[X])
    (R : ι → MvPolynomial (Fin h) ℚ) :
    polSum C b h R = ∑ j ∈ C, shiftHom h (b j) (embedY h (R j)) := by
  unfold polSum
  refine Finset.sum_congr rfl fun j _ => ?_
  have hhom : (shiftHom h (b j)).comp (embedY h) = MvPolynomial.aeval (pc b h j) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp [embedY, pc, MvPolynomial.aeval_X, shiftHom_X_left]
  exact (AlgHom.congr_fun hhom (R j)).symm

/-- A cluster sum with all shifts zero is the plain sum of the `R_j(y)`. -/
theorem polSum_zero_shift {ι : Type*} (C : Finset ι) (R : ι → MvPolynomial (Fin h) ℚ) :
    polSum C (fun _ => 0) h R = ∑ j ∈ C, embedY h (R j) := by
  rw [polSum_eq_sum_shift]
  simp [shiftHom_zero]

/-! ## Weights -/

theorem weight_wD (D : ℕ) (m : Fin h × Fin 2 →₀ ℕ) :
    Finsupp.weight (wD D) m = D * ydeg m + tdeg m := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, wD, smul_eq_mul, ydeg, tdeg, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [mul_comm]

theorem weight_slotWt (D : ℕ) (m : Fin h × Fin 2 →₀ ℕ) (l : Fin h) :
    Finsupp.weight (slotWt D) m l = D * m (l, 0) + m (l, 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, slotWt, Pi.smul_apply,
    smul_eq_mul, Fin.isValue, ↓reduceIte, one_ne_zero, Pi.single_apply, mul_ite, mul_zero, mul_one]
  simp [Finset.sum_add_distrib, mul_comm]

private theorem embedY_eq_rename :
    embedY h = MvPolynomial.rename (fun l : Fin h => (l, (0 : Fin 2))) := by
  apply MvPolynomial.algHom_ext
  intro l
  simp [embedY, MvPolynomial.aeval_X, MvPolynomial.rename_X]

private theorem mapDomain_embed_injective :
    Function.Injective (Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) :
      (Fin h →₀ ℕ) → (Fin h × Fin 2 →₀ ℕ)) :=
  Finsupp.mapDomain_injective fun _ _ h => (Prod.mk.inj h).1

/-- Every monomial of `embedY F` has `y`-degree equal to its degree and no `t`. -/
theorem embedY_support {F : MvPolynomial (Fin h) ℚ} (m : Fin h × Fin 2 →₀ ℕ)
    (hm : m ∈ (embedY h F).support) :
    tdeg m = 0 ∧ ∃ k ∈ F.support, ydeg m = k.degree ∧ ∀ l, m (l, 0) = k l := by
  rw [embedY_eq_rename] at hm
  have hmem : m ∈ F.support.image (Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2)))) := by
    have hinj : Function.Injective (fun l : Fin h => (l, (0 : Fin 2))) :=
      fun _ _ h => (Prod.mk.inj h).1
    rwa [← MvPolynomial.support_rename_of_injective hinj]
  rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
  have hl0 : ∀ l : Fin h, Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k (l, 0) = k l := by
    intro l
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [Finsupp.single_apply]
  have hl1 : ∀ l : Fin h, Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k (l, 1) = 0 := by
    intro l
    exact Finsupp.mapDomain_of_notMem_range k (l, 1) (by rintro ⟨_, h⟩; simp at h)
  refine ⟨?_, k, hk, ?_, hl0⟩
  · simp [tdeg, hl1]
  · simp [ydeg, hl0, Finsupp.degree_eq_sum]

private lemma wt_le_iff {σ : Type*} {w : σ → ℕ} {F : MvPolynomial σ ℚ} {W : ℕ} :
    (∀ m ∈ F.support, Finsupp.weight w m ≤ W) ↔ MvPolynomial.weightedTotalDegree w F ≤ W := by
  rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]

private lemma wt_add_le {σ : Type*} [DecidableEq σ] {w : σ → ℕ} {p q : MvPolynomial σ ℚ} {W : ℕ}
    (hp : ∀ m ∈ p.support, Finsupp.weight w m ≤ W)
    (hq : ∀ m ∈ q.support, Finsupp.weight w m ≤ W) :
    ∀ m ∈ (p + q).support, Finsupp.weight w m ≤ W := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

private lemma wt_mul_le {σ : Type*} [DecidableEq σ] {w : σ → ℕ} {p q : MvPolynomial σ ℚ} {Wp Wq : ℕ}
    (hp : ∀ m ∈ p.support, Finsupp.weight w m ≤ Wp)
    (hq : ∀ m ∈ q.support, Finsupp.weight w m ≤ Wq) :
    ∀ m ∈ (p * q).support, Finsupp.weight w m ≤ Wp + Wq := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

private lemma wt_pow_le {σ : Type*} [DecidableEq σ] {w : σ → ℕ} {p : MvPolynomial σ ℚ} {Wp : ℕ}
    (hp : ∀ m ∈ p.support, Finsupp.weight w m ≤ Wp) (n : ℕ) :
    ∀ m ∈ (p ^ n).support, Finsupp.weight w m ≤ n * Wp := by
  induction n with
  | zero =>
    intro m hm
    have : m = 0 := by
      rw [pow_zero, MvPolynomial.support_one] at hm
      exact Finset.mem_singleton.mp hm
    simp [this]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact wt_mul_le ih hp

private lemma mem_support_C_eq {σ : Type*} [DecidableEq σ] {c : ℚ} {m : σ →₀ ℕ}
    (hm : m ∈ (MvPolynomial.C c : MvPolynomial σ ℚ).support) : m = 0 := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · exact h.symm
  · exact (hm rfl).elim

private lemma wt_C_le {σ : Type*} [DecidableEq σ] {w : σ → ℕ} (c : ℚ) (W : ℕ) :
    ∀ m ∈ (MvPolynomial.C c : MvPolynomial σ ℚ).support, Finsupp.weight w m ≤ W := by
  intro m hm
  simp [mem_support_C_eq hm]

private lemma wt_X_le {σ : Type*} [DecidableEq σ] {w : σ → ℕ} (s : σ) :
    ∀ m ∈ (MvPolynomial.X s : MvPolynomial σ ℚ).support, Finsupp.weight w m ≤ w s := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with h
  · simp [← h, Finsupp.weight_apply]
  · exact (hm rfl).elim

private lemma wt_aeval_poly_X_le {w : Fin h × Fin 2 → ℕ} (l : Fin h) (p : ℚ[X]) (d : ℕ)
    (hwt : w (l, 1) = 1) (hp : p.natDegree ≤ d) :
    ∀ m ∈ (Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) p).support,
      Finsupp.weight w m ≤ d := by
  rw [Polynomial.as_sum_range_C_mul_X_pow p, map_sum]
  intro m hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨k, hk, hmk⟩
  have hkd : k ≤ d := Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at hmk
  have := wt_mul_le (wt_C_le (p.coeff k) 0)
    (wt_pow_le (wt_X_le (w := w) (l, 1)) k) m hmk
  simpa [hwt] using le_trans this (by simpa [hwt] using hkd)

private lemma wt_aeval_le {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] {w₁ : σ → ℕ} {w₂ : τ → ℕ}
    {φ : σ → MvPolynomial τ ℚ}
    (hφ : ∀ s, ∀ m ∈ (φ s).support, Finsupp.weight w₂ m ≤ w₁ s)
    (F : MvPolynomial σ ℚ) (W : ℕ)
    (hF : ∀ m ∈ F.support, Finsupp.weight w₁ m ≤ W) :
    ∀ m ∈ (MvPolynomial.aeval φ F).support, Finsupp.weight w₂ m ≤ W := by
  rw [F.as_sum, map_sum]
  intro m hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨k, hk, hmk⟩
  have hkW : Finsupp.weight w₁ k ≤ W := hF k hk
  rw [MvPolynomial.aeval_monomial] at hmk
  have hprod : ∀ (s : Finset σ),
      ∀ m' ∈ (∏ i ∈ s, φ i ^ k i).support, Finsupp.weight w₂ m' ≤ ∑ i ∈ s, k i * w₁ i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro m' hm'
      simp only [Finset.prod_empty, Finset.sum_empty] at hm' ⊢
      rw [MvPolynomial.support_one] at hm'
      simp [Finset.mem_singleton.mp hm']
    | @insert a s ha ih =>
      intro m' hm'
      rw [Finset.prod_insert ha] at hm'
      rw [Finset.sum_insert ha]
      exact wt_mul_le (wt_pow_le (hφ a) (k a)) ih m' hm'
  have h1 := wt_mul_le (wt_C_le (F.coeff k) 0) (hprod k.support) m hmk
  simp only [zero_add] at h1
  refine le_trans h1 ?_
  calc ∑ i ∈ k.support, k i * w₁ i
      = Finsupp.weight w₁ k := by rw [Finsupp.weight_apply, Finsupp.sum]; simp [smul_eq_mul]
    _ ≤ W := hkW

/-- The `d`-weight bound for cluster sums: if `deg b_j ≤ d` and `deg_tot R_j ≤ M` on `C`, every
monomial of `S_C` has `d`-weight `≤ d·M` and `y`-degree `≤ M`. -/
theorem polSum_weight_le {ι : Type*} (C : Finset ι) (b : ι → ℚ[X])
    (R : ι → MvPolynomial (Fin h) ℚ) (d M : ℕ) (hb : ∀ j ∈ C, (b j).natDegree ≤ d)
    (hR : ∀ j ∈ C, (R j).totalDegree ≤ M) :
    ∀ m ∈ (polSum C b h R).support, Finsupp.weight (wD d) m ≤ d * M ∧ ydeg m ≤ M := by
  intro m hm
  unfold polSum at hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨j, hj, hmj⟩
  constructor
  · refine wt_aeval_le (w₁ := fun _ => d) (w₂ := wD d) (φ := pc b h j) ?_ (R j) (d * M) ?_ m hmj
    · intro l m' hm'
      exact wt_add_le (by simpa [wD] using wt_X_le (w := wD d) (l, 0))
        (wt_aeval_poly_X_le l (b j) d (by simp [wD]) (hb j hj)) m' hm'
    · intro k hk
      calc Finsupp.weight (fun _ : Fin h => d) k
          = d * k.degree := by
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
                Finsupp.degree_eq_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_comm]
        _ ≤ d * (R j).totalDegree :=
              Nat.mul_le_mul_left d (MvPolynomial.le_totalDegree hk)
        _ ≤ d * M := Nat.mul_le_mul_left d (hR j hj)
  · let wy : Fin h × Fin 2 → ℕ := fun v => if v.2 = 0 then 1 else 0
    have hy : ∀ s : Fin h × Fin 2 →₀ ℕ, Finsupp.weight wy s = ydeg s := by
      intro s
      classical
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
      simp [wy, ydeg]
    rw [← hy m]
    refine wt_aeval_le (w₁ := fun _ => 1) (w₂ := wy) (φ := pc b h j) ?_ (R j) M ?_ m hmj
    · intro l m' hm'
      refine wt_add_le (by simpa [wy] using wt_X_le (w := wy) (l, 0)) ?_ m' hm'
      intro m'' hm''
      have : ∀ (p : ℚ[X]), ∀ x ∈ (Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) p).support,
          Finsupp.weight wy x ≤ 0 := by
        intro p
        rw [Polynomial.as_sum_range_C_mul_X_pow p, map_sum]
        intro x hx
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hx) with ⟨k, _, hxk⟩
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at hxk
        simpa [wy] using wt_mul_le (wt_C_le (p.coeff k) 0)
          (wt_pow_le (wt_X_le (w := wy) (l, 1)) k) x hxk
      exact le_trans (this (b j) m'' hm'') (Nat.zero_le 1)
    · intro k hk
      calc Finsupp.weight (fun _ : Fin h => 1) k
          = k.degree := by
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
                Finsupp.degree_eq_sum]
              simp
        _ ≤ (R j).totalDegree := MvPolynomial.le_totalDegree hk
        _ ≤ M := hR j hj

/-- Shifts by `β` with `deg β ≤ D` do not raise `D`-weights. -/
theorem shift_weight_le (D : ℕ) (β : ℚ[X]) (hβ : β.natDegree ≤ D) (F : PRing h) (W : ℕ)
    (hF : ∀ m ∈ F.support, Finsupp.weight (wD D) m ≤ W) :
    ∀ m ∈ (shiftHom h β F).support, Finsupp.weight (wD D) m ≤ W := by
  refine wt_aeval_le ?_ F W hF
  rintro ⟨l, i⟩ m hm
  fin_cases i
  · exact wt_add_le (by simpa [wD] using wt_X_le (w := wD D) (l, 0))
      (wt_aeval_poly_X_le l β D (by simp [wD]) hβ) m hm
  · exact wt_X_le (w := wD D) (l, 1) m hm

private lemma isWeightedHomogeneous_aeval {σ τ M : Type*} [AddCommMonoid M]
    {w₁ : σ → M} {w₂ : τ → M} {φ : σ → MvPolynomial τ ℚ}
    (hφ : ∀ s, MvPolynomial.IsWeightedHomogeneous w₂ (φ s) (w₁ s))
    {F : MvPolynomial σ ℚ} {W : M}
    (hF : MvPolynomial.IsWeightedHomogeneous w₁ F W) :
    MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.aeval φ F) W := by
  classical
  rw [F.as_sum, map_sum]
  have hsum : ∀ (s : Finset (σ →₀ ℕ)),
      (∀ k ∈ s, k ∈ F.support) →
      MvPolynomial.IsWeightedHomogeneous w₂
        (∑ k ∈ s, MvPolynomial.aeval φ (MvPolynomial.monomial k (F.coeff k))) W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp [MvPolynomial.isWeightedHomogeneous_zero]
    | @insert k s hk ih =>
      intro hsub
      rw [Finset.sum_insert hk]
      refine MvPolynomial.IsWeightedHomogeneous.add ?_
        (ih fun k' hk' => hsub k' (Finset.mem_insert_of_mem hk'))
      have hkW : Finsupp.weight w₁ k = W :=
        hF (MvPolynomial.mem_support_iff.mp (hsub k (Finset.mem_insert_self k s)))
      rw [MvPolynomial.aeval_monomial, ← hkW]
      have hprod : MvPolynomial.IsWeightedHomogeneous w₂ (∏ i ∈ k.support, φ i ^ k i)
          (∑ i ∈ k.support, k i • w₁ i) := by
        induction k.support using Finset.induction_on with
        | empty =>
          simp [MvPolynomial.isWeightedHomogeneous_one]
        | @insert a t ha iht =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          exact MvPolynomial.IsWeightedHomogeneous.mul (hφ a |>.pow (k a)) iht
      have : ∑ i ∈ k.support, k i • w₁ i = Finsupp.weight w₁ k := rfl
      rw [← this]
      have hc0 : MvPolynomial.IsWeightedHomogeneous w₂
          (algebraMap ℚ (MvPolynomial τ ℚ) (F.coeff k)) 0 := by
        intro m hm
        have hm0 : m = 0 := by
          rw [MvPolynomial.algebraMap_eq] at hm
          exact mem_support_C_eq (MvPolynomial.mem_support_iff.mpr hm)
        simp [hm0]
      simpa [zero_add, Finsupp.prod] using hc0.mul hprod
  exact hsum F.support fun _ hk => hk

/-- `y ↦ y + a t^D` preserves `D`-weighted homogeneity. -/
theorem shift_isWeightedHomogeneous (D : ℕ) (a : ℚ) (F : PRing h) (W : ℕ)
    (hF : MvPolynomial.IsWeightedHomogeneous (wD D) F W) :
    MvPolynomial.IsWeightedHomogeneous (wD D)
      (shiftHom h (Polynomial.C a * Polynomial.X ^ D) F) W := by
  refine isWeightedHomogeneous_aeval ?_ hF
  rintro ⟨l, i⟩
  fin_cases i
  · change MvPolynomial.IsWeightedHomogeneous (wD D)
      (MvPolynomial.X (l, 0) +
        Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) (Polynomial.C a * Polynomial.X ^ D)) D
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · simpa [wD] using MvPolynomial.isWeightedHomogeneous_X ℚ (wD D) (l, 0)
    · have hc0 : MvPolynomial.IsWeightedHomogeneous (wD D)
          (algebraMap ℚ (PRing h) a) 0 := by
        intro m hm
        rw [MvPolynomial.algebraMap_eq] at hm
        simp [mem_support_C_eq (MvPolynomial.mem_support_iff.mpr hm)]
      have hxd : MvPolynomial.IsWeightedHomogeneous (wD D) ((MvPolynomial.X (l, 1) : PRing h) ^ D) D := by
        simpa [wD] using (MvPolynomial.isWeightedHomogeneous_X ℚ (wD D) (l, 1)).pow D
      simpa [zero_add] using hc0.mul hxd
  · change MvPolynomial.IsWeightedHomogeneous (wD D) (MvPolynomial.X (l, 1)) 1
    simpa [wD] using MvPolynomial.isWeightedHomogeneous_X ℚ (wD D) (l, 1)

/-- `y ↦ y + a t^D` preserves per-slot `D`-weighted homogeneity. -/
theorem shift_isWeightedHomogeneous_slot (D : ℕ) (a : ℚ) (F : PRing h) (w : Fin h → ℕ)
    (hF : MvPolynomial.IsWeightedHomogeneous (slotWt D) F w) :
    MvPolynomial.IsWeightedHomogeneous (slotWt D)
      (shiftHom h (Polynomial.C a * Polynomial.X ^ D) F) w := by
  refine isWeightedHomogeneous_aeval ?_ hF
  rintro ⟨l, i⟩
  fin_cases i
  · change MvPolynomial.IsWeightedHomogeneous (slotWt D)
      (MvPolynomial.X (l, 0) +
        Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) (Polynomial.C a * Polynomial.X ^ D))
      (Pi.single l D)
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · simpa [slotWt] using MvPolynomial.isWeightedHomogeneous_X ℚ (slotWt D) (l, 0)
    · have hc0 : MvPolynomial.IsWeightedHomogeneous (slotWt D)
          (algebraMap ℚ (PRing h) a) 0 := by
        intro m hm
        rw [MvPolynomial.algebraMap_eq] at hm
        simp [mem_support_C_eq (MvPolynomial.mem_support_iff.mpr hm)]
      have hxd : MvPolynomial.IsWeightedHomogeneous (slotWt D)
          ((MvPolynomial.X (l, 1) : PRing h) ^ D) (Pi.single l D) := by
        have hx := (MvPolynomial.isWeightedHomogeneous_X ℚ (slotWt D) (l, 1)).pow D
        convert hx using 1
        ext j
        simp [slotWt, Pi.single_apply]
      simpa [zero_add] using hc0.mul hxd
  · change MvPolynomial.IsWeightedHomogeneous (slotWt D) (MvPolynomial.X (l, 1)) (Pi.single l 1)
    simpa [slotWt] using MvPolynomial.isWeightedHomogeneous_X ℚ (slotWt D) (l, 1)

private lemma shift_lower_diff_wt_lt (D : ℕ) (_hD : 1 ≤ D) (q : ℚ[X]) (hq : q.natDegree < D)
    (p : PRing h) (W : ℕ) (hp : ∀ m ∈ p.support, Finsupp.weight (wD D) m ≤ W) :
    ∀ m ∈ (shiftHom h q p - p).support, Finsupp.weight (wD D) m < W := by
  have hgen : ∀ v : Fin h × Fin 2,
      (∀ m ∈ (shiftHom h q (MvPolynomial.X v)).support, Finsupp.weight (wD D) m ≤ wD D v) ∧
      (∀ m ∈ (shiftHom h q (MvPolynomial.X v) - MvPolynomial.X v).support,
        Finsupp.weight (wD D) m < wD D v) := by
    rintro ⟨l, i⟩
    match i with
    | 0 =>
      constructor
      · intro m hm
        rw [shiftHom_X_left] at hm
        exact wt_add_le (by simpa [wD] using wt_X_le (w := wD D) (l, 0))
          (wt_aeval_poly_X_le l q D (by simp [wD]) (le_of_lt hq)) m hm
      · intro m hm
        rw [shiftHom_X_left, add_sub_cancel_left] at hm
        have := wt_aeval_poly_X_le (w := wD D) l q q.natDegree (by simp [wD]) le_rfl m hm
        exact lt_of_le_of_lt this (show q.natDegree < wD D (l, 0) from hq)
    | 1 =>
      constructor
      · intro m hm
        rw [shiftHom_X_right] at hm
        exact wt_X_le (w := wD D) (l, 1) m hm
      · intro m hm
        simp [shiftHom_X_right] at hm
  have hmul : ∀ (f g : PRing h) (Wf Wg : ℕ),
      (∀ m ∈ f.support, Finsupp.weight (wD D) m ≤ Wf) →
      (∀ m ∈ g.support, Finsupp.weight (wD D) m ≤ Wg) →
      (∀ m ∈ (shiftHom h q f - f).support, Finsupp.weight (wD D) m < Wf) →
      (∀ m ∈ (shiftHom h q g - g).support, Finsupp.weight (wD D) m < Wg) →
      ∀ m ∈ (shiftHom h q (f * g) - f * g).support, Finsupp.weight (wD D) m < Wf + Wg := by
    intro f g Wf Wg hf hg hdf hdg m hm
    have hsplit : shiftHom h q (f * g) - f * g =
        (shiftHom h q f - f) * shiftHom h q g + f * (shiftHom h q g - g) := by
      rw [map_mul]; ring
    rw [hsplit] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1) with ⟨a, ha, b, hb, rfl⟩
      rw [map_add]
      exact Nat.add_lt_add_of_lt_of_le (hdf a ha)
        (shift_weight_le D q (le_of_lt hq) g Wg hg b hb)
    · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2) with ⟨a, ha, b, hb, rfl⟩
      rw [map_add]
      exact Nat.add_lt_add_of_le_of_lt (hf a ha) (hdg b hb)
  have hpow : ∀ (v : Fin h × Fin 2) (n : ℕ),
      ∀ m ∈ (shiftHom h q (MvPolynomial.X v ^ n) - MvPolynomial.X v ^ n).support,
        Finsupp.weight (wD D) m < n * wD D v := by
    intro v n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact hmul (MvPolynomial.X v ^ n) (MvPolynomial.X v) (n * wD D v) (wD D v)
        (wt_pow_le (wt_X_le v) n) (wt_X_le v) ih (hgen v).2
  rw [p.as_sum, map_sum, ← Finset.sum_sub_distrib]
  intro m hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨k, hk, hmk⟩
  have hkW : Finsupp.weight (wD D) k ≤ W := hp k hk
  refine lt_of_lt_of_le ?_ hkW
  have hmon : MvPolynomial.monomial k (p.coeff k) =
      MvPolynomial.C (p.coeff k) * ∏ v ∈ k.support, MvPolynomial.X v ^ k v := by
    rw [MvPolynomial.monomial_eq]
    rfl
  rw [hmon, map_mul] at hmk
  have hC : shiftHom h q (MvPolynomial.C (p.coeff k)) = MvPolynomial.C (p.coeff k) := by simp
  rw [hC, ← mul_sub] at hmk
  have hprod_wt_all : ∀ s : Finset (Fin h × Fin 2),
      ∀ m' ∈ (∏ v ∈ s, (MvPolynomial.X v : PRing h) ^ k v).support,
        Finsupp.weight (wD D) m' ≤ ∑ v ∈ s, k v * wD D v := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro m' hm'
      simp only [Finset.prod_empty, Finset.sum_empty] at hm' ⊢
      rw [MvPolynomial.support_one] at hm'
      simp [Finset.mem_singleton.mp hm']
    | @insert b t hb iht =>
      intro m' hm'
      rw [Finset.prod_insert hb] at hm'
      rw [Finset.sum_insert hb]
      exact wt_mul_le (wt_pow_le (wt_X_le b) (k b)) iht m' hm'
  have hprod : ∀ s : Finset (Fin h × Fin 2),
      ∀ m' ∈ (shiftHom h q (∏ v ∈ s, MvPolynomial.X v ^ k v) -
        ∏ v ∈ s, MvPolynomial.X v ^ k v).support,
        Finsupp.weight (wD D) m' < ∑ v ∈ s, k v * wD D v := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact hmul (MvPolynomial.X a ^ k a) (∏ v ∈ s, MvPolynomial.X v ^ k v)
        (k a * wD D a) (∑ v ∈ s, k v * wD D v)
        (wt_pow_le (wt_X_le a) (k a)) (hprod_wt_all s) (hpow a (k a)) ih
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmk) with ⟨a, ha, b, hb, rfl⟩
  have ha0 : a = 0 := mem_support_C_eq ha
  subst ha0
  simp only [zero_add]
  have hb' := hprod k.support b hb
  simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hb'

/-- The top component of a shift: if `β = a t^D + (degree < D)` and all monomials of `F` have
`D`-weight `≤ W`, then the weight-`W` component of `F(y + β)` is `(F_W)(y + a t^D)`. -/
theorem shift_component (D : ℕ) (hD : 1 ≤ D) (β : ℚ[X]) (a : ℚ)
    (hβ : (β - Polynomial.C a * Polynomial.X ^ D).natDegree < D) (F : PRing h) (W : ℕ)
    (hF : ∀ m ∈ F.support, Finsupp.weight (wD D) m ≤ W) :
    MvPolynomial.weightedHomogeneousComponent (wD D) W (shiftHom h β F) =
      shiftHom h (Polynomial.C a * Polynomial.X ^ D)
        (MvPolynomial.weightedHomogeneousComponent (wD D) W F) := by
  let q : ℚ[X] := β - Polynomial.C a * Polynomial.X ^ D
  let p0 : ℚ[X] := Polynomial.C a * Polynomial.X ^ D
  have hβ_eq : β = q + p0 := by simp [q, p0]
  have hp0_deg : p0.natDegree ≤ D := by
    refine le_trans (Polynomial.natDegree_C_mul_le a (Polynomial.X ^ D)) ?_
    simp
  let G : PRing h := shiftHom h p0 F
  have hG_wt : ∀ m ∈ G.support, Finsupp.weight (wD D) m ≤ W :=
    shift_weight_le D p0 hp0_deg F W hF
  have hshift_eq : shiftHom h β F = shiftHom h q G := by
    rw [hβ_eq, ← shiftHom_comp, AlgHom.comp_apply]
  have hdiff_zero : MvPolynomial.weightedHomogeneousComponent (wD D) W (shiftHom h q G - G) = 0 := by
    ext m
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hm
    · by_contra hne
      have hmem : m ∈ (shiftHom h q G - G).support := MvPolynomial.mem_support_iff.mpr hne
      have hlt := shift_lower_diff_wt_lt D hD q hβ G W hG_wt m hmem
      omega
    · rfl
  have hdrop : MvPolynomial.weightedHomogeneousComponent (wD D) W (shiftHom h β F) =
      MvPolynomial.weightedHomogeneousComponent (wD D) W G := by
    rw [hshift_eq]
    have : shiftHom h q G = (shiftHom h q G - G) + G := by abel
    rw [this, map_add, hdiff_zero, zero_add]
  rw [hdrop]
  -- Decompose F into weighted-homogeneous components of weight ≤ W
  have hF_decomp : F = ∑ i ∈ Finset.range (W + 1),
      MvPolynomial.weightedHomogeneousComponent (wD D) i F := by
    ext m
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases hm : m ∈ F.support
    · have hle : Finsupp.weight (wD D) m ≤ W := hF m hm
      rw [Finset.sum_eq_single (Finsupp.weight (wD D) m)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    · have hc : F.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [hc]
  change MvPolynomial.weightedHomogeneousComponent (wD D) W (shiftHom h p0 F) = _
  conv_lhs => rw [hF_decomp]
  simp only [map_sum]
  rw [Finset.sum_eq_single W]
  · have hhom := shift_isWeightedHomogeneous D a _ W
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous W F)
    ext m
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with hm
    · rfl
    · by_contra hne
      exact hm (hhom (Ne.symm hne))
  · intro i _ hi
    have hhom := shift_isWeightedHomogeneous D a _ i
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous i F)
    ext m
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hm
    · by_contra hne
      exact hi ((hhom hne).symm.trans hm)
    · rfl
  · intro hnot
    exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self W))

/-! ## Top components -/

theorem le_wt (D : ℕ) (F : PRing h) : ∀ m ∈ F.support, Finsupp.weight (wD D) m ≤ wt D F :=
  fun _ hm => MvPolynomial.le_weightedTotalDegree (wD D) hm

theorem topW_ne_zero (D : ℕ) (F : PRing h) (hF : F ≠ 0) : topW D F ≠ 0 := by
  have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF
  rcases Finset.exists_max_image F.support (Finsupp.weight (wD D)) hne with ⟨m, hm, hmax⟩
  have hwm : Finsupp.weight (wD D) m = wt D F := by
    apply le_antisymm (le_wt D F m hm)
    exact Finset.sup_le hmax
  intro hz
  have hc := congrArg (fun p : PRing h => p.coeff m) hz
  simp only [topW, MvPolynomial.coeff_weightedHomogeneousComponent, hwm, ↓reduceIte,
    AddMonoidAlgebra.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

theorem mem_support_topW (D : ℕ) (F : PRing h) (m : Fin h × Fin 2 →₀ ℕ)
    (hm : m ∈ (topW D F).support) :
    m ∈ F.support ∧ Finsupp.weight (wD D) m = wt D F ∧ (topW D F).coeff m = F.coeff m := by
  rw [MvPolynomial.mem_support_iff] at hm
  unfold topW at hm ⊢
  rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hm ⊢
  split_ifs at hm ⊢ with hw
  · exact ⟨MvPolynomial.mem_support_iff.mpr hm, hw, rfl⟩
  · exact (hm rfl).elim

theorem mem_support_topW_of (D : ℕ) (F : PRing h) (m : Fin h × Fin 2 →₀ ℕ)
    (hm : m ∈ F.support) (hw : Finsupp.weight (wD D) m = wt D F) : m ∈ (topW D F).support := by
  rw [MvPolynomial.mem_support_iff]
  simp only [topW, MvPolynomial.coeff_weightedHomogeneousComponent, hw, ↓reduceIte]
  exact MvPolynomial.mem_support_iff.mp hm

/-- If the weight-`W` component of `F` is nonzero and no monomial exceeds weight `W`, it is the
top component. -/
theorem topW_eq_component (D : ℕ) (F : PRing h) (W : ℕ)
    (hF : ∀ m ∈ F.support, Finsupp.weight (wD D) m ≤ W)
    (hne : MvPolynomial.weightedHomogeneousComponent (wD D) W F ≠ 0) :
    wt D F = W ∧ topW D F = MvPolynomial.weightedHomogeneousComponent (wD D) W F := by
  have hle : wt D F ≤ W := Finset.sup_le hF
  rcases MvPolynomial.support_nonempty.mpr hne with ⟨m, hm⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm with hw
  · have hge : W ≤ wt D F := hw ▸ le_wt D F m (MvPolynomial.mem_support_iff.mpr hm)
    have heq : wt D F = W := le_antisymm hle hge
    exact ⟨heq, by simp [topW, heq]⟩
  · exact (hm rfl).elim

private theorem weight_wD_sub (d D : ℕ) (hdD : d < D) (m : Fin h × Fin 2 →₀ ℕ) :
    Finsupp.weight (wD D) m = Finsupp.weight (wD d) m + (D - d) * ydeg m := by
  rw [weight_wD, weight_wD]
  have hadd : D = d + (D - d) := (Nat.add_sub_of_le (le_of_lt hdD)).symm
  calc D * ydeg m + tdeg m
      = (d + (D - d)) * ydeg m + tdeg m := by rw [← hadd]
    _ = d * ydeg m + tdeg m + (D - d) * ydeg m := by rw [Nat.add_mul]; omega

/-- Passage from scale `d` to any larger scale `D` (`(ii) ⇒ (ii*)`): if some top-`d` monomial
of `F` has `y`-degree `≥ k`, then every top-`D` monomial of `F` has `y`-degree `≥ k`. -/
theorem ydeg_upgrade (F : PRing h) (d D : ℕ) (hdD : d < D) (k : ℕ)
    (hk : ∃ m ∈ (topW d F).support, k ≤ ydeg m) :
    ∀ m ∈ (topW D F).support, k ≤ ydeg m := by
  rcases hk with ⟨m₀, hm₀, hkm₀⟩
  rcases mem_support_topW d F m₀ hm₀ with ⟨hm₀F, hwm₀, _⟩
  intro m hm
  rcases mem_support_topW D F m hm with ⟨hmF, hwm, _⟩
  have h1 : Finsupp.weight (wD D) m₀ ≤ Finsupp.weight (wD D) m := by
    rw [hwm]; exact le_wt D F m₀ hm₀F
  have h2 : Finsupp.weight (wD d) m ≤ Finsupp.weight (wD d) m₀ := by
    rw [hwm₀]; exact le_wt d F m hmF
  rw [weight_wD_sub d D hdD m₀, weight_wD_sub d D hdD m] at h1
  have h3 : (D - d) * ydeg m₀ ≤ (D - d) * ydeg m := by omega
  have h4 : ydeg m₀ ≤ ydeg m := Nat.le_of_mul_le_mul_left h3 (Nat.sub_pos_of_lt hdD)
  exact le_trans hkm₀ h4

/-- The dual passage (used along the spine): if some top-`D` monomial has `y`-degree `≤ k`
(`d < D`), then every top-`d` monomial has `y`-degree `≤ k`. -/
theorem ydeg_downgrade (F : PRing h) (d D : ℕ) (hdD : d < D) (k : ℕ)
    (hk : ∃ m ∈ (topW D F).support, ydeg m ≤ k) :
    ∀ m ∈ (topW d F).support, ydeg m ≤ k := by
  rcases hk with ⟨m₀, hm₀, hkm₀⟩
  rcases mem_support_topW D F m₀ hm₀ with ⟨hm₀F, hwm₀, _⟩
  intro m hm
  rcases mem_support_topW d F m hm with ⟨hmF, hwm, _⟩
  have h1 : Finsupp.weight (wD D) m ≤ Finsupp.weight (wD D) m₀ := by
    rw [hwm₀]; exact le_wt D F m hmF
  have h2 : Finsupp.weight (wD d) m₀ ≤ Finsupp.weight (wD d) m := by
    rw [hwm]; exact le_wt d F m₀ hm₀F
  rw [weight_wD_sub d D hdD m₀, weight_wD_sub d D hdD m] at h1
  have h3 : (D - d) * ydeg m ≤ (D - d) * ydeg m₀ := by omega
  have h4 : ydeg m ≤ ydeg m₀ := Nat.le_of_mul_le_mul_left h3 (Nat.sub_pos_of_lt hdD)
  exact le_trans h4 hkm₀

/-- The top part of `embedY F` at any positive scale is `embedY` of the top homogeneous part. -/
theorem topW_embedY (D : ℕ) (hD : 1 ≤ D) (F : MvPolynomial (Fin h) ℚ) :
    topW D (embedY h F) = embedY h (topPart F) ∧ wt D (embedY h F) = D * F.totalDegree := by
  have hinj : Function.Injective (fun l : Fin h => (l, (0 : Fin 2))) :=
    fun _ _ h => (Prod.mk.inj h).1
  have hwt_eq : wt D (embedY h F) = D * F.totalDegree := by
    apply le_antisymm
    · refine Finset.sup_le fun m hm => ?_
      rcases embedY_support m hm with ⟨ht, k, hk, hy, _⟩
      rw [weight_wD, ht, hy, add_zero]
      exact Nat.mul_le_mul_left D (MvPolynomial.le_totalDegree hk)
    · by_cases hF : F = 0
      · simp [hF]
      · rcases Finset.exists_max_image F.support Finsupp.degree
            (MvPolynomial.support_nonempty.mpr hF) with ⟨k, hk, hmax⟩
        have hkdeg : k.degree = F.totalDegree := by
          apply le_antisymm (MvPolynomial.le_totalDegree hk)
          exact Finset.sup_le hmax
        let m := Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k
        have hm : m ∈ (embedY h F).support := by
          rw [embedY_eq_rename, MvPolynomial.support_rename_of_injective hinj]
          exact Finset.mem_image_of_mem _ hk
        rcases embedY_support m hm with ⟨ht, k', _, hy, hl⟩
        have hkk' : k' = k := by
          ext l
          rw [← hl l]
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
          simp [Finsupp.single_apply]
        subst hkk'
        rw [← hkdeg, ← hy]
        have := le_wt D (embedY h F) m hm
        rwa [weight_wD, ht, add_zero] at this
  refine ⟨?_, hwt_eq⟩
  ext m
  rw [topW, MvPolynomial.coeff_weightedHomogeneousComponent, hwt_eq]
  rw [embedY_eq_rename, topPart]
  by_cases hm : m ∈ (MvPolynomial.rename (fun l : Fin h => (l, (0 : Fin 2))) F).support
  · have hmem : m ∈ F.support.image (Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2)))) := by
      rwa [← MvPolynomial.support_rename_of_injective hinj]
    rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
    have hl0 : ∀ l : Fin h, Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k (l, 0) = k l := by
      intro l
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp [Finsupp.single_apply]
    have hl1 : ∀ l : Fin h, Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k (l, 1) = 0 :=
      fun l => Finsupp.mapDomain_of_notMem_range k (l, 1) (by rintro ⟨_, h⟩; simp at h)
    have hwm : Finsupp.weight (wD D) (Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k) =
        D * k.degree := by
      rw [weight_wD]
      simp [tdeg, ydeg, hl0, hl1, Finsupp.degree_eq_sum]
    rw [hwm, MvPolynomial.coeff_rename_mapDomain _ hinj, MvPolynomial.coeff_rename_mapDomain _ hinj,
      MvPolynomial.coeff_homogeneousComponent]
    have hD0 : D ≠ 0 := by omega
    simp [hD0, Finsupp.degree_eq_sum]
  · have hc : (MvPolynomial.rename (fun l : Fin h => (l, (0 : Fin 2))) F).coeff m = 0 :=
      MvPolynomial.notMem_support_iff.mp hm
    rw [hc]
    simp only [ite_self]
    symm
    by_contra hne
    have hm2 : m ∈ (MvPolynomial.rename (fun l : Fin h => (l, (0 : Fin 2)))
        (MvPolynomial.homogeneousComponent F.totalDegree F)).support :=
      MvPolynomial.mem_support_iff.mpr hne
    rw [MvPolynomial.support_rename_of_injective hinj] at hm2
    rcases Finset.mem_image.mp hm2 with ⟨k, hk, rfl⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hk
    split_ifs at hk with hdeg
    · apply hm
      rw [MvPolynomial.support_rename_of_injective hinj]
      exact Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hk)
    · exact hk rfl

end PolyProgComplexityLengthFive

end
