module

public import WeightLemmas
public import Pencil

@[expose] public section

/-!
# StarPencil: full-branching pencil rigidity (Theorem 1.1(3b), Setting L)

Let `N ≥ 3`, `M = N − 2`, and let `b_j = α_j t^D + (degree < D)` with pairwise distinct `α_j`
(the root is a star: `L = 0`).  Let `∑_j R_j(y + b_j^{⊗}) = 0` with every `deg R_j ≤ M` and some
`deg R_j = M`.

* `star_lagrange`: the top-weight component `∑_j H_j(y + α_j t^D)` vanishes, so the degree-`M`
  parts satisfy `H_j = w_j H` (Lagrange weights `w_j`, `lagW_kernel`).
* `star_pencil`: downward induction on `d = D − 1, …, 1`: if `b_j = A + α_j P + r_j` with
  `deg r_j ≤ d` and `β_j = [t^d] r_j`, extracting the coefficient of
  `t_{l*}^d ∏_{l ≠ l*} y_l^{r_l − s_l} t_l^{s_l D} · y_{l*}^{r_{l*} − 1 − s_{l*}} t_{l*}^{s_{l*} D}`
  (`λ_r ≠ 0`, `r_{l*} ≥ 1`) gives `∑_j w_j β_j α_j^k = 0` for `0 ≤ k ≤ M − 1`
  (the contributions of the intermediate terms of `P` are multiples of `∑_j w_j α_j^{k+1} = 0`),
  hence `β_j = κ α_j + μ` (`lagW_affine_kernel`); absorb `κ t^d` into `P` and `μ t^d` into `A`.
  At the end `r_j` is constant, i.e. `b_j = A + α_j P + γ_j`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

section Helpers

variable {h : ℕ}

/-- Construct an exponent vector in `PRing h` with `y_l` exponent `a l` and `t_l` exponent `b l`. -/
private noncomputable def monomYT (a b : Fin h → ℕ) : Fin h × Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if v.2 = 0 then a v.1 else b v.1

private lemma monomYT_apply_zero (a b : Fin h → ℕ) (l : Fin h) :
    monomYT a b (l, 0) = a l := by
  simp [monomYT]

private lemma monomYT_apply_one (a b : Fin h → ℕ) (l : Fin h) :
    monomYT a b (l, 1) = b l := by
  simp [monomYT]

/-- `embedY` commutes with taking the `D * M` weighted-homogeneous component (`1 ≤ D`). -/
private lemma weightedHomogeneousComponent_embedY (D : ℕ) (hD : 1 ≤ D) (M : ℕ)
    (F : MvPolynomial (Fin h) ℚ) :
    MvPolynomial.weightedHomogeneousComponent (wD D) (D * M) (embedY h F) =
      embedY h (MvPolynomial.homogeneousComponent M F) := by
  have heq : embedY h = MvPolynomial.rename (fun l : Fin h => (l, (0 : Fin 2))) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp [embedY, MvPolynomial.aeval_X, MvPolynomial.rename_X]
  have hinj : Function.Injective (fun l : Fin h => (l, (0 : Fin 2))) :=
    fun _ _ hxy => (Prod.mk.inj hxy).1
  ext m
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, heq]
  by_cases hm : m ∈ (MvPolynomial.rename (fun l : Fin h => (l, (0 : Fin 2))) F).support
  · have hmem : m ∈ F.support.image (Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2)))) := by
      rwa [← MvPolynomial.support_rename_of_injective hinj]
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    have hl0 : ∀ l : Fin h, Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k (l, 0) = k l := by
      intro l
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp [Finsupp.single_apply]
    have hl1 : ∀ l : Fin h, Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k (l, 1) = 0 :=
      fun l => Finsupp.mapDomain_of_notMem_range k (l, 1) (by rintro ⟨_, h'⟩; simp at h')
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
        (MvPolynomial.homogeneousComponent M F)).support :=
      MvPolynomial.mem_support_iff.mpr hne
    rw [MvPolynomial.support_rename_of_injective hinj] at hm2
    rcases Finset.mem_image.mp hm2 with ⟨k, hk, rfl⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hk
    split_ifs at hk with hdeg
    · apply hm
      rw [MvPolynomial.support_rename_of_injective hinj]
      exact Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hk)
    · exact hk rfl

/-- Given a multi-index `k` and `e ≤ |k|`, there exists `u ≤ k` with `|u| = e`. -/
private lemma exists_le_finsupp_degree_eq (k : Fin h →₀ ℕ) (e : ℕ) (he : e ≤ k.degree) :
    ∃ u : Fin h →₀ ℕ, (∀ l, u l ≤ k l) ∧ u.degree = e := by
  have hsum : ∑ l : Fin h, k l = k.degree := by simp [Finsupp.degree_eq_sum]
  have aux : ∀ (s : Finset (Fin h)) (m : ℕ), m ≤ ∑ l ∈ s, k l →
      ∃ u : Fin h → ℕ, (∀ l, u l ≤ k l) ∧ (∀ l ∉ s, u l = 0) ∧ ∑ l ∈ s, u l = m := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m hm
      simp at hm
      exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp [hm]⟩
    | @insert a s ha ih =>
      intro m hm
      rw [Finset.sum_insert ha] at hm
      by_cases hle : m ≤ k a
      · refine ⟨fun l => if l = a then m else 0, ?_, ?_, ?_⟩
        · intro l; dsimp only; split_ifs with hl
          · simpa [hl] using hle
          · exact Nat.zero_le _
        · intro l hl
          have hne : l ≠ a := fun heq => hl (heq ▸ Finset.mem_insert_self a s)
          simp [hne]
        · rw [Finset.sum_insert ha, Finset.sum_eq_zero]
          · simp
          · intro l hl; simp [show l ≠ a from fun heq => ha (heq ▸ hl)]
      · push Not at hle
        rcases ih (m - k a) (by omega) with ⟨u, hu_le, hu_out, hu_sum⟩
        refine ⟨fun l => if l = a then k a else u l, ?_, ?_, ?_⟩
        · intro l; dsimp only; split_ifs with hl
          · simp [hl]
          · exact hu_le l
        · intro l hl
          have hne : l ≠ a := fun heq => hl (heq ▸ Finset.mem_insert_self a s)
          have hns : l ∉ s := fun hs => hl (Finset.mem_insert_of_mem hs)
          simp [hne, hu_out l hns]
        · rw [Finset.sum_insert ha, ite_eq_left rfl]
          have : ∑ l ∈ s, (if l = a then k a else u l) = ∑ l ∈ s, u l :=
            Finset.sum_congr rfl fun l hl => by
              simp [show l ≠ a from fun heq => ha (heq ▸ hl)]
          rw [this, hu_sum]
          omega
  rcases aux Finset.univ e (by omega) with ⟨u, hu_le, _, hu_sum⟩
  refine ⟨Finsupp.equivFunOnFinite.symm u, fun l => by simpa using hu_le l, ?_⟩
  simp [Finsupp.degree_eq_sum, hu_sum]

/-- Product decomposition for polynomials supported on disjoint slot sets. -/
private lemma coeff_mul_disjoint_slots' {f g : PRing h} {s t : Finset (Fin h)}
    (hst : Disjoint s t)
    (hf : ∀ m ∈ f.support, ∀ l, l ∉ s → m (l, 0) = 0 ∧ m (l, 1) = 0)
    (hg : ∀ m ∈ g.support, ∀ l, l ∉ t → m (l, 0) = 0 ∧ m (l, 1) = 0)
    (e : Fin h × Fin 2 →₀ ℕ)
    (he : ∀ l, l ∉ s → l ∉ t → e (l, 0) = 0 ∧ e (l, 1) = 0) :
    (f * g).coeff e =
      f.coeff (Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ s then e v else 0) *
      g.coeff (Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ t then e v else 0) := by
  let e₁ : Fin h × Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ s then e v else 0
  let e₂ : Fin h × Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ t then e v else 0
  have he₁_app : ∀ v, e₁ v = if v.1 ∈ s then e v else 0 := fun _ => rfl
  have he₂_app : ∀ v, e₂ v = if v.1 ∈ t then e v else 0 := fun _ => rfl
  have hsum : e₁ + e₂ = e := by
    ext ⟨l, i⟩
    simp only [Finsupp.add_apply, he₁_app, he₂_app]
    by_cases hs : l ∈ s
    · have ht : l ∉ t := Finset.disjoint_left.mp hst hs
      simp [hs, ht]
    · by_cases ht : l ∈ t
      · simp [hs, ht]
      · have h0 := he l hs ht
        fin_cases i <;> simp [hs, ht, h0.1, h0.2]
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (e₁, e₂)]
  · rintro ⟨a, b⟩ hab hne
    have hab_eq : a + b = e := Finset.mem_antidiagonal.mp hab
    by_cases ha : a ∈ f.support
    · by_cases hb : b ∈ g.support
      · exfalso; apply hne
        have h1 : a = e₁ := by
          ext ⟨l, i⟩
          simp only [he₁_app]
          by_cases hs : l ∈ s
          · have ht : l ∉ t := Finset.disjoint_left.mp hst hs
            have hb0 := hg b hb l ht
            have := congrArg (fun x : Fin h × Fin 2 →₀ ℕ => x (l, i)) hab_eq
            fin_cases i <;> simpa [hs, hb0.1, hb0.2] using this
          · have ha0 := hf a ha l hs
            fin_cases i <;> simp [hs, ha0.1, ha0.2]
        have h2 : b = e₂ := by
          have : a + b = e₁ + e₂ := hab_eq.trans hsum.symm
          rw [h1] at this
          exact add_left_cancel this
        exact Prod.ext h1 h2
      · simp [MvPolynomial.notMem_support_iff.mp hb]
    · simp [MvPolynomial.notMem_support_iff.mp ha]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hsum) hnot

/-- The support of `q(t_l)` lives entirely in `(l, 1)` with degree `≤ q.natDegree`. -/
private lemma support_aeval_t_subset (l : Fin h) (q : ℚ[X]) :
    ∀ m ∈ (Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) q).support,
      (∀ l', l' ≠ l → m (l', 0) = 0 ∧ m (l', 1) = 0) ∧
      m (l, 0) = 0 ∧
      m (l, 1) ≤ q.natDegree := by
  have hq_eq : Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) q =
      ∑ k ∈ Finset.range (q.natDegree + 1),
        Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) (Polynomial.C (q.coeff k) * Polynomial.X ^ k) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
    rw [map_sum]
  rw [hq_eq]
  intro m hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨k, hk, hmk⟩
  have hkq : k ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq] at hmk
  have hm_eq : m = Finsupp.single (l, 1) k := by
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmk) with ⟨a, ha, b, hb, rfl⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at ha
    split_ifs at ha with ha0
    · subst ha0
      rw [zero_add]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff,
        MvPolynomial.coeff_monomial] at hb
      split_ifs at hb with hb_eq
      · exact hb_eq.symm
      · exact (hb rfl).elim
    · exact (ha rfl).elim
  subst hm_eq
  refine ⟨fun l' hl' => ⟨by simp [hl'], by simp [hl']⟩, by simp, ?_⟩
  simpa using hkq

/-- The support of a single-slot shift power `(y_l + q(t_l))^n` lives entirely in slot `l`. -/
private lemma support_slot_pow_subset (l : Fin h) (q : ℚ[X]) (n : ℕ) :
    ∀ m ∈ ((MvPolynomial.X (l, 0) +
        Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) q : PRing h) ^ n).support,
      (∀ l', l' ≠ l → m (l', 0) = 0 ∧ m (l', 1) = 0) ∧
      m (l, 0) ≤ n ∧
      m (l, 1) ≤ q.natDegree * (n - m (l, 0)) := by
  induction n with
  | zero =>
    intro m hm
    rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hm
    subst hm
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, by simp, by simp⟩
  | succ n ih =>
    intro m hm
    rw [pow_succ] at hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨a, ha, b, hb, rfl⟩
    rcases ih a ha with ⟨ha_out, ha0, ha1⟩
    rcases Finset.mem_union.mp (MvPolynomial.support_add hb) with hbX | hbP
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hbX
      split_ifs at hbX with hbeq
      · subst hbeq
        have hne10 : ((l, 1) : Fin h × Fin 2) ≠ (l, 0) := by intro hx; cases hx
        refine ⟨fun l' hl' => ⟨by simp [hl', (ha_out l' hl').1], by simp [hl', (ha_out l' hl').2]⟩,
          by simp; omega, ?_⟩
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hne10, add_zero]
        have : n + 1 - (a (l, 0) + 1) = n - a (l, 0) := by omega
        rwa [this]
      · exact (hbX rfl).elim
    · rcases support_aeval_t_subset l q b hbP with ⟨hb_out, hb0, hb1⟩
      refine ⟨fun l' hl' => ⟨by simp [(ha_out l' hl').1, (hb_out l' hl').1],
        by simp [(ha_out l' hl').2, (hb_out l' hl').2]⟩, by simp [hb0]; omega, ?_⟩
      simp only [Finsupp.add_apply, hb0, add_zero]
      have : n + 1 - a (l, 0) = (n - a (l, 0)) + 1 := by omega
      rw [this, Nat.mul_succ]
      exact Nat.add_le_add ha1 hb1

/-- Slot-restricted `wD D`-weight bound for a single-slot shift power. -/
private lemma weight_slot_pow_le (l : Fin h) (D : ℕ) (q : ℚ[X]) (hq : q.natDegree ≤ D) (n : ℕ) :
    ∀ m ∈ ((MvPolynomial.X (l, 0) +
        Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) q : PRing h) ^ n).support,
      Finsupp.weight (wD D) m ≤ D * n := by
  intro m hm
  rcases support_slot_pow_subset l q n m hm with ⟨hout, hm0, hm1⟩
  rw [weight_wD]
  have hy : ydeg m = m (l, 0) := by
    simp only [ydeg]
    exact Finset.sum_eq_single l (fun l' _ hl' => (hout l' hl').1)
      (fun h' => absurd (Finset.mem_univ l) h')
  have ht : tdeg m = m (l, 1) := by
    simp only [tdeg]
    exact Finset.sum_eq_single l (fun l' _ hl' => (hout l' hl').2)
      (fun h' => absurd (Finset.mem_univ l) h')
  rw [hy, ht]
  calc D * m (l, 0) + m (l, 1)
      ≤ D * m (l, 0) + q.natDegree * (n - m (l, 0)) := Nat.add_le_add_left hm1 _
    _ ≤ D * m (l, 0) + D * (n - m (l, 0)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _
    _ = D * (m (l, 0) + (n - m (l, 0))) := (Nat.mul_add D _ _).symm
    _ = D * n := by rw [Nat.add_sub_cancel' hm0]

/-- Coefficient of `(y_l + a t_l^D)^n` at any exponent vector `e` (`1 ≤ D`). -/
private lemma coeff_pow_slot_leading (l : Fin h) (D : ℕ) (hD : 1 ≤ D) (a : ℚ) (n : ℕ)
    (e : Fin h × Fin 2 →₀ ℕ) :
    ((MvPolynomial.X (l, 0) + MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D) ^ n).coeff e =
      if (∀ l', l' ≠ l → e (l', 0) = 0 ∧ e (l', 1) = 0) ∧
         D ∣ e (l, 1) ∧ e (l, 0) + e (l, 1) / D = n
      then (n.choose (e (l, 1) / D) : ℚ) * a ^ (e (l, 1) / D)
      else 0 := by
  rw [add_comm, add_pow, MvPolynomial.coeff_sum]
  have hterm : ∀ k : ℕ,
      ((MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D) ^ k *
        MvPolynomial.X (l, 0) ^ (n - k) * (n.choose k : PRing h)).coeff e =
      if e = Finsupp.single (l, 1) (D * k) + Finsupp.single (l, 0) (n - k)
      then (n.choose k : ℚ) * a ^ k else 0 := by
    intro k
    have hmon :
        (MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D) ^ k *
          MvPolynomial.X (l, 0) ^ (n - k) * (n.choose k : PRing h) =
        MvPolynomial.monomial (Finsupp.single (l, 1) (D * k) + Finsupp.single (l, 0) (n - k))
          ((n.choose k : ℚ) * a ^ k) := by
      rw [mul_pow, ← pow_mul, ← map_pow, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.monomial_mul_monomial, show (n.choose k : PRing h) = MvPolynomial.C (n.choose k : ℚ) by
          simp, mul_comm _ (MvPolynomial.C (n.choose k : ℚ)), MvPolynomial.C_mul_monomial]
      congr 1
      ring
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases h' : e = Finsupp.single (l, 1) (D * k) + Finsupp.single (l, 0) (n - k)
    · rw [ite_eq_left h', ite_eq_left h'.symm]
    · rw [ite_eq_right h', ite_eq_right (Ne.symm h')]
  simp_rw [hterm]
  split_ifs with hcond
  · rcases hcond with ⟨hout, hdvd, hsum⟩
    let k0 := e (l, 1) / D
    have hk0_eq : D * k0 = e (l, 1) := Nat.mul_div_cancel' hdvd
    have hk0_le : k0 ≤ n := by omega
    rw [Finset.sum_eq_single k0]
    · have he_eq : e = Finsupp.single (l, 1) (D * k0) + Finsupp.single (l, 0) (n - k0) := by
        ext ⟨l', i⟩
        by_cases hl : l' = l
        · subst hl
          fin_cases i
          · simp; omega
          · simp [hk0_eq]
        · have ho := hout l' hl
          fin_cases i <;> simp [hl, ho.1, ho.2]
      rw [ite_eq_left he_eq]
    · intro k _ hk
      refine ite_eq_right fun he_eq => hk ?_
      have h1 := congrArg (fun x : Fin h × Fin 2 →₀ ℕ => x (l, 1)) he_eq
      simp at h1
      have : D * k = D * k0 := h1.symm.trans hk0_eq.symm
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk0_le)) hnot
  · refine Finset.sum_eq_zero fun k hk => ite_eq_right fun he_eq => hcond ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨?_, ?_, ?_⟩
    · intro l' hl'
      have h0 := congrArg (fun x : Fin h × Fin 2 →₀ ℕ => x (l', 0)) he_eq
      have h1 := congrArg (fun x : Fin h × Fin 2 →₀ ℕ => x (l', 1)) he_eq
      exact ⟨by simpa [hl'] using h0, by simpa [hl'] using h1⟩
    · have h1 := congrArg (fun x : Fin h × Fin 2 →₀ ℕ => x (l, 1)) he_eq
      simp at h1
      exact ⟨k, h1⟩
    · have h0 := congrArg (fun x : Fin h × Fin 2 →₀ ℕ => x (l, 0)) he_eq
      have h1 := congrArg (fun x : Fin h × Fin 2 →₀ ℕ => x (l, 1)) he_eq
      simp at h0 h1
      rw [h0, h1, Nat.mul_div_cancel_left k (by omega)]
      omega

/-- Support of a product of single-slot shift powers lives in `s`. -/
private lemma support_prod_slot_pow_subset (s : Finset (Fin h)) (q : Fin h → ℚ[X]) (n : Fin h → ℕ) :
    ∀ m ∈ (∏ l ∈ s, (MvPolynomial.X (l, 0) +
        Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) (q l) : PRing h) ^ n l).support,
      ∀ l, l ∉ s → m (l, 0) = 0 ∧ m (l, 1) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm l _
    rw [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at hm
    simp [hm]
  | @insert a t ha ih =>
    intro m hm l hl
    rw [Finset.prod_insert ha] at hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨x, hx, y, hy, rfl⟩
    have hne : l ≠ a := fun heq => hl (heq ▸ Finset.mem_insert_self a t)
    have hnt : l ∉ t := fun ht => hl (Finset.mem_insert_of_mem ht)
    have hx0 := (support_slot_pow_subset a (q a) (n a) x hx).1 l hne
    have hy0 := ih y hy l hnt
    exact ⟨by simp [hx0.1, hy0.1], by simp [hx0.2, hy0.2]⟩

/-- Coefficient of `∏_{l ∈ s} (y_l + a t_l^D)^{n_l}` at any `e` supported on `s`. -/
private lemma coeff_prod_slot_leading (s : Finset (Fin h)) (D : ℕ) (hD : 1 ≤ D) (a : ℚ)
    (n : Fin h → ℕ) (e : Fin h × Fin 2 →₀ ℕ)
    (he_out : ∀ l, l ∉ s → e (l, 0) = 0 ∧ e (l, 1) = 0) :
    (∏ l ∈ s, (MvPolynomial.X (l, 0) +
        MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D) ^ n l).coeff e =
      if ∀ l ∈ s, D ∣ e (l, 1) ∧ e (l, 0) + e (l, 1) / D = n l
      then ∏ l ∈ s, ((n l).choose (e (l, 1) / D) : ℚ) * a ^ (e (l, 1) / D)
      else 0 := by
  induction s using Finset.induction_on generalizing e with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      ↓reduceIte, MvPolynomial.coeff_one]
    have he0 : e = 0 := by
      ext ⟨l, i⟩
      have ho := he_out l (Finset.notMem_empty l)
      fin_cases i <;> simp [ho.1, ho.2]
    simp [he0]
  | @insert l₀ s hl₀ ih =>
    rw [Finset.prod_insert hl₀]
    have hf_supp : ∀ m ∈ ((MvPolynomial.X (l₀, 0) +
        MvPolynomial.C a * (MvPolynomial.X (l₀, 1) : PRing h) ^ D : PRing h) ^ n l₀).support,
        ∀ l, l ∉ ({l₀} : Finset (Fin h)) → m (l, 0) = 0 ∧ m (l, 1) = 0 := by
      intro m hm l hl
      have hne : l ≠ l₀ := by simpa using hl
      have h' := support_slot_pow_subset l₀ (Polynomial.C a * Polynomial.X ^ D) (n l₀) m (by
        simpa [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          MvPolynomial.algebraMap_eq] using hm)
      exact h'.1 l hne
    have hg_supp : ∀ m ∈ (∏ l ∈ s, (MvPolynomial.X (l, 0) +
        MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D : PRing h) ^ n l).support,
        ∀ l, l ∉ s → m (l, 0) = 0 ∧ m (l, 1) = 0 := by
      intro m hm
      exact support_prod_slot_pow_subset s (fun _ => Polynomial.C a * Polynomial.X ^ D) n m (by
        simpa [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          MvPolynomial.algebraMap_eq] using hm)
    have hdisj : Disjoint ({l₀} : Finset (Fin h)) s := Finset.disjoint_singleton_left.mpr hl₀
    have he_out' : ∀ l, l ∉ ({l₀} : Finset (Fin h)) → l ∉ s → e (l, 0) = 0 ∧ e (l, 1) = 0 :=
      fun l h1 h2 => he_out l (by simp [show l ≠ l₀ by simpa using h1, h2])
    rw [coeff_mul_disjoint_slots' hdisj hf_supp hg_supp e he_out']
    let e₁ : Fin h × Fin 2 →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ ({l₀} : Finset (Fin h)) then e v else 0
    let e₂ : Fin h × Fin 2 →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ s then e v else 0
    have he₁_eq : ∀ i, e₁ (l₀, i) = e (l₀, i) := by intro i; simp [e₁]
    have he₁_out : ∀ l', l' ≠ l₀ → e₁ (l', 0) = 0 ∧ e₁ (l', 1) = 0 := by
      intro l' hl'; simp [e₁, hl']
    have he₂_eq : ∀ l ∈ s, ∀ i, e₂ (l, i) = e (l, i) := by intro l hl i; simp [e₂, hl]
    have he₂_out : ∀ l, l ∉ s → e₂ (l, 0) = 0 ∧ e₂ (l, 1) = 0 := by
      intro l hl; simp [e₂, hl]
    rw [coeff_pow_slot_leading l₀ D hD a (n l₀) e₁, ih e₂ he₂_out]
    have hcond1 : ((∀ l', l' ≠ l₀ → e₁ (l', 0) = 0 ∧ e₁ (l', 1) = 0) ∧
        D ∣ e₁ (l₀, 1) ∧ e₁ (l₀, 0) + e₁ (l₀, 1) / D = n l₀) ↔
        (D ∣ e (l₀, 1) ∧ e (l₀, 0) + e (l₀, 1) / D = n l₀) :=
      ⟨fun h => by simpa [he₁_eq] using h.2, fun h => ⟨he₁_out, by simpa [he₁_eq] using h⟩⟩
    have hcond2 : (∀ l ∈ s, D ∣ e₂ (l, 1) ∧ e₂ (l, 0) + e₂ (l, 1) / D = n l) ↔
        (∀ l ∈ s, D ∣ e (l, 1) ∧ e (l, 0) + e (l, 1) / D = n l) :=
      forall₂_congr fun l hl => by simp [he₂_eq l hl]
    rw [if_congr hcond1 rfl rfl, if_congr hcond2 rfl rfl]
    by_cases h1 : D ∣ e (l₀, 1) ∧ e (l₀, 0) + e (l₀, 1) / D = n l₀
    · by_cases h2 : ∀ l ∈ s, D ∣ e (l, 1) ∧ e (l, 0) + e (l, 1) / D = n l
      · have hall : ∀ l ∈ insert l₀ s, D ∣ e (l, 1) ∧ e (l, 0) + e (l, 1) / D = n l := by
          intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hls
          · exact h1
          · exact h2 l hls
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hall,
          Finset.prod_insert hl₀, he₁_eq 1]
        congr 1
        exact Finset.prod_congr rfl fun l hl => by rw [he₂_eq l hl 1]
      · rw [ite_eq_left h1, ite_eq_right h2, mul_zero,
          ite_eq_right (fun hall => h2 fun l hl => hall l (Finset.mem_insert_of_mem hl))]
    · rw [ite_eq_right h1, zero_mul,
        ite_eq_right (fun hall => h1 (hall l₀ (Finset.mem_insert_self l₀ s)))]

/-- Coefficient of `shiftHom h (C a * X^D) (embedY h F)` at `monomYT (k - u) (D * u)`. -/
private lemma coeff_shift_embedY_leading (D : ℕ) (hD : 1 ≤ D) (a : ℚ)
    (F : MvPolynomial (Fin h) ℚ) (k u : Fin h →₀ ℕ) (huk : ∀ l, u l ≤ k l) :
    (shiftHom h (Polynomial.C a * Polynomial.X ^ D) (embedY h F)).coeff
        (monomYT (fun l => k l - u l) (fun l => D * u l)) =
      F.coeff k * (∏ l : Fin h, ((k l).choose (u l) : ℚ)) * a ^ u.degree := by
  let e := monomYT (fun l => k l - u l) (fun l => D * u l)
  conv_lhs => rw [F.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ k' ∈ F.support,
      (shiftHom h (Polynomial.C a * Polynomial.X ^ D)
        (embedY h (MvPolynomial.monomial k' (F.coeff k')))).coeff e =
      if k' = k then F.coeff k * (∏ l : Fin h, ((k l).choose (u l) : ℚ)) * a ^ u.degree else 0 := by
    intro k' _
    have hmon : shiftHom h (Polynomial.C a * Polynomial.X ^ D)
        (embedY h (MvPolynomial.monomial k' (F.coeff k'))) =
      MvPolynomial.C (F.coeff k') *
        ∏ l : Fin h, (MvPolynomial.X (l, 0) +
          MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D) ^ k' l := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp),
        map_mul, map_mul, map_prod, map_prod]
      have hC : shiftHom h (Polynomial.C a * Polynomial.X ^ D)
          (embedY h (MvPolynomial.C (F.coeff k'))) = MvPolynomial.C (F.coeff k') := by
        simp [embedY]
      rw [hC]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      simp [embedY, shiftHom_X_left, map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
    rw [hmon, MvPolynomial.coeff_C_mul,
      coeff_prod_slot_leading Finset.univ D hD a (fun l => k' l) e
        (fun _ h' => absurd (Finset.mem_univ _) h')]
    have hcond : (∀ l ∈ (Finset.univ : Finset (Fin h)),
        D ∣ e (l, 1) ∧ e (l, 0) + e (l, 1) / D = k' l) ↔ k' = k := by
      constructor
      · intro h'
        ext l
        have hl := (h' l (Finset.mem_univ l)).2
        have hd : (D * u l) / D = u l := Nat.mul_div_cancel_left (u l) (by omega)
        have he0 : e (l, 0) = k l - u l := monomYT_apply_zero _ _ l
        have he1 : e (l, 1) = D * u l := monomYT_apply_one _ _ l
        rw [he0, he1, hd] at hl
        have := huk l
        omega
      · rintro rfl l _
        have hd : (D * u l) / D = u l := Nat.mul_div_cancel_left (u l) (by omega)
        have he0 : e (l, 0) = k' l - u l := monomYT_apply_zero _ _ l
        have he1 : e (l, 1) = D * u l := monomYT_apply_one _ _ l
        rw [he0, he1, hd]
        exact ⟨dvd_mul_right D (u l), Nat.sub_add_cancel (huk l)⟩
    rw [if_congr hcond rfl rfl]
    split_ifs with hkk
    · subst k'
      have hprod :
          ∏ l : Fin h, ((k l).choose (e (l, 1) / D) : ℚ) * a ^ (e (l, 1) / D) =
          (∏ l : Fin h, ((k l).choose (u l) : ℚ)) * a ^ u.degree := by
        have hcongr : ∀ l ∈ (Finset.univ : Finset (Fin h)),
            ((k l).choose (e (l, 1) / D) : ℚ) * a ^ (e (l, 1) / D) =
            ((k l).choose (u l) : ℚ) * a ^ u l := fun l _ => by
          rw [monomYT_apply_one, Nat.mul_div_cancel_left (u l) (by omega)]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        simp [Finsupp.degree_eq_sum]
      rw [hprod, mul_assoc]
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ F.support
  · rw [Finset.sum_eq_single k (fun _ _ hne => ite_eq_right hne) (fun h' => absurd hk h'),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun k' hk' => ite_eq_right fun heq => by subst k'; exact hk hk')]
    simp [MvPolynomial.notMem_support_iff.mp hk]

end Helpers

/-- Top-weight Lagrange structure at a star root: `H_j = w_j H`. -/
theorem star_lagrange {N h D : ℕ} (hN : 3 ≤ N) (hD : 1 ≤ D) (b : Fin N → ℚ[X])
    (α : Fin N → ℚ) (hα : Function.Injective α)
    (hb : ∀ j, (b j - Polynomial.C (α j) * Polynomial.X ^ D).natDegree < D)
    (R : Fin N → MvPolynomial (Fin h) ℚ) (hR : polSum Finset.univ b h R = 0)
    (hdeg : ∀ j, (R j).totalDegree ≤ N - 2) :
    ∃ H : MvPolynomial (Fin h) ℚ, ∀ j,
      MvPolynomial.homogeneousComponent (N - 2) (R j) = lagW Finset.univ α j • H := by
  let Hcomp : Fin N → MvPolynomial (Fin h) ℚ := fun j =>
    MvPolynomial.homogeneousComponent (N - 2) (R j)
  have hZ : ∑ j : Fin N, shiftHom h (Polynomial.C (α j) * Polynomial.X ^ D) (embedY h (Hcomp j)) = 0 := by
    have h0 : MvPolynomial.weightedHomogeneousComponent (wD D) (D * (N - 2))
        (polSum Finset.univ b h R) = 0 := by rw [hR, map_zero]
    rw [polSum_eq_sum_shift, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hwt_le : ∀ m ∈ (embedY h (R j)).support, Finsupp.weight (wD D) m ≤ D * (N - 2) := by
      intro m hm
      rcases embedY_support m hm with ⟨ht, k, hk, hy, _⟩
      rw [weight_wD, ht, hy, add_zero]
      exact Nat.mul_le_mul_left D (le_trans (MvPolynomial.le_totalDegree hk) (hdeg j))
    rw [shift_component D hD (b j) (α j) (hb j) (embedY h (R j)) (D * (N - 2)) hwt_le,
      weightedHomogeneousComponent_embedY D hD (N - 2) (R j)]
  have hker : ∀ k : Fin h →₀ ℕ, k.degree = N - 2 →
      ∃ lam : ℚ, ∀ j : Fin N, (Hcomp j).coeff k = lam * lagW Finset.univ α j := by
    intro k hkdeg
    obtain ⟨lam, hlam⟩ := lagW_kernel Finset.univ α hα.injOn (fun j => (Hcomp j).coeff k) (by
      intro e he
      have hcard : (Finset.univ : Finset (Fin N)).card = N := Fintype.card_fin N
      rw [hcard] at he
      rcases exists_le_finsupp_degree_eq k e (by omega) with ⟨u, huk, hudeg⟩
      let m := monomYT (fun l => k l - u l) (fun l => D * u l)
      have hc := congrArg (fun p : PRing h => p.coeff m) hZ
      rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
      have hB_sum : ∑ j : Fin N,
          (shiftHom h (Polynomial.C (α j) * Polynomial.X ^ D) (embedY h (Hcomp j))).coeff m =
          (∏ l : Fin h, ((k l).choose (u l) : ℚ)) * ∑ j : Fin N, (Hcomp j).coeff k * α j ^ e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show m = monomYT (fun l => k l - u l) (fun l => D * u l) from rfl,
          coeff_shift_embedY_leading D hD (α j) (Hcomp j) k u huk, hudeg]
        ring
      rw [hB_sum] at hc
      have hB : (∏ l : Fin h, ((k l).choose (u l) : ℚ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
        exact Nat.cast_ne_zero.mpr (Nat.choose_pos (huk l)).ne'
      exact (mul_eq_zero.mp hc).resolve_left hB)
    exact ⟨lam, fun j => hlam j (Finset.mem_univ j)⟩
  let S : Finset (Fin h →₀ ℕ) := Finset.univ.biUnion fun j => (Hcomp j).support
  have hS_deg : ∀ k ∈ S, k.degree = N - 2 := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨j, _, hkj⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hkj
    split_ifs at hkj with hd
    · exact hd
    · exact (hkj rfl).elim
  classical
  let lam : (Fin h →₀ ℕ) → ℚ := fun k =>
    if hk : k.degree = N - 2 then Classical.choose (hker k hk) else 0
  let H : MvPolynomial (Fin h) ℚ := ∑ k ∈ S, MvPolynomial.monomial k (lam k)
  refine ⟨H, fun j => ?_⟩
  ext k
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  have hH_coeff : H.coeff k = if k ∈ S then lam k else 0 := by
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hk : k ∈ S
    · rw [Finset.sum_eq_single k (fun _ _ hne => ite_eq_right hne) (fun h' => absurd hk h'),
        ite_eq_left rfl, ite_eq_left hk]
    · rw [Finset.sum_eq_zero (fun k' hk' => ite_eq_right fun heq => by subst k'; exact hk hk'),
        ite_eq_right hk]
  rw [hH_coeff]
  by_cases hk : k ∈ S
  · have hd : k.degree = N - 2 := hS_deg k hk
    rw [ite_eq_left hk]
    simp only [lam, dite_eq_left hd]
    rw [mul_comm]
    exact Classical.choose_spec (hker k hd) j
  · rw [ite_eq_right hk, mul_zero]
    have hnot : k ∉ (Hcomp j).support := fun hmem =>
      hk (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
    exact MvPolynomial.notMem_support_iff.mp hnot

section PencilHelpers

variable {h : ℕ}

/-- Factor out `a^(n - m(l,0))` from `(y_l + a P(t_l))^n`. -/
private lemma coeff_baseL_pow (l : Fin h) (P : ℚ[X]) (a : ℚ) (n : ℕ)
    (m : Fin h × Fin 2 →₀ ℕ) :
    ((MvPolynomial.X (l, 0) +
        MvPolynomial.C a * Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) P : PRing h) ^ n).coeff m =
      ((MvPolynomial.X (l, 0) +
        Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) P : PRing h) ^ n).coeff m *
        a ^ (n - m (l, 0)) := by
  let qP : PRing h := Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) P
  rw [add_pow, add_pow, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hfactor :
      MvPolynomial.X (l, 0) ^ i * (MvPolynomial.C a * qP) ^ (n - i) * (n.choose i : PRing h) =
      MvPolynomial.C (a ^ (n - i)) *
        (MvPolynomial.X (l, 0) ^ i * qP ^ (n - i) * (n.choose i : PRing h)) := by
    rw [mul_pow, ← map_pow]; ring
  rw [hfactor, MvPolynomial.coeff_C_mul]
  by_cases hci : (MvPolynomial.X (l, 0) ^ i * qP ^ (n - i) * (n.choose i : PRing h)).coeff m = 0
  · rw [hci, mul_zero, zero_mul]
  · have hm_mem : m ∈ (MvPolynomial.X (l, 0) ^ i * qP ^ (n - i) * (n.choose i : PRing h)).support :=
      MvPolynomial.mem_support_iff.mpr hci
    have hm_eq : m (l, 0) = i := by
      rw [show (n.choose i : PRing h) = MvPolynomial.C (n.choose i : ℚ) by simp] at hm_mem
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm_mem) with ⟨x, hx, y, hy, rfl⟩
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hy
      split_ifs at hy with hy0
      · subst hy0; rw [add_zero]
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hx) with ⟨u, hu, v, hv, rfl⟩
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff,
          MvPolynomial.coeff_monomial] at hu
        split_ifs at hu with hu_eq
        · subst hu_eq
          have hv0 : ∀ (k : ℕ), ∀ z ∈ (qP ^ k).support, z (l, 0) = 0 := by
            intro k
            induction k with
            | zero =>
              intro z hz
              rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hz
              simp [hz]
            | succ k ihk =>
              intro z hz
              rw [pow_succ] at hz
              rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hz) with ⟨z1, hz1, z2, hz2, rfl⟩
              have hz2' : z2 (l, 0) = 0 := (support_aeval_t_subset l P z2 hz2).2.1
              simp [ihk z1 hz1, hz2']
          simp [hv0 (n - i) v hv]
        · exact (hu rfl).elim
      · exact (hy rfl).elim
    rw [hm_eq, mul_comm]

/-- Top-weight part of a single-slot shift power `(y_l + a P(t_l))^n` with `P` monic of degree `D`. -/
private lemma coeff_baseL_pow_top (l : Fin h) (D : ℕ) (hD : 1 ≤ D) (a : ℚ) (P : ℚ[X])
    (hPdeg : P.natDegree = D) (hPtop : P.coeff D = 1) (n : ℕ) (m : Fin h × Fin 2 →₀ ℕ)
    (hmwt : Finsupp.weight (wD D) m = D * n) :
    ((MvPolynomial.X (l, 0) +
        MvPolynomial.C a * Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) P : PRing h) ^ n).coeff m =
      ((MvPolynomial.X (l, 0) +
        MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D : PRing h) ^ n).coeff m := by
  have hsub : (Polynomial.C a * P - Polynomial.C a * Polynomial.X ^ D).natDegree < D := by
    have heq : Polynomial.C a * P - Polynomial.C a * Polynomial.X ^ D =
        Polynomial.C a * (P - Polynomial.X ^ D) := by ring
    rw [heq]
    by_cases ha : a = 0
    · simp [ha]; omega
    · rw [Polynomial.natDegree_C_mul ha]
      by_cases hz : P - Polynomial.X ^ D = 0
      · simp [hz]; omega
      · have hle : (P - Polynomial.X ^ D).natDegree ≤ D :=
          le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq hPdeg) (by simp))
        refine lt_of_le_of_ne hle fun heqD => hz ?_
        apply Polynomial.leadingCoeff_eq_zero.mp
        rw [Polynomial.leadingCoeff, heqD]
        simp [hPtop]
  have hwt_single : Finsupp.weight (wD D) (Finsupp.single (l, 0) n) = D * n := by
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
    simp [wD, mul_comm]
  have hwt_X : ∀ m' ∈ ((MvPolynomial.X (l, 0) : PRing h) ^ n).support,
      Finsupp.weight (wD D) m' ≤ D * n := by
    intro m' hm'
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_monomial] at hm'
    split_ifs at hm' with h'
    · subst h'; exact le_of_eq hwt_single
    · exact (hm' rfl).elim
  have hsc := shift_component D hD (Polynomial.C a * P) a hsub (MvPolynomial.X (l, 0) ^ n) (D * n) hwt_X
  have hc := congrArg (fun p : PRing h => p.coeff m) hsc
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left hmwt] at hc
  have hhom_X : MvPolynomial.weightedHomogeneousComponent (wD D) (D * n)
      ((MvPolynomial.X (l, 0) : PRing h) ^ n) = MvPolynomial.X (l, 0) ^ n := by
    ext m'
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with hw
    · rfl
    · symm
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h'
      · subst h'; exact absurd hwt_single hw
      · rfl
  rw [hhom_X] at hc
  simpa [map_pow, shiftHom_X_left, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq] using hc

/-- `D`-weight bound for a product of single-slot shift powers. -/
private lemma weight_prod_slot_pow_le (s : Finset (Fin h)) (D : ℕ) (q : Fin h → ℚ[X])
    (hq : ∀ l ∈ s, (q l).natDegree ≤ D) (n : Fin h → ℕ) :
    ∀ m ∈ (∏ l ∈ s, (MvPolynomial.X (l, 0) +
        Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) (q l) : PRing h) ^ n l).support,
      Finsupp.weight (wD D) m ≤ D * ∑ l ∈ s, n l := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at hm
    simp [hm]
  | @insert l t hl ih =>
    intro m hm
    rw [Finset.prod_insert hl] at hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, Finset.sum_insert hl, Nat.mul_add]
    exact Nat.add_le_add (weight_slot_pow_le l D (q l) (hq l (Finset.mem_insert_self l t)) (n l) x hx)
      (ih (fun l' hl' => hq l' (Finset.mem_insert_of_mem hl')) y hy)

/-- `D`-weight bound for `q(t_l)` when `deg q ≤ d`. -/
private lemma weight_aeval_t_le (l : Fin h) (D d : ℕ) (q : ℚ[X]) (hq : q.natDegree ≤ d) :
    ∀ m ∈ (Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) q).support,
      Finsupp.weight (wD D) m ≤ d := by
  intro m hm
  rcases support_aeval_t_subset l q m hm with ⟨hout, hm0, hm1⟩
  rw [weight_wD]
  have hy : ydeg m = 0 := by
    refine Finset.sum_eq_zero fun l' _ => ?_
    by_cases hl : l' = l
    · subst hl; exact hm0
    · exact (hout l' hl).1
  have ht : tdeg m = m (l, 1) :=
    Finset.sum_eq_single l (fun l' _ hl' => (hout l' hl').2)
      (fun h' => absurd (Finset.mem_univ l) h')
  rw [hy, ht, mul_zero, zero_add]
  exact le_trans hm1 hq

/-- Top coefficient of `q(t_l)` at weight `d` (`deg q ≤ d`). -/
private lemma coeff_aeval_t_top (l : Fin h) (D d : ℕ) (q : ℚ[X]) (hq : q.natDegree ≤ d)
    (m : Fin h × Fin 2 →₀ ℕ) (hmwt : Finsupp.weight (wD D) m = d) :
    (Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) q).coeff m =
      if m = (Finsupp.single (l, 1) d : Fin h × Fin 2 →₀ ℕ) then q.coeff d else 0 := by
  by_cases hmem : m = (Finsupp.single (l, 1) d : Fin h × Fin 2 →₀ ℕ)
  · subst hmem
    rw [ite_eq_left rfl]
    have hq_eq : Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) q =
        ∑ k ∈ Finset.range (q.natDegree + 1),
          MvPolynomial.C (q.coeff k) * (MvPolynomial.X (l, 1) : PRing h) ^ k := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
      simp [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
    rw [hq_eq, MvPolynomial.coeff_sum]
    by_cases hd_le : d ≤ q.natDegree
    · rw [Finset.sum_eq_single d]
      · simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      · intro k _ hk
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        refine ite_eq_right fun heq => hk ?_
        have h1 := congrArg (fun x : Fin h × Fin 2 →₀ ℕ => x (l, 1)) heq
        simpa using h1
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le)) hnot
    · push Not at hd_le
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd_le]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkd : k < d := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hd_le
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      refine ite_eq_right fun heq => ?_
      have h1 := congrArg (fun x : Fin h × Fin 2 →₀ ℕ => x (l, 1)) heq
      simp at h1; omega
  · rw [ite_eq_right hmem]
    by_contra hne
    rcases support_aeval_t_subset l q m (MvPolynomial.mem_support_iff.mpr hne) with ⟨hout, hm0, _⟩
    have hy : ydeg m = 0 := by
      refine Finset.sum_eq_zero fun l' _ => ?_
      by_cases hl : l' = l
      · subst hl; exact hm0
      · exact (hout l' hl).1
    have ht : tdeg m = m (l, 1) :=
      Finset.sum_eq_single l (fun l' _ hl' => (hout l' hl').2)
        (fun h' => absurd (Finset.mem_univ l) h')
    rw [weight_wD, hy, ht, mul_zero, zero_add] at hmwt
    apply hmem
    ext ⟨l', i⟩
    by_cases hl : l' = l
    · subst hl; fin_cases i <;> simp [hm0, hmwt]
    · fin_cases i <;> simp [hl, (hout l' hl).1, (hout l' hl).2]

/-- Exact `D`-weight of any monomial in the support of `∏_{l ∈ s} (y_l + a t_l^D)^{n l}`. -/
private lemma weight_of_mem_prod_slot_leading (s : Finset (Fin h)) (D : ℕ) (hD : 1 ≤ D) (a : ℚ)
    (n : Fin h → ℕ) (m : Fin h × Fin 2 →₀ ℕ)
    (hm_out : ∀ l, l ∉ s → m (l, 0) = 0 ∧ m (l, 1) = 0)
    (hm : m ∈ (∏ l ∈ s, (MvPolynomial.X (l, 0) +
        MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D : PRing h) ^ n l).support) :
    Finsupp.weight (wD D) m = D * ∑ l ∈ s, n l := by
  have hc := coeff_prod_slot_leading s D hD a n m hm_out
  have hall : ∀ l ∈ s, D ∣ m (l, 1) ∧ m (l, 0) + m (l, 1) / D = n l := by
    by_contra hnc
    rw [ite_eq_right hnc] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  rw [weight_wD]
  have hy : ydeg m = ∑ l ∈ s, m (l, 0) :=
    (Finset.sum_subset (Finset.subset_univ s) (fun l _ hl => (hm_out l hl).1)).symm
  have ht : tdeg m = ∑ l ∈ s, m (l, 1) :=
    (Finset.sum_subset (Finset.subset_univ s) (fun l _ hl => (hm_out l hl).2)).symm
  rw [hy, ht, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rcases hall l hl with ⟨hdvd, hsuml⟩
  rw [← Nat.mul_div_cancel' hdvd, ← Nat.mul_add, hsuml]

/-- Exact `D`-weight of `e` when `e - single (l₀, 1) d` is in the support of the leading product. -/
private lemma weight_of_sub_single_mem_leading (s : Finset (Fin h)) (D d : ℕ) (hD : 1 ≤ D) (a : ℚ)
    (n : Fin h → ℕ) (l₀ : Fin h) (hl₀ : l₀ ∈ s) (hn₀ : 1 ≤ n l₀)
    (e : Fin h × Fin 2 →₀ ℕ) (hd_le : d ≤ e (l₀, 1))
    (he_out : ∀ l, l ∉ s → e (l, 0) = 0 ∧ e (l, 1) = 0)
    (hm : (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) ∈
      (∏ l ∈ s, (MvPolynomial.X (l, 0) +
        MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D : PRing h) ^
          (if l = l₀ then n l - 1 else n l)).support) :
    Finsupp.weight (wD D) e = D * (∑ l ∈ s, n l - 1) + d := by
  have hsub_out : ∀ l, l ∉ s →
      (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 0) = 0 ∧ (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 1) = 0 := by
    intro l hl
    have hne : l ≠ l₀ := fun h' => hl (h' ▸ hl₀)
    simp [he_out l hl, hne]
  have hw := weight_of_mem_prod_slot_leading s D hD a (fun l => if l = l₀ then n l - 1 else n l)
    (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) hsub_out hm
  have hadd : (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) + (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ) = e := by
    ext ⟨l, i⟩
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases he : (l, i) = (l₀, 1)
    · rw [he, Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne he, Nat.sub_zero, add_zero]
  have hws : Finsupp.weight (wD D) (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ) = d := by
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]; simp [wD]
  rw [← hadd, map_add, hws, hw]
  congr 2
  have hsn : ∑ l ∈ s, n l = n l₀ + ∑ l ∈ s.erase l₀, n l :=
    (Finset.add_sum_erase s n hl₀).symm
  have hsn' : ∑ l ∈ s, (if l = l₀ then n l - 1 else n l) =
      (n l₀ - 1) + ∑ l ∈ s.erase l₀, n l := by
    rw [← Finset.add_sum_erase s _ hl₀, ite_eq_left rfl]
    congr 1; exact Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
  rw [hsn, hsn']; omega

/-- Support-and-weight decomposition for the product of single-slot terms `baseL a l + slotR l r`:
when the total `D`-weight of `e` is within `D - d` of the maximum `D * ∑ n`, only terms with
at most one factor of `slotR` survive. -/
private lemma coeff_prod_base_add_rem (s : Finset (Fin h)) (D d : ℕ) (hD : 1 ≤ D)
    (hd1 : 1 ≤ d) (hdD : d < D) (a : ℚ) (P r : ℚ[X])
    (hPdeg : P.natDegree = D) (hPtop : P.coeff D = 1) (hrdeg : r.natDegree ≤ d)
    (n : Fin h → ℕ) (e : Fin h × Fin 2 →₀ ℕ)
    (he_out : ∀ l, l ∉ s → e (l, 0) = 0 ∧ e (l, 1) = 0)
    (hwt_ge : D * ∑ l ∈ s, n l ≤ Finsupp.weight (wD D) e + (D - d)) :
    (∏ l ∈ s, (MvPolynomial.X (l, 0) +
        MvPolynomial.C a * Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) P +
        Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) r : PRing h) ^ n l).coeff e =
      (∏ l ∈ s, (MvPolynomial.X (l, 0) +
        Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) P : PRing h) ^ n l).coeff e *
        a ^ (∑ l ∈ s, (n l - e (l, 0))) +
      ∑ l₀ ∈ s,
        if 1 ≤ n l₀ ∧ d ≤ e (l₀, 1) then
          (n l₀ : ℚ) * r.coeff d *
            (∏ l ∈ s, (MvPolynomial.X (l, 0) +
              MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D : PRing h) ^
                (if l = l₀ then n l - 1 else n l)).coeff (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ))
        else 0 := by
  let slotP (l : Fin h) : PRing h := Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) P
  let slotR (l : Fin h) : PRing h := Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) r
  let baseL (l : Fin h) : PRing h := MvPolynomial.X (l, 0) + MvPolynomial.C a * slotP l
  let base1 (l : Fin h) : PRing h := MvPolynomial.X (l, 0) + slotP l
  let baseTop (l : Fin h) : PRing h :=
    MvPolynomial.X (l, 0) + MvPolynomial.C a * (MvPolynomial.X (l, 1) : PRing h) ^ D
  have hdeg_add : (Polynomial.C a * P + r).natDegree ≤ D :=
    le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le a P) (le_of_eq hPdeg))
        (le_trans hrdeg (le_of_lt hdD)))
  have hwt_baseL : ∀ (l : Fin h) (k : ℕ) (m : Fin h × Fin 2 →₀ ℕ),
      m ∈ (baseL l ^ k).support → Finsupp.weight (wD D) m ≤ D * k := fun l k m hm =>
    weight_slot_pow_le l D (Polynomial.C a * P)
      (le_trans (Polynomial.natDegree_C_mul_le a P) (le_of_eq hPdeg)) k m (by
        simpa [baseL, slotP, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] using hm)
  have hwt_base1 : ∀ (t : Finset (Fin h)) (m : Fin h × Fin 2 →₀ ℕ),
      m ∈ (∏ l ∈ t, base1 l ^ n l).support → Finsupp.weight (wD D) m ≤ D * ∑ l ∈ t, n l :=
    fun t m hm => weight_prod_slot_pow_le t D (fun _ => P) (fun _ _ => le_of_eq hPdeg) n m hm
  have hwt_prod_baseL : ∀ (t : Finset (Fin h)) (m : Fin h × Fin 2 →₀ ℕ),
      m ∈ (∏ l ∈ t, baseL l ^ n l).support → Finsupp.weight (wD D) m ≤ D * ∑ l ∈ t, n l :=
    fun t m hm => weight_prod_slot_pow_le t D (fun _ => Polynomial.C a * P)
      (fun _ _ => le_trans (Polynomial.natDegree_C_mul_le a P) (le_of_eq hPdeg)) n m (by
        simpa [baseL, slotP, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] using hm)
  have hwt_prod_full : ∀ (t : Finset (Fin h)) (m : Fin h × Fin 2 →₀ ℕ),
      m ∈ (∏ l ∈ t, (baseL l + slotR l) ^ n l).support →
      Finsupp.weight (wD D) m ≤ D * ∑ l ∈ t, n l :=
    fun t m hm => weight_prod_slot_pow_le t D (fun _ => Polynomial.C a * P + r)
      (fun _ _ => hdeg_add) n m (by
        simpa [baseL, slotP, slotR, map_add, map_mul, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq, add_assoc] using hm)
  have hwt_slotR : ∀ (l : Fin h) (m : Fin h × Fin 2 →₀ ℕ),
      m ∈ (slotR l).support → Finsupp.weight (wD D) m ≤ d :=
    fun l m hm => weight_aeval_t_le l D d r hrdeg m hm
  have hsupp_full : ∀ (t : Finset (Fin h)) (m : Fin h × Fin 2 →₀ ℕ),
      m ∈ (∏ l ∈ t, (baseL l + slotR l) ^ n l).support →
      ∀ l, l ∉ t → m (l, 0) = 0 ∧ m (l, 1) = 0 := fun t m hm =>
    support_prod_slot_pow_subset t (fun _ => Polynomial.C a * P + r) n m (by
      simpa [baseL, slotP, slotR, map_add, map_mul, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq, add_assoc] using hm)
  have hsupp_baseL : ∀ (t : Finset (Fin h)) (m : Fin h × Fin 2 →₀ ℕ),
      m ∈ (∏ l ∈ t, baseL l ^ n l).support →
      ∀ l, l ∉ t → m (l, 0) = 0 ∧ m (l, 1) = 0 := fun t m hm =>
    support_prod_slot_pow_subset t (fun _ => Polynomial.C a * P) n m (by
      simpa [baseL, slotP, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] using hm)
  have hsupp_base1 : ∀ (t : Finset (Fin h)) (m : Fin h × Fin 2 →₀ ℕ),
      m ∈ (∏ l ∈ t, base1 l ^ n l).support →
      ∀ l, l ∉ t → m (l, 0) = 0 ∧ m (l, 1) = 0 := fun t m hm =>
    support_prod_slot_pow_subset t (fun _ => P) n m (by simpa [base1, slotP] using hm)
  have hsupp_top : ∀ (t : Finset (Fin h)) (f : Fin h → ℕ) (m : Fin h × Fin 2 →₀ ℕ),
      m ∈ (∏ l ∈ t, baseTop l ^ f l).support →
      ∀ l, l ∉ t → m (l, 0) = 0 ∧ m (l, 1) = 0 := fun t f m hm =>
    support_prod_slot_pow_subset t (fun _ => Polynomial.C a * Polynomial.X ^ D) f m (by
      simpa [baseTop, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq] using hm)
  -- Single-slot w = 1 coefficient at exact top weight D * k + d.
  have hcoeff_single_w1 : ∀ (l : Fin h) (k : ℕ) (m : Fin h × Fin 2 →₀ ℕ),
      Finsupp.weight (wD D) m = D * k + d →
      (baseL l ^ k * slotR l).coeff m =
        if d ≤ m (l, 1) then
          r.coeff d * (baseTop l ^ k).coeff (m - (Finsupp.single (l, 1) d : Fin h × Fin 2 →₀ ℕ))
        else 0 := by
    intro l k m hmwt
    rw [MvPolynomial.coeff_mul]
    by_cases hdm : d ≤ m (l, 1)
    · rw [ite_eq_left hdm]
      let m' := m - (Finsupp.single (l, 1) d : Fin h × Fin 2 →₀ ℕ)
      have hsum_m : m' + (Finsupp.single (l, 1) d : Fin h × Fin 2 →₀ ℕ) = m := by
        ext ⟨l', i⟩
        simp only [Finsupp.add_apply, m', Finsupp.tsub_apply]
        by_cases he : (l', i) = (l, 1)
        · rw [he, Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne he, Nat.sub_zero, add_zero]
      have hws : Finsupp.weight (wD D) (Finsupp.single (l, 1) d : Fin h × Fin 2 →₀ ℕ) = d := by
        rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]; simp [wD]
      rw [Finset.sum_eq_single (m', (Finsupp.single (l, 1) d : Fin h × Fin 2 →₀ ℕ))]
      · have hwm' : Finsupp.weight (wD D) m' = D * k := by
          have := congrArg (Finsupp.weight (wD D)) hsum_m
          rw [map_add, hws] at this; omega
        rw [coeff_aeval_t_top l D d r hrdeg (Finsupp.single (l, 1) d : Fin h × Fin 2 →₀ ℕ) hws, ite_eq_left rfl,
          coeff_baseL_pow_top l D hD a P hPdeg hPtop k m' hwm', mul_comm]
      · rintro ⟨x, y⟩ hxy hne
        have hx_eq : x + y = m := Finset.mem_antidiagonal.mp hxy
        by_cases hx : x ∈ (baseL l ^ k).support
        · by_cases hy : y ∈ (slotR l).support
          · have hwx := hwt_baseL l k x hx
            have hwy := hwt_slotR l y hy
            have hwt_add : Finsupp.weight (wD D) x + Finsupp.weight (wD D) y = D * k + d := by
              rw [← map_add, hx_eq, hmwt]
            have hcy := coeff_aeval_t_top l D d r hrdeg y (by omega)
            by_cases hy_eq : y = (Finsupp.single (l, 1) d : Fin h × Fin 2 →₀ ℕ)
            · exfalso; apply hne
              subst hy_eq
              exact Prod.ext (add_right_cancel (hx_eq.trans hsum_m.symm)) rfl
            · rw [hcy, ite_eq_right hy_eq, mul_zero]
          · simp [MvPolynomial.notMem_support_iff.mp hy]
        · simp [MvPolynomial.notMem_support_iff.mp hx]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hsum_m) hnot
    · rw [ite_eq_right hdm]
      refine Finset.sum_eq_zero ?_
      rintro ⟨x, y⟩ hxy
      have hx_eq : x + y = m := Finset.mem_antidiagonal.mp hxy
      by_cases hx : x ∈ (baseL l ^ k).support
      · by_cases hy : y ∈ (slotR l).support
        · have hwx := hwt_baseL l k x hx
          have hwy := hwt_slotR l y hy
          have hwt_add : Finsupp.weight (wD D) x + Finsupp.weight (wD D) y = D * k + d := by
            rw [← map_add, hx_eq, hmwt]
          have hcy := coeff_aeval_t_top l D d r hrdeg y (by omega)
          by_cases hy_eq : y = (Finsupp.single (l, 1) d : Fin h × Fin 2 →₀ ℕ)
          · exfalso; apply hdm
            have := congrArg (fun z : Fin h × Fin 2 →₀ ℕ => z (l, 1)) hx_eq
            subst hy_eq; simp at this; omega
          · rw [hcy, ite_eq_right hy_eq, mul_zero]
        · simp [MvPolynomial.notMem_support_iff.mp hy]
      · simp [MvPolynomial.notMem_support_iff.mp hx]
  -- Top-weight part of ∏_{l ∈ t} baseL l ^ n l.
  have hcoeff_prod_baseL_top : ∀ (t : Finset (Fin h)) (m : Fin h × Fin 2 →₀ ℕ),
      (∀ l, l ∉ t → m (l, 0) = 0 ∧ m (l, 1) = 0) →
      Finsupp.weight (wD D) m = D * ∑ l ∈ t, n l →
      (∏ l ∈ t, baseL l ^ n l).coeff m = (∏ l ∈ t, baseTop l ^ n l).coeff m := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro m _ _; simp
    | @insert l t hl ih =>
      intro m hm_out hmwt
      rw [Finset.prod_insert hl, Finset.prod_insert hl]
      have hdisj : Disjoint ({l} : Finset (Fin h)) t := Finset.disjoint_singleton_left.mpr hl
      have hm_out' : ∀ l', l' ∉ ({l} : Finset (Fin h)) → l' ∉ t →
          m (l', 0) = 0 ∧ m (l', 1) = 0 := fun l' h1 h2 =>
        hm_out l' (by simp [show l' ≠ l by simpa using h1, h2])
      have hf_s : ∀ x ∈ (baseL l ^ n l).support, ∀ l', l' ∉ ({l} : Finset (Fin h)) →
          x (l', 0) = 0 ∧ x (l', 1) = 0 := fun x hx l' hl' =>
        (support_slot_pow_subset l (Polynomial.C a * P) (n l) x (by
          simpa [baseL, slotP, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] using hx)).1
          l' (by simpa using hl')
      have hf_ts : ∀ x ∈ (baseTop l ^ n l).support, ∀ l', l' ∉ ({l} : Finset (Fin h)) →
          x (l', 0) = 0 ∧ x (l', 1) = 0 := fun x hx l' hl' =>
        (support_slot_pow_subset l (Polynomial.C a * Polynomial.X ^ D) (n l) x (by
          simpa [baseTop, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            MvPolynomial.algebraMap_eq] using hx)).1 l' (by simpa using hl')
      rw [coeff_mul_disjoint_slots' hdisj hf_s (hsupp_baseL t) m hm_out',
        coeff_mul_disjoint_slots' hdisj hf_ts (hsupp_top t n) m hm_out']
      let m₁ : Fin h × Fin 2 →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ ({l} : Finset (Fin h)) then m v else 0
      let m₂ : Fin h × Fin 2 →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ t then m v else 0
      have hsum_m : m₁ + m₂ = m := by
        ext ⟨l', i⟩
        change (if l' ∈ ({l} : Finset (Fin h)) then m (l', i) else 0) +
          (if l' ∈ t then m (l', i) else 0) = m (l', i)
        by_cases h1 : l' = l
        · subst h1; simp [hl]
        · by_cases h2 : l' ∈ t
          · simp [h1, h2]
          · have ho := hm_out l' (by simp [h1, h2])
            fin_cases i <;> simp [h1, h2, ho.1, ho.2]
      have hwt_add : Finsupp.weight (wD D) m₁ + Finsupp.weight (wD D) m₂ =
          D * n l + D * ∑ j ∈ t, n j := by
        rw [← map_add, hsum_m, hmwt, Finset.sum_insert hl, Nat.mul_add]
      by_cases hw1 : Finsupp.weight (wD D) m₁ = D * n l
      · have hw2 : Finsupp.weight (wD D) m₂ = D * ∑ j ∈ t, n j := by omega
        rw [coeff_baseL_pow_top l D hD a P hPdeg hPtop (n l) m₁ hw1,
          ih m₂ (fun l' hl' => by simp [m₂, hl']) hw2]
      · have hzero : ∀ (f : PRing h) (g : PRing h),
            (∀ x ∈ f.support, Finsupp.weight (wD D) x ≤ D * n l) →
            (∀ y ∈ g.support, Finsupp.weight (wD D) y ≤ D * ∑ j ∈ t, n j) →
            f.coeff m₁ * g.coeff m₂ = 0 := by
          intro f g hf hg
          by_contra hne
          have hx := hf m₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
          have hy := hg m₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
          omega
        rw [hzero _ _ (hwt_baseL l (n l)) (hwt_prod_baseL t),
          hzero _ _
            (fun x hx => weight_slot_pow_le l D (Polynomial.C a * Polynomial.X ^ D)
              (le_trans (Polynomial.natDegree_C_mul_le a _) (by simp)) (n l) x (by
                simpa [baseTop, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
                  MvPolynomial.algebraMap_eq] using hx))
            (fun y hy => le_of_eq (weight_of_mem_prod_slot_leading t D hD a n y
              (hsupp_top t n y hy) hy))]
  -- Factoring out a^(∑ (n l - m (l, 0))) from ∏_{l ∈ t} baseL l ^ n l.
  have hcoeff_prod_baseL_scale : ∀ (t : Finset (Fin h)) (m : Fin h × Fin 2 →₀ ℕ),
      (∀ l, l ∉ t → m (l, 0) = 0 ∧ m (l, 1) = 0) →
      (∏ l ∈ t, baseL l ^ n l).coeff m =
        (∏ l ∈ t, base1 l ^ n l).coeff m * a ^ (∑ l ∈ t, (n l - m (l, 0))) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro m _; simp
    | @insert l t hl ih =>
      intro m hm_out
      rw [Finset.prod_insert hl, Finset.prod_insert hl, Finset.sum_insert hl, pow_add]
      have hdisj : Disjoint ({l} : Finset (Fin h)) t := Finset.disjoint_singleton_left.mpr hl
      have hm_out' : ∀ l', l' ∉ ({l} : Finset (Fin h)) → l' ∉ t →
          m (l', 0) = 0 ∧ m (l', 1) = 0 := fun l' h1 h2 =>
        hm_out l' (by simp [show l' ≠ l by simpa using h1, h2])
      have hf_s : ∀ x ∈ (baseL l ^ n l).support, ∀ l', l' ∉ ({l} : Finset (Fin h)) →
          x (l', 0) = 0 ∧ x (l', 1) = 0 := fun x hx l' hl' =>
        (support_slot_pow_subset l (Polynomial.C a * P) (n l) x (by
          simpa [baseL, slotP, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] using hx)).1
          l' (by simpa using hl')
      have hf_1 : ∀ x ∈ (base1 l ^ n l).support, ∀ l', l' ∉ ({l} : Finset (Fin h)) →
          x (l', 0) = 0 ∧ x (l', 1) = 0 := fun x hx l' hl' =>
        (support_slot_pow_subset l P (n l) x (by simpa [base1, slotP] using hx)).1
          l' (by simpa using hl')
      rw [coeff_mul_disjoint_slots' hdisj hf_s (hsupp_baseL t) m hm_out',
        coeff_mul_disjoint_slots' hdisj hf_1 (hsupp_base1 t) m hm_out']
      let m₁ : Fin h × Fin 2 →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ ({l} : Finset (Fin h)) then m v else 0
      let m₂ : Fin h × Fin 2 →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ t then m v else 0
      rw [coeff_baseL_pow l P a (n l) m₁, ih m₂ (fun l' hl' => by simp [m₂, hl'])]
      have hm1_0 : m₁ (l, 0) = m (l, 0) := by simp [m₁]
      have hsum_eq : ∑ j ∈ t, (n j - m₂ (j, 0)) = ∑ j ∈ t, (n j - m (j, 0)) :=
        Finset.sum_congr rfl fun j hj => by simp [m₂, hj]
      rw [hm1_0, hsum_eq]; ring
  -- Main induction on s.
  induction s using Finset.induction_on generalizing e with
  | empty => simp
  | @insert l₁ s hl₁ ih =>
    rw [Finset.prod_insert hl₁]
    have hdisj : Disjoint ({l₁} : Finset (Fin h)) s := Finset.disjoint_singleton_left.mpr hl₁
    have he_out' : ∀ l, l ∉ ({l₁} : Finset (Fin h)) → l ∉ s → e (l, 0) = 0 ∧ e (l, 1) = 0 :=
      fun l h1 h2 => he_out l (by simp [show l ≠ l₁ by simpa using h1, h2])
    have hf_full : ∀ x ∈ ((baseL l₁ + slotR l₁) ^ n l₁).support,
        ∀ l, l ∉ ({l₁} : Finset (Fin h)) → x (l, 0) = 0 ∧ x (l, 1) = 0 := fun x hx l hl =>
      (support_slot_pow_subset l₁ (Polynomial.C a * P + r) (n l₁) x (by
        simpa [baseL, slotP, slotR, map_add, map_mul, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq, add_assoc] using hx)).1 l (by simpa using hl)
    have hf_base1 : ∀ x ∈ (base1 l₁ ^ n l₁).support,
        ∀ l, l ∉ ({l₁} : Finset (Fin h)) → x (l, 0) = 0 ∧ x (l, 1) = 0 := fun x hx l hl =>
      (support_slot_pow_subset l₁ P (n l₁) x (by simpa [base1, slotP] using hx)).1
        l (by simpa using hl)
    have hf_top : ∀ (k : ℕ), ∀ x ∈ (baseTop l₁ ^ k).support,
        ∀ l, l ∉ ({l₁} : Finset (Fin h)) → x (l, 0) = 0 ∧ x (l, 1) = 0 := fun k x hx l hl =>
      (support_slot_pow_subset l₁ (Polynomial.C a * Polynomial.X ^ D) k x (by
        simpa [baseTop, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          MvPolynomial.algebraMap_eq] using hx)).1 l (by simpa using hl)
    rw [coeff_mul_disjoint_slots' hdisj hf_full (hsupp_full s) e he_out']
    let e₁ : Fin h × Fin 2 →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ ({l₁} : Finset (Fin h)) then e v else 0
    let e₂ : Fin h × Fin 2 →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun v => if v.1 ∈ s then e v else 0
    have he₁_eq : ∀ i, e₁ (l₁, i) = e (l₁, i) := by intro i; simp [e₁]
    have he₁_out : ∀ l, l ∉ ({l₁} : Finset (Fin h)) → e₁ (l, 0) = 0 ∧ e₁ (l, 1) = 0 := by
      intro l hl
      exact ⟨by change (if l ∈ ({l₁} : Finset (Fin h)) then e (l, 0) else 0) = 0; exact ite_eq_right hl,
             by change (if l ∈ ({l₁} : Finset (Fin h)) then e (l, 1) else 0) = 0; exact ite_eq_right hl⟩
    have he₂_eq : ∀ l ∈ s, ∀ i, e₂ (l, i) = e (l, i) := by intro l hl i; simp [e₂, hl]
    have he₂_out : ∀ l, l ∉ s → e₂ (l, 0) = 0 ∧ e₂ (l, 1) = 0 := by
      intro l hl; simp [e₂, hl]
    have hsum_e : e₁ + e₂ = e := by
      ext ⟨l, i⟩
      change (if l ∈ ({l₁} : Finset (Fin h)) then e (l, i) else 0) +
        (if l ∈ s then e (l, i) else 0) = e (l, i)
      by_cases h1 : l = l₁
      · subst h1; simp [hl₁]
      · by_cases h2 : l ∈ s
        · simp [h1, h2]
        · have ho := he_out l (by simp [h1, h2])
          fin_cases i <;> simp [h1, h2, ho.1, ho.2]
    have hwt_e_split : Finsupp.weight (wD D) e =
        Finsupp.weight (wD D) e₁ + Finsupp.weight (wD D) e₂ := by rw [← hsum_e, map_add]
    have hsplit_top : ∀ (l₀ : Fin h) (hl₀ : l₀ ∈ insert l₁ s),
        (∏ l ∈ insert l₁ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
          (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) =
        (baseTop l₁ ^ (if l₁ = l₀ then n l₁ - 1 else n l₁)).coeff
          (if l₁ = l₀ then e₁ - (Finsupp.single (l₁, 1) d : Fin h × Fin 2 →₀ ℕ) else e₁) *
        (∏ l ∈ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
          (if l₁ = l₀ then e₂ else e₂ - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) := by
      intro l₀ hl₀
      rw [Finset.prod_insert hl₁]
      have hsub_out : ∀ l', l' ∉ ({l₁} : Finset (Fin h)) → l' ∉ s →
          (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) (l', 0) = 0 ∧
          (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) (l', 1) = 0 := by
        intro l' h1 h2
        have hne : l' ≠ l₀ := by
          rcases Finset.mem_insert.mp hl₀ with rfl | hls
          · simpa using h1
          · exact fun h' => h2 (h' ▸ hls)
        simp [he_out' l' h1 h2, hne]
      rw [coeff_mul_disjoint_slots' hdisj (hf_top _) (hsupp_top s _)
        (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) hsub_out]
      by_cases h1 : l₁ = l₀
      · subst h1
        simp only [ite_eq_left rfl]
        congr 2
        · ext ⟨l', i⟩
          change (if l' ∈ ({l₁} : Finset (Fin h)) then (e - (Finsupp.single (l₁, 1) d : Fin h × Fin 2 →₀ ℕ)) (l', i) else 0) =
            (e₁ - (Finsupp.single (l₁, 1) d : Fin h × Fin 2 →₀ ℕ)) (l', i)
          by_cases hl' : l' = l₁
          · subst hl'; fin_cases i <;> simp [e₁]
          · fin_cases i <;> simp [e₁, hl']
        · ext ⟨l', i⟩
          change (if l' ∈ s then (e - (Finsupp.single (l₁, 1) d : Fin h × Fin 2 →₀ ℕ)) (l', i) else 0) = e₂ (l', i)
          by_cases hl' : l' ∈ s
          · have hne : l' ≠ l₁ := fun h' => hl₁ (h' ▸ hl')
            simp [e₂, hl', hne]
          · simp [e₂, hl']
      · simp only [ite_eq_right h1]
        have hls : l₀ ∈ s := (Finset.mem_insert.mp hl₀).resolve_left (Ne.symm h1)
        congr 2
        · ext ⟨l', i⟩
          change (if l' ∈ ({l₁} : Finset (Fin h)) then (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) (l', i) else 0) =
            e₁ (l', i)
          by_cases hl' : l' = l₁
          · subst hl'; fin_cases i <;> simp [e₁, h1]
          · fin_cases i <;> simp [e₁, hl']
        · ext ⟨l', i⟩
          change (if l' ∈ s then (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) (l', i) else 0) =
            (e₂ - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) (l', i)
          by_cases hl' : l' ∈ s
          · simp [e₂, hl']
          · have hne : l' ≠ l₀ := fun h' => hl' (h' ▸ hls)
            fin_cases i <;> simp [e₂, hl', hne]
    -- Split on whether each factor's weight is within its maximum.
    by_cases he₁_le : Finsupp.weight (wD D) e₁ ≤ D * n l₁
    · by_cases he₂_le : Finsupp.weight (wD D) e₂ ≤ D * ∑ l ∈ s, n l
      · have hwt_e₁_ge : D * n l₁ ≤ Finsupp.weight (wD D) e₁ + (D - d) := by
          rw [Finset.sum_insert hl₁, Nat.mul_add] at hwt_ge; omega
        have hwt_e₂_ge : D * ∑ l ∈ s, n l ≤ Finsupp.weight (wD D) e₂ + (D - d) := by
          rw [Finset.sum_insert hl₁, Nat.mul_add] at hwt_ge; omega
        -- Expand slot l₁ via add_pow into w = 0, w = 1, and w ≥ 2.
        have hl1_expand :
            ((baseL l₁ + slotR l₁) ^ n l₁).coeff e₁ =
              (baseL l₁ ^ n l₁).coeff e₁ +
              if 1 ≤ n l₁ then (n l₁ : ℚ) * (baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ else 0 := by
          rw [add_comm (baseL l₁), add_pow, MvPolynomial.coeff_sum]
          have h0 : 0 ∈ Finset.range (n l₁ + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
          rw [← Finset.add_sum_erase _ _ h0]
          have ht0 : (slotR l₁ ^ 0 * baseL l₁ ^ (n l₁ - 0) * ((n l₁).choose 0 : PRing h)).coeff e₁ =
              (baseL l₁ ^ n l₁).coeff e₁ := by simp
          rw [ht0]; congr 1
          by_cases hn1 : 1 ≤ n l₁
          · rw [ite_eq_left hn1]
            have h1 : 1 ∈ (Finset.range (n l₁ + 1)).erase 0 :=
              Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
            rw [← Finset.add_sum_erase _ _ h1]
            have ht1 : (slotR l₁ ^ 1 * baseL l₁ ^ (n l₁ - 1) * ((n l₁).choose 1 : PRing h)).coeff e₁ =
                (n l₁ : ℚ) * (baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ := by
              rw [show ((n l₁).choose 1 : PRing h) = MvPolynomial.C (n l₁ : ℚ) by simp,
                mul_comm _ (MvPolynomial.C (n l₁ : ℚ)), MvPolynomial.coeff_C_mul, pow_one,
                mul_comm (slotR l₁)]
            rw [ht1]
            have hrest : ∑ w ∈ ((Finset.range (n l₁ + 1)).erase 0).erase 1,
                (slotR l₁ ^ w * baseL l₁ ^ (n l₁ - w) * ((n l₁).choose w : PRing h)).coeff e₁ = 0 := by
              refine Finset.sum_eq_zero fun w hw => ?_
              rcases Finset.mem_erase.mp hw with ⟨hw1, hw'⟩
              rcases Finset.mem_erase.mp hw' with ⟨hw0, hwr⟩
              have hw_le : w ≤ n l₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hwr)
              have hw_ge2 : 2 ≤ w := by omega
              rw [show ((n l₁).choose w : PRing h) = MvPolynomial.C ((n l₁).choose w : ℚ) by simp,
                mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul]
              have hz : (slotR l₁ ^ w * baseL l₁ ^ (n l₁ - w)).coeff e₁ = 0 := by
                by_contra hne
                rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _
                  (MvPolynomial.mem_support_iff.mpr hne)) with ⟨x, hx, y, hy, hxy⟩
                have hwx : Finsupp.weight (wD D) x ≤ w * d := by
                  have hpow_wt : ∀ (k : ℕ) (z : Fin h × Fin 2 →₀ ℕ),
                      z ∈ (slotR l₁ ^ k).support → Finsupp.weight (wD D) z ≤ k * d := by
                    intro k
                    induction k with
                    | zero =>
                      intro z hz
                      rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hz; simp [hz]
                    | succ k ihk =>
                      intro z hz
                      rw [pow_succ] at hz
                      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hz) with ⟨z1, hz1, z2, hz2, hz_eq⟩
                      rw [← hz_eq, map_add, Nat.succ_mul]
                      exact Nat.add_le_add (ihk z1 hz1) (hwt_slotR l₁ z2 hz2)
                  exact hpow_wt w x hx
                have hwy := hwt_baseL l₁ (n l₁ - w) y hy
                have hle : w * d ≤ w * D := Nat.mul_le_mul_left w (le_of_lt hdD)
                have h2d : 2 * (D - d) ≤ w * (D - d) := Nat.mul_le_mul_right _ hw_ge2
                have hwd : w * d + w * (D - d) = w * D := by
                  rw [← Nat.mul_add]; congr 1; omega
                have hadd : D * (n l₁ - w) + w * D = D * n l₁ := by
                  rw [mul_comm w D, ← Nat.mul_add]; congr 1; omega
                rw [← hxy, map_add] at hwt_e₁_ge
                omega
              rw [hz, mul_zero]
            rw [hrest, add_zero]
          · rw [ite_eq_right hn1]
            have hn0 : n l₁ = 0 := by omega
            simp [hn0]
        rw [hl1_expand, ih e₂ he₂_out hwt_e₂_ge, Finset.sum_insert hl₁]
        have hcross_zero : ∀ l₀ ∈ s,
            (if 1 ≤ n l₁ then (n l₁ : ℚ) * (baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ else 0) *
            (if 1 ≤ n l₀ ∧ d ≤ e₂ (l₀, 1) then
              (n l₀ : ℚ) * r.coeff d *
                (∏ l ∈ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
                  (e₂ - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ))
            else 0) = 0 := by
          intro l₀ hl₀
          by_cases hn1 : 1 ≤ n l₁
          · rw [ite_eq_left hn1]
            by_cases hc : 1 ≤ n l₀ ∧ d ≤ e₂ (l₀, 1)
            · rw [ite_eq_left hc]
              by_contra hne
              have hm1 := MvPolynomial.mem_support_iff.mpr
                (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
              have hm2 := MvPolynomial.mem_support_iff.mpr
                (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
              have hw1 : Finsupp.weight (wD D) e₁ ≤ D * (n l₁ - 1) + d := by
                rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm1) with ⟨x, hx, y, hy, hxy⟩
                rw [← hxy, map_add]; exact Nat.add_le_add (hwt_baseL l₁ (n l₁ - 1) x hx) (hwt_slotR l₁ y hy)
              have hw2 := weight_of_sub_single_mem_leading s D d hD a n l₀ hl₀ hc.1 e₂ hc.2 he₂_out hm2
              have hsn1 : 1 ≤ ∑ l ∈ s, n l :=
                le_trans hc.1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl₀)
              rw [Finset.sum_insert hl₁, Nat.mul_add] at hwt_ge
              have hD1 : D * (n l₁ - 1) + D = D * n l₁ := by
                rw [← Nat.mul_succ]; congr 1; omega
              have hD2 : D * (∑ l ∈ s, n l - 1) + D = D * ∑ l ∈ s, n l := by
                rw [← Nat.mul_succ]; congr 1; omega
              omega
            · simp [hc]
          · simp [hn1]
        have ht_00 :
            (baseL l₁ ^ n l₁).coeff e₁ *
              ((∏ l ∈ s, base1 l ^ n l).coeff e₂ * a ^ ∑ l ∈ s, (n l - e₂ (l, 0))) =
            (∏ l ∈ insert l₁ s, base1 l ^ n l).coeff e * a ^ ∑ l ∈ insert l₁ s, (n l - e (l, 0)) := by
          rw [Finset.prod_insert hl₁, Finset.sum_insert hl₁, pow_add,
            coeff_mul_disjoint_slots' hdisj hf_base1 (hsupp_base1 s) e he_out',
            coeff_baseL_pow l₁ P a (n l₁) e₁, he₁_eq 0]
          have hsum_e2 : ∑ l ∈ s, (n l - e₂ (l, 0)) = ∑ l ∈ s, (n l - e (l, 0)) :=
            Finset.sum_congr rfl fun l hl => by rw [he₂_eq l hl 0]
          rw [hsum_e2]; ring
        have ht_10 :
            (if 1 ≤ n l₁ then (n l₁ : ℚ) * (baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ else 0) *
              ((∏ l ∈ s, base1 l ^ n l).coeff e₂ * a ^ ∑ l ∈ s, (n l - e₂ (l, 0))) =
            if 1 ≤ n l₁ ∧ d ≤ e (l₁, 1) then
              (n l₁ : ℚ) * r.coeff d *
                (∏ l ∈ insert l₁ s, baseTop l ^ (if l = l₁ then n l - 1 else n l)).coeff
                  (e - (Finsupp.single (l₁, 1) d : Fin h × Fin 2 →₀ ℕ))
            else 0 := by
          by_cases hn1 : 1 ≤ n l₁
          · rw [ite_eq_left hn1]
            have hD1 : D * (n l₁ - 1) + D = D * n l₁ := by rw [← Nat.mul_succ]; congr 1; omega
            by_cases hd1e : d ≤ e (l₁, 1)
            · rw [ite_eq_left ⟨hn1, hd1e⟩, hsplit_top l₁ (Finset.mem_insert_self l₁ s)]
              simp only [↓reduceIte]
              have hprod_eq : ∏ l ∈ s, baseTop l ^ (if l = l₁ then n l - 1 else n l) =
                  ∏ l ∈ s, baseTop l ^ n l :=
                Finset.prod_congr rfl fun l hl => by simp [show l ≠ l₁ from fun h' => hl₁ (h' ▸ hl)]
              rw [hprod_eq]
              by_cases hw_exact : Finsupp.weight (wD D) e₁ = D * (n l₁ - 1) + d ∧
                  Finsupp.weight (wD D) e₂ = D * ∑ l ∈ s, n l
              · rw [hcoeff_single_w1 l₁ (n l₁ - 1) e₁ hw_exact.1, he₁_eq 1, ite_eq_left hd1e,
                  ← hcoeff_prod_baseL_scale s e₂ he₂_out,
                  hcoeff_prod_baseL_top s e₂ he₂_out hw_exact.2]
                dsimp only [baseTop]
                ring
              · have hlhs : (baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ *
                    (∏ l ∈ s, base1 l ^ n l).coeff e₂ = 0 := by
                  by_contra hne
                  have hm1 := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
                  have hw1 : Finsupp.weight (wD D) e₁ ≤ D * (n l₁ - 1) + d := by
                    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm1) with ⟨x, hx, y, hy, hxy⟩
                    rw [← hxy, map_add]; exact Nat.add_le_add (hwt_baseL l₁ (n l₁ - 1) x hx) (hwt_slotR l₁ y hy)
                  rw [Finset.sum_insert hl₁, Nat.mul_add] at hwt_ge
                  exact hw_exact ⟨by omega, by omega⟩
                have hrhs : (baseTop l₁ ^ (n l₁ - 1)).coeff (e₁ - (Finsupp.single (l₁, 1) d : Fin h × Fin 2 →₀ ℕ)) *
                    (∏ l ∈ s, baseTop l ^ n l).coeff e₂ = 0 := by
                  by_contra hne
                  have hm1 := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
                  have hm2 := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
                  have hw1 := weight_of_sub_single_mem_leading {l₁} D d hD a n l₁
                    (Finset.mem_singleton_self l₁) hn1 e₁ (by rw [he₁_eq 1]; exact hd1e) he₁_out
                    (by simpa using hm1)
                  have hw2 := weight_of_mem_prod_slot_leading s D hD a n e₂ he₂_out hm2
                  simp at hw1
                  exact hw_exact ⟨hw1, hw2⟩
                rw [show (n l₁ : ℚ) * (baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ *
                    ((∏ l ∈ s, base1 l ^ n l).coeff e₂ * a ^ (∑ l ∈ s, (n l - e₂ (l, 0)))) =
                    (n l₁ : ℚ) * a ^ (∑ l ∈ s, (n l - e₂ (l, 0))) *
                      ((baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ * (∏ l ∈ s, base1 l ^ n l).coeff e₂)
                    by ring, hlhs, mul_zero]
                simp only [mul_assoc]
                rw [hrhs, mul_zero, mul_zero]
            · rw [ite_eq_right (fun hc => hd1e hc.2)]
              by_cases hw1 : Finsupp.weight (wD D) e₁ = D * (n l₁ - 1) + d
              · rw [hcoeff_single_w1 l₁ (n l₁ - 1) e₁ hw1, he₁_eq 1, ite_eq_right hd1e]; simp
              · have hz : (baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ = 0 := by
                  by_contra hne
                  have hm1 := MvPolynomial.mem_support_iff.mpr hne
                  have hw1_le : Finsupp.weight (wD D) e₁ ≤ D * (n l₁ - 1) + d := by
                    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm1) with ⟨x, hx, y, hy, hxy⟩
                    rw [← hxy, map_add]; exact Nat.add_le_add (hwt_baseL l₁ (n l₁ - 1) x hx) (hwt_slotR l₁ y hy)
                  rw [Finset.sum_insert hl₁, Nat.mul_add] at hwt_ge
                  omega
                simp [hz]
          · simp [hn1]
        have ht_01 : ∀ l₀ ∈ s,
            (baseL l₁ ^ n l₁).coeff e₁ *
              (if 1 ≤ n l₀ ∧ d ≤ e₂ (l₀, 1) then
                (n l₀ : ℚ) * r.coeff d *
                  (∏ l ∈ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
                    (e₂ - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ))
              else 0) =
            if 1 ≤ n l₀ ∧ d ≤ e (l₀, 1) then
              (n l₀ : ℚ) * r.coeff d *
                (∏ l ∈ insert l₁ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
                  (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ))
            else 0 := by
          intro l₀ hl₀
          have hne : l₁ ≠ l₀ := fun h' => hl₁ (h' ▸ hl₀)
          rw [he₂_eq l₀ hl₀ 1]
          by_cases hc : 1 ≤ n l₀ ∧ d ≤ e (l₀, 1)
          · rw [ite_eq_left hc, ite_eq_left hc, hsplit_top l₀ (Finset.mem_insert_of_mem hl₀)]
            simp only [hne, ↓reduceIte]
            by_cases hw_exact : Finsupp.weight (wD D) e₁ = D * n l₁
            · rw [coeff_baseL_pow_top l₁ D hD a P hPdeg hPtop (n l₁) e₁ hw_exact]
              dsimp only [baseTop]
              ring
            · have hz2 : (∏ l ∈ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
                  (e₂ - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) = 0 := by
                by_contra hne2
                have hw2 := weight_of_sub_single_mem_leading s D d hD a n l₀ hl₀ hc.1 e₂
                  (by rw [he₂_eq l₀ hl₀ 1]; exact hc.2) he₂_out (MvPolynomial.mem_support_iff.mpr hne2)
                have hsn1 : 1 ≤ ∑ l ∈ s, n l :=
                  le_trans hc.1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl₀)
                have hD2 : D * (∑ l ∈ s, n l - 1) + D = D * ∑ l ∈ s, n l := by
                  rw [← Nat.mul_succ]; congr 1; omega
                rw [Finset.sum_insert hl₁, Nat.mul_add] at hwt_ge
                omega
              rw [hz2, mul_zero, mul_zero, mul_zero, mul_zero]
          · simp [hc]
        calc ((baseL l₁ ^ n l₁).coeff e₁ +
              if 1 ≤ n l₁ then (n l₁ : ℚ) * (baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ else 0) *
              ((∏ l ∈ s, base1 l ^ n l).coeff e₂ * a ^ ∑ l ∈ s, (n l - e₂ (l, 0)) +
                ∑ l₀ ∈ s, if 1 ≤ n l₀ ∧ d ≤ e₂ (l₀, 1) then
                  (n l₀ : ℚ) * r.coeff d *
                    (∏ l ∈ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
                      (e₂ - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) else 0)
            = (baseL l₁ ^ n l₁).coeff e₁ *
                ((∏ l ∈ s, base1 l ^ n l).coeff e₂ * a ^ ∑ l ∈ s, (n l - e₂ (l, 0))) +
              (if 1 ≤ n l₁ then (n l₁ : ℚ) * (baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ else 0) *
                ((∏ l ∈ s, base1 l ^ n l).coeff e₂ * a ^ ∑ l ∈ s, (n l - e₂ (l, 0))) +
              ∑ l₀ ∈ s, (baseL l₁ ^ n l₁).coeff e₁ *
                (if 1 ≤ n l₀ ∧ d ≤ e₂ (l₀, 1) then
                  (n l₀ : ℚ) * r.coeff d *
                    (∏ l ∈ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
                      (e₂ - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) else 0) +
              ∑ l₀ ∈ s, (if 1 ≤ n l₁ then (n l₁ : ℚ) * (baseL l₁ ^ (n l₁ - 1) * slotR l₁).coeff e₁ else 0) *
                (if 1 ≤ n l₀ ∧ d ≤ e₂ (l₀, 1) then
                  (n l₀ : ℚ) * r.coeff d *
                    (∏ l ∈ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
                      (e₂ - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) else 0) := by
                rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]; ring
          _ = _ := by
              rw [ht_00, ht_10, Finset.sum_congr rfl ht_01, Finset.sum_eq_zero hcross_zero, add_zero]
              dsimp only [base1, baseTop, slotP]
              simp only [add_assoc]
              congr 1
              · rw [Finset.sum_insert hl₁]
              · rw [Finset.sum_insert hl₁]
      · -- weight e₂ > D * ∑ l ∈ s, n l: every term on both sides vanishes.
        have hz_full : (∏ l ∈ s, (baseL l + slotR l) ^ n l).coeff e₂ = 0 := by
          by_contra hne; exact he₂_le (hwt_prod_full s e₂ (MvPolynomial.mem_support_iff.mpr hne))
        have hz_b1 : (∏ l ∈ insert l₁ s, base1 l ^ n l).coeff e = 0 := by
          rw [Finset.prod_insert hl₁, coeff_mul_disjoint_slots' hdisj hf_base1 (hsupp_base1 s) e he_out']
          have hz2 : (∏ l ∈ s, base1 l ^ n l).coeff e₂ = 0 := by
            by_contra hne; exact he₂_le (hwt_base1 s e₂ (MvPolynomial.mem_support_iff.mpr hne))
          simp [e₂, hz2]
        have hz_w1 : ∀ l₀ ∈ insert l₁ s,
            (if 1 ≤ n l₀ ∧ d ≤ e (l₀, 1) then
              (n l₀ : ℚ) * r.coeff d *
                (∏ l ∈ insert l₁ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
                  (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ))
            else 0) = 0 := by
          intro l₀ hl₀
          by_cases hc : 1 ≤ n l₀ ∧ d ≤ e (l₀, 1)
          · rw [ite_eq_left hc, hsplit_top l₀ hl₀]
            by_cases h1 : l₁ = l₀
            · subst h1
              have hz2 : (∏ l ∈ s, baseTop l ^ (if l = l₁ then n l - 1 else n l)).coeff e₂ = 0 := by
                by_contra hne
                have hprod_eq : ∏ l ∈ s, baseTop l ^ (if l = l₁ then n l - 1 else n l) =
                    ∏ l ∈ s, baseTop l ^ n l :=
                  Finset.prod_congr rfl fun l hl => by simp [show l ≠ l₁ from fun h' => hl₁ (h' ▸ hl)]
                rw [hprod_eq] at hne
                exact he₂_le (le_of_eq (weight_of_mem_prod_slot_leading s D hD a n e₂ he₂_out
                  (MvPolynomial.mem_support_iff.mpr hne)))
              simp only [↓reduceIte]; rw [hz2, mul_zero, mul_zero]
            · simp only [h1, ↓reduceIte]
              have hls : l₀ ∈ s := (Finset.mem_insert.mp hl₀).resolve_left (Ne.symm h1)
              have hz2 : (∏ l ∈ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
                  (e₂ - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) = 0 := by
                by_contra hne
                have hw2 := weight_of_sub_single_mem_leading s D d hD a n l₀ hls hc.1 e₂
                  (by rw [he₂_eq l₀ hls 1]; exact hc.2) he₂_out (MvPolynomial.mem_support_iff.mpr hne)
                have hsn1 : 1 ≤ ∑ l ∈ s, n l :=
                  le_trans hc.1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hls)
                have hD2 : D * (∑ l ∈ s, n l - 1) + D = D * ∑ l ∈ s, n l := by
                  rw [← Nat.mul_succ]; congr 1; omega
                omega
              rw [hz2, mul_zero, mul_zero]
          · simp [hc]
        rw [hz_full, mul_zero, hz_b1, zero_mul, zero_add, Finset.sum_eq_zero hz_w1]
    · -- weight e₁ > D * n l₁: every term on both sides vanishes.
      have hz_full : ((baseL l₁ + slotR l₁) ^ n l₁).coeff e₁ = 0 := by
        by_contra hne
        exact he₁_le (weight_slot_pow_le l₁ D (Polynomial.C a * P + r) hdeg_add (n l₁) e₁ (by
          simpa [baseL, slotP, slotR, map_add, map_mul, Polynomial.aeval_C,
            MvPolynomial.algebraMap_eq, add_assoc] using MvPolynomial.mem_support_iff.mpr hne))
      have hz_b1 : (∏ l ∈ insert l₁ s, base1 l ^ n l).coeff e = 0 := by
        rw [Finset.prod_insert hl₁, coeff_mul_disjoint_slots' hdisj hf_base1 (hsupp_base1 s) e he_out']
        have hz1 : (base1 l₁ ^ n l₁).coeff e₁ = 0 := by
          by_contra hne
          exact he₁_le (weight_slot_pow_le l₁ D P (le_of_eq hPdeg) (n l₁) e₁ (by
            simpa [base1, slotP] using MvPolynomial.mem_support_iff.mpr hne))
        have he1_def : (Finsupp.equivFunOnFinite.symm fun v =>
            if v.1 ∈ ({l₁} : Finset (Fin h)) then e v else 0) = e₁ := rfl
        rw [he1_def, hz1, zero_mul]
      have hz_w1 : ∀ l₀ ∈ insert l₁ s,
          (if 1 ≤ n l₀ ∧ d ≤ e (l₀, 1) then
            (n l₀ : ℚ) * r.coeff d *
              (∏ l ∈ insert l₁ s, baseTop l ^ (if l = l₀ then n l - 1 else n l)).coeff
                (e - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ))
          else 0) = 0 := by
        intro l₀ hl₀
        by_cases hc : 1 ≤ n l₀ ∧ d ≤ e (l₀, 1)
        · rw [ite_eq_left hc, hsplit_top l₀ hl₀]
          by_cases h1 : l₁ = l₀
          · subst h1; simp only [ite_eq_left rfl]
            have hz1 : (baseTop l₁ ^ (n l₁ - 1)).coeff (e₁ - (Finsupp.single (l₁, 1) d : Fin h × Fin 2 →₀ ℕ)) = 0 := by
              by_contra hne
              have hw1 := weight_of_sub_single_mem_leading {l₁} D d hD a n l₁
                (Finset.mem_singleton_self l₁) hc.1 e₁ (by rw [he₁_eq 1]; exact hc.2) he₁_out
                (by simpa using MvPolynomial.mem_support_iff.mpr hne)
              simp at hw1
              have hD1 : D * (n l₁ - 1) + D = D * n l₁ := by
                rw [← Nat.mul_succ]; congr 1; have := hc.1; omega
              omega
            simp [hz1]
          · simp only [ite_eq_right h1]
            have hz1 : (baseTop l₁ ^ n l₁).coeff e₁ = 0 := by
              by_contra hne
              exact he₁_le (le_of_eq (weight_of_mem_prod_slot_leading {l₁} D hD a n e₁ he₁_out
                (by simpa using MvPolynomial.mem_support_iff.mpr hne)))
            simp [hz1]
        · simp [hc]
      rw [hz_full, zero_mul, hz_b1, zero_mul, zero_add, Finset.sum_eq_zero hz_w1]

/-- Coefficient extraction for the inductive step of `star_pencil`:
given `b_j = A + α_j P + r_j` with `P` monic of degree `D`, `deg r_j ≤ d` (`1 ≤ d < D`),
`β_j = [t^d] r_j`, and a nonzero degree-`(N−2)` monomial `ρ` of `H`, we have
`∑_j w_j β_j α_j^e = 0` for all `e ≤ N − 3`. -/
private lemma star_pencil_coeff_eq_zero {N D d : ℕ} (hN : 3 ≤ N) (hD : 1 ≤ D)
    (hd1 : 1 ≤ d) (hdD : d < D)
    (α : Fin N → ℚ) (hα : Function.Injective α)
    (P : ℚ[X]) (hPdeg : P.natDegree = D) (hPtop : P.coeff D = 1)
    (r : Fin N → ℚ[X]) (hrdeg : ∀ j, (r j).natDegree ≤ d)
    (R : Fin N → MvPolynomial (Fin h) ℚ) (hdeg : ∀ j, (R j).totalDegree ≤ N - 2)
    (H : MvPolynomial (Fin h) ℚ)
    (hH : ∀ j, MvPolynomial.homogeneousComponent (N - 2) (R j) = lagW Finset.univ α j • H)
    (hrel : polSum Finset.univ (fun j => Polynomial.C (α j) * P + r j) h R = 0)
    (ρ : Fin h →₀ ℕ) (hρdeg : ρ.degree = N - 2) (hρne : H.coeff ρ ≠ 0) :
    ∀ e : ℕ, e + 3 ≤ N → ∑ j : Fin N, lagW Finset.univ α j * (r j).coeff d * α j ^ e = 0 := by
  have hρ_pos : 1 ≤ ρ.degree := by omega
  have hex_slot : ∃ lstar : Fin h, 1 ≤ ρ lstar := by
    by_contra hall; push Not at hall
    have h0 : ρ.degree = 0 := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.sum_eq_zero fun l _ => Nat.lt_one_iff.mp (hall l)
    omega
  rcases hex_slot with ⟨lstar, hlstar⟩
  intro e he
  let ρ' : Fin h →₀ ℕ := ρ - Finsupp.single lstar 1
  have hρ'_deg : ρ'.degree = N - 3 := by
    have hsum : ρ.degree = ρ'.degree + 1 := by
      simp only [Finsupp.degree_eq_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lstar),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ lstar)]
      have hrest : ∑ l ∈ Finset.univ.erase lstar, ρ' l = ∑ l ∈ Finset.univ.erase lstar, ρ l :=
        Finset.sum_congr rfl fun l hl => by
          simp [ρ', Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hl)]
      have hls : ρ' lstar = ρ lstar - 1 := by simp [ρ']
      rw [hrest, hls]; omega
    omega
  rcases exists_le_finsupp_degree_eq ρ' e (by omega) with ⟨σ, hσ_le, hσ_deg⟩
  let mY : Fin h → ℕ := fun l => ρ' l - σ l
  let mT : Fin h → ℕ := fun l => if l = lstar then D * σ l + d else D * σ l
  let mstar : Fin h × Fin 2 →₀ ℕ := monomYT mY mT
  have hmstar_ydeg : ydeg mstar = N - 3 - e := by
    have hsum : ∑ l : Fin h, (ρ' l - σ l) + ∑ l : Fin h, σ l = ∑ l : Fin h, ρ' l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => Nat.sub_add_cancel (hσ_le l)
    have h1 : ∑ l : Fin h, σ l = e := by simpa [Finsupp.degree_eq_sum] using hσ_deg
    have h2 : ∑ l : Fin h, ρ' l = N - 3 := by simpa [Finsupp.degree_eq_sum] using hρ'_deg
    simp only [ydeg, mstar, monomYT_apply_zero, mY]; omega
  have hmstar_tdeg : tdeg mstar = D * e + d := by
    simp only [tdeg, mstar, monomYT_apply_one, mT]
    have hsplit : ∑ l : Fin h, (if l = lstar then D * σ l + d else D * σ l) =
        (∑ l : Fin h, D * σ l) + d := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lstar),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ lstar), ite_eq_left rfl]
      have hrest : ∑ l ∈ Finset.univ.erase lstar,
          (if l = lstar then D * σ l + d else D * σ l) =
          ∑ l ∈ Finset.univ.erase lstar, D * σ l :=
        Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
      rw [hrest]; omega
    rw [hsplit, ← Finset.mul_sum]
    have h1 : ∑ l : Fin h, σ l = e := by simpa [Finsupp.degree_eq_sum] using hσ_deg
    rw [h1]
  have hmstar_wt : Finsupp.weight (wD D) mstar = D * (N - 3) + d := by
    rw [weight_wD, hmstar_ydeg, hmstar_tdeg]
    have : D * (N - 3 - e) + D * e = D * (N - 3) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  let slotP (l : Fin h) : PRing h := Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) P
  let slotR (l : Fin h) (q : ℚ[X]) : PRing h := Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) q
  let baseL (a : ℚ) (l : Fin h) : PRing h := MvPolynomial.X (l, 0) + MvPolynomial.C a * slotP l
  have hslot_eq : ∀ (a : ℚ) (q : ℚ[X]) (l : Fin h),
      shiftHom h (Polynomial.C a * P + q) (MvPolynomial.X (l, 0)) = baseL a l + slotR l q := by
    intro a q l
    simp only [shiftHom_X_left, map_add, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
      baseL, slotP, slotR]; ring
  have hsum_zero : ∑ j : Fin N,
      (shiftHom h (Polynomial.C (α j) * P + r j) (embedY h (R j))).coeff mstar = 0 := by
    have h0 := congrArg (fun p : PRing h => p.coeff mstar) hrel
    rw [polSum_eq_sum_shift, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at h0
    exact h0
  have hcoeff_R_eq : ∀ (j : Fin N) (k : Fin h →₀ ℕ),
      (shiftHom h (Polynomial.C (α j) * P + r j)
        (embedY h (MvPolynomial.monomial k ((R j).coeff k)))).coeff mstar =
        (R j).coeff k *
          (∏ l : Fin h, (baseL (α j) l + slotR l (r j)) ^ k l).coeff mstar := by
    intro j k
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      map_mul, map_mul, map_prod, map_prod]
    have hC : shiftHom h (Polynomial.C (α j) * P + r j)
        (embedY h (MvPolynomial.C ((R j).coeff k))) = MvPolynomial.C ((R j).coeff k) := by
      simp [embedY]
    rw [hC, MvPolynomial.coeff_C_mul]
    congr 1
    have hprod_eq : (∏ l : Fin h, shiftHom h (Polynomial.C (α j) * P + r j)
        (embedY h (MvPolynomial.X l ^ k l))) =
        ∏ l : Fin h, (baseL (α j) l + slotR l (r j)) ^ k l := by
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_pow, map_pow, show embedY h (MvPolynomial.X l) = MvPolynomial.X (l, 0) by
        simp [embedY], hslot_eq]
    exact congrArg (fun p : PRing h => p.coeff mstar) hprod_eq
  let K : ℚ := (ρ lstar : ℚ) * ((ρ lstar - 1).choose (σ lstar) : ℚ) *
    ∏ l ∈ Finset.univ.erase lstar, ((ρ l).choose (σ l) : ℚ)
  have hK : K ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Nat.cast_ne_zero.mpr (by omega)
    · have hσ_ls : σ lstar ≤ ρ lstar - 1 := by simpa [ρ'] using hσ_le lstar
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos hσ_ls).ne'
    · refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
      have hσ_l : σ l ≤ ρ l := by
        have := hσ_le l
        simpa [ρ', Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hl)] using this
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos hσ_l).ne'
  have hprod_eval : ∀ (j : Fin N) (k : Fin h →₀ ℕ), k.degree ≤ N - 2 →
      (∏ l : Fin h, (baseL (α j) l + slotR l (r j)) ^ k l).coeff mstar =
        (∏ l : Fin h, baseL 1 l ^ k l).coeff mstar * α j ^ (k.degree - (N - 3 - e)) +
        if k = ρ then K * (r j).coeff d * α j ^ e else 0 := by
    intro j k hkdeg
    by_cases hk_eq : k.degree = N - 2
    · have hwt_ge : D * ∑ l : Fin h, k l ≤ Finsupp.weight (wD D) mstar + (D - d) := by
        have hks : ∑ l : Fin h, k l = N - 2 := by simpa [Finsupp.degree_eq_sum] using hk_eq
        rw [hks, hmstar_wt]
        have hN2 : N - 2 = (N - 3) + 1 := by omega
        rw [hN2, Nat.mul_succ]; omega
      have hdecomp := coeff_prod_base_add_rem Finset.univ D d hD hd1 hdD (α j) P (r j)
        hPdeg hPtop (hrdeg j) (fun l => k l) mstar (fun _ h' => absurd (Finset.mem_univ _) h') hwt_ge
      have hl0_eval : ∀ l₀ ∈ (Finset.univ : Finset (Fin h)),
          (if 1 ≤ k l₀ ∧ d ≤ mstar (l₀, 1) then
            (k l₀ : ℚ) * (r j).coeff d *
              (∏ l : Fin h, (MvPolynomial.X (l, 0) +
                MvPolynomial.C (α j) * (MvPolynomial.X (l, 1) : PRing h) ^ D : PRing h) ^
                  (if l = l₀ then k l - 1 else k l)).coeff (mstar - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ))
          else 0) =
          if l₀ = lstar ∧ k = ρ then K * (r j).coeff d * α j ^ e else 0 := by
        intro l₀ _
        by_cases hls : l₀ = lstar
        · subst l₀
          have hd_le : d ≤ mstar (lstar, 1) := by simp [mstar, monomYT_apply_one, mT]
          rw [coeff_prod_slot_leading Finset.univ D hD (α j)
            (fun l => if l = lstar then k l - 1 else k l) (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ))
            (fun _ h' => absurd (Finset.mem_univ _) h')]
          have hcond : (∀ l ∈ (Finset.univ : Finset (Fin h)),
              D ∣ (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 1) ∧
              (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 0) +
                (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 1) / D =
                if l = lstar then k l - 1 else k l) ∧ 1 ≤ k lstar ↔ k = ρ := by
            constructor
            · rintro ⟨hall, hkls⟩
              ext l
              have hl := (hall l (Finset.mem_univ l)).2
              by_cases heq : l = lstar
              · subst l
                have he0 : (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (lstar, 0) =
                    ρ' lstar - σ lstar := by
                  simp [mstar, monomYT_apply_zero, mY,
                    Finsupp.single_eq_of_ne (show (lstar, 0) ≠ (lstar, 1) by intro hx; cases hx)]
                have he1 : (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (lstar, 1) =
                    D * σ lstar := by
                  simp [mstar, monomYT_apply_one, mT]
                rw [ite_eq_left rfl, he0, he1, Nat.mul_div_cancel_left _ (by omega)] at hl
                have := hσ_le lstar
                have : ρ' lstar = ρ lstar - 1 := by simp [ρ']
                omega
              · have he0 : (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 0) =
                    ρ' l - σ l := by
                  simp [mstar, monomYT_apply_zero, mY,
                    Finsupp.single_eq_of_ne (show (l, 0) ≠ (lstar, 1) by intro hx; cases hx)]
                have he1 : (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 1) =
                    D * σ l := by
                  simp [mstar, monomYT_apply_one, mT, heq,
                    Finsupp.single_eq_of_ne (show (l, 1) ≠ (lstar, 1) by
                      intro hx; exact heq (Prod.mk.inj hx).1)]
                rw [ite_eq_right heq, he0, he1, Nat.mul_div_cancel_left _ (by omega)] at hl
                have := hσ_le l
                have : ρ' l = ρ l := by simp [ρ', Finsupp.single_eq_of_ne heq]
                omega
            · rintro hkρ
              subst k
              refine ⟨fun l _ => ?_, hlstar⟩
              by_cases heq : l = lstar
              · subst l
                have he0 : (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (lstar, 0) =
                    ρ' lstar - σ lstar := by
                  simp [mstar, monomYT_apply_zero, mY,
                    Finsupp.single_eq_of_ne (show (lstar, 0) ≠ (lstar, 1) by intro hx; cases hx)]
                have he1 : (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (lstar, 1) =
                    D * σ lstar := by
                  simp [mstar, monomYT_apply_one, mT]
                rw [ite_eq_left rfl, he0, he1, Nat.mul_div_cancel_left _ (by omega)]
                have := hσ_le lstar
                have : ρ' lstar = ρ lstar - 1 := by simp [ρ']
                exact ⟨dvd_mul_right D _, by omega⟩
              · have he0 : (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 0) =
                    ρ' l - σ l := by
                  simp [mstar, monomYT_apply_zero, mY,
                    Finsupp.single_eq_of_ne (show (l, 0) ≠ (lstar, 1) by intro hx; cases hx)]
                have he1 : (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 1) =
                    D * σ l := by
                  simp [mstar, monomYT_apply_one, mT, heq,
                    Finsupp.single_eq_of_ne (show (l, 1) ≠ (lstar, 1) by
                      intro hx; exact heq (Prod.mk.inj hx).1)]
                rw [ite_eq_right heq, he0, he1, Nat.mul_div_cancel_left _ (by omega)]
                have := hσ_le l
                have : ρ' l = ρ l := by simp [ρ', Finsupp.single_eq_of_ne heq]
                exact ⟨dvd_mul_right D _, by omega⟩
          by_cases hkρ : k = ρ
          · rcases hcond.mpr hkρ with ⟨hall, hkls⟩
            rw [ite_eq_left ⟨hkls, hd_le⟩, ite_eq_left hall, ite_eq_left ⟨rfl, hkρ⟩]
            subst k
            have hprod :
                ∏ l : Fin h,
                  (((if l = lstar then ρ l - 1 else ρ l).choose
                    ((mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 1) / D) : ℚ) *
                    α j ^ ((mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 1) / D)) =
                (((ρ lstar - 1).choose (σ lstar) : ℚ) *
                  ∏ l ∈ Finset.univ.erase lstar, ((ρ l).choose (σ l) : ℚ)) * α j ^ e := by
              have hdiv : ∀ l : Fin h, (mstar - (Finsupp.single (lstar, 1) d : Fin h × Fin 2 →₀ ℕ)) (l, 1) / D = σ l := by
                intro l
                by_cases heq : l = lstar
                · subst l; simp [mstar, monomYT_apply_one, mT]; exact Nat.mul_div_cancel_left _ (by omega)
                · simp [mstar, monomYT_apply_one, mT, heq]; exact Nat.mul_div_cancel_left _ (by omega)
              simp_rw [hdiv, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
              congr 1
              · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lstar), ite_eq_left rfl]
                congr 1
                exact Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
              · have : ∑ l : Fin h, σ l = e := by simpa [Finsupp.degree_eq_sum] using hσ_deg
                rw [this]
            rw [hprod]; simp only [K]; ring
          · by_cases hkls : 1 ≤ k lstar
            · rw [ite_eq_left ⟨hkls, hd_le⟩, ite_eq_right (fun hall => hkρ (hcond.mp ⟨hall, hkls⟩)),
                ite_eq_right (fun hc => hkρ hc.2), mul_zero]
            · rw [ite_eq_right (fun hc => hkls hc.1), ite_eq_right (fun hc => hkρ hc.2)]
        · by_cases hc : 1 ≤ k l₀ ∧ d ≤ mstar (l₀, 1)
          · rw [ite_eq_left hc,
              coeff_prod_slot_leading Finset.univ D hD (α j)
                (fun l => if l = l₀ then k l - 1 else k l) (mstar - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ))
                (fun _ h' => absurd (Finset.mem_univ _) h')]
            have hnot_dvd : ¬ D ∣ (mstar - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) (lstar, 1) := by
              have hval : (mstar - (Finsupp.single (l₀, 1) d : Fin h × Fin 2 →₀ ℕ)) (lstar, 1) = D * σ lstar + d := by
                simp [mstar, monomYT_apply_one, mT, Ne.symm hls]
              rw [hval]
              rintro ⟨q, hq⟩
              have hmod := congrArg (· % D) hq
              rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hdD] at hmod
              omega
            rw [ite_eq_right (fun hall => hnot_dvd (hall lstar (Finset.mem_univ lstar)).1),
              ite_eq_right (fun hc' => hls hc'.1), mul_zero]
          · rw [ite_eq_right hc, ite_eq_right (fun hc' => hls hc'.1)]
      rw [hdecomp]
      have hsum_eq : ∑ l₀ : Fin h,
          (if l₀ = lstar ∧ k = ρ then K * (r j).coeff d * α j ^ e else 0) =
          if k = ρ then K * (r j).coeff d * α j ^ e else 0 := by
        rw [Finset.sum_eq_single lstar]
        · simp
        · intro l₀ _ hl₀; simp [hl₀]
        · intro h'; exact absurd (Finset.mem_univ lstar) h'
      rw [Finset.sum_congr rfl hl0_eval, hsum_eq]
      by_cases hbase : (∏ l : Fin h, baseL 1 l ^ k l).coeff mstar = 0
      · simp [hbase, show (∏ l : Fin h, (MvPolynomial.X (l, 0) +
          Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) P : PRing h) ^ k l).coeff mstar = 0
          by simpa [baseL, slotP] using hbase]
      · have hsub : ∀ (t : Finset (Fin h)) (m : Fin h × Fin 2 →₀ ℕ),
            m ∈ (∏ i ∈ t, baseL 1 i ^ k i).support → ∀ i ∈ t, m (i, 0) ≤ k i := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _ _ _ hi; exact absurd hi (Finset.notMem_empty _)
          | @insert a t ha iht =>
            intro m hm i hi
            rw [Finset.prod_insert ha] at hm
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨x, hx, y, hy, rfl⟩
            rcases Finset.mem_insert.mp hi with rfl | hit
            · have hy0 := (support_prod_slot_pow_subset t (fun _ => P) (fun i => k i) y
                (by simpa [baseL, slotP] using hy) i ha).1
              have hx0 := (support_slot_pow_subset i P (k i) x (by simpa [baseL, slotP] using hx)).2.1
              simp [hy0, hx0]
            · have hx0 := (support_slot_pow_subset a P (k a) x
                (by simpa [baseL, slotP] using hx)).1 i (fun h' => ha (h' ▸ hit))
              have hy0 := iht y hy i hit
              simp [hx0.1, hy0]
        have hall : ∀ l : Fin h, mstar (l, 0) ≤ k l := fun l =>
          hsub Finset.univ mstar (MvPolynomial.mem_support_iff.mpr hbase) l (Finset.mem_univ l)
        have hsum_base : ∑ l : Fin h, (k l - mstar (l, 0)) = k.degree - (N - 3 - e) := by
          have hadd : ∑ l : Fin h, (k l - mstar (l, 0)) + ∑ l : Fin h, mstar (l, 0) =
              ∑ l : Fin h, k l := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ => Nat.sub_add_cancel (hall l)
          have h1 : ∑ l : Fin h, mstar (l, 0) = N - 3 - e := hmstar_ydeg
          have h2 : ∑ l : Fin h, k l = k.degree := by simp [Finsupp.degree_eq_sum]
          omega
        rw [show (∏ l : Fin h, (MvPolynomial.X (l, 0) +
            Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) P : PRing h) ^ k l).coeff mstar =
            (∏ l : Fin h, baseL 1 l ^ k l).coeff mstar by simp [baseL, slotP], hsum_base]
    · have hk_le : k.degree ≤ N - 3 := by omega
      have hne_ρ : k ≠ ρ := by rintro rfl; omega
      have hwt_lt : ∀ (q : ℚ[X]), q.natDegree ≤ D →
          (∏ l : Fin h, (MvPolynomial.X (l, 0) +
            Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) q : PRing h) ^ k l).coeff mstar = 0 := by
        intro q hq; by_contra hne
        have hwm := weight_prod_slot_pow_le Finset.univ D (fun _ => q) (fun _ _ => hq) (fun l => k l)
          mstar (MvPolynomial.mem_support_iff.mpr hne)
        have hks : ∑ l : Fin h, k l = k.degree := by simp [Finsupp.degree_eq_sum]
        rw [hks, hmstar_wt] at hwm
        have := Nat.mul_le_mul_left D hk_le; omega
      have hlhs : (∏ l : Fin h, (baseL (α j) l + slotR l (r j)) ^ k l).coeff mstar = 0 := by
        have := hwt_lt (Polynomial.C (α j) * P + r j) (le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hPdeg))
            (le_trans (hrdeg j) (le_of_lt hdD))))
        simpa [baseL, slotP, slotR, map_add, map_mul, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq, add_assoc] using this
      have hrhs : (∏ l : Fin h, baseL 1 l ^ k l).coeff mstar = 0 := by
        have := hwt_lt P (le_of_eq hPdeg); simpa [baseL, slotP] using this
      simp [hlhs, hrhs, hne_ρ]
  let S : Finset (Fin h →₀ ℕ) := insert ρ (Finset.univ.biUnion fun j => (R j).support)
  have hsum_swap :
      ∑ k ∈ S, ∑ j : Fin N,
        (R j).coeff k *
          ((∏ l : Fin h, baseL 1 l ^ k l).coeff mstar * α j ^ (k.degree - (N - 3 - e)) +
           if k = ρ then K * (r j).coeff d * α j ^ e else 0) = 0 := by
    rw [Finset.sum_comm]
    refine (Eq.trans ?_ hsum_zero)
    refine Finset.sum_congr rfl fun j _ => ?_
    have hRj : R j = ∑ k ∈ S, MvPolynomial.monomial k ((R j).coeff k) := by
      conv_lhs => rw [(R j).as_sum]
      exact Finset.sum_subset (s₁ := (R j).support) (s₂ := S)
        (fun k hk => Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hk⟩))
        (fun k _ hnot => by simp [MvPolynomial.notMem_support_iff.mp hnot])
    conv_rhs => rw [hRj, map_sum, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ (R j).support
    · rw [hcoeff_R_eq j k, hprod_eval j k (le_trans (MvPolynomial.le_totalDegree hk) (hdeg j))]
    · rw [MvPolynomial.notMem_support_iff.mp hk, zero_mul, MvPolynomial.monomial_zero,
        map_zero, map_zero]
      rfl
  have hvanish_k : ∀ k ∈ S,
      (∑ j : Fin N, (R j).coeff k *
        ((∏ l : Fin h, baseL 1 l ^ k l).coeff mstar * α j ^ (k.degree - (N - 3 - e)))) = 0 := by
    intro k hkS
    by_cases hkdeg : k.degree = N - 2
    · have hcoeff : ∀ j : Fin N, (R j).coeff k = lagW Finset.univ α j * H.coeff k := by
        intro j
        have := congrArg (fun p : MvPolynomial (Fin h) ℚ => p.coeff k) (hH j)
        simp only [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hkdeg,
          MvPolynomial.coeff_smul, smul_eq_mul] at this
        exact this
      have hexp : k.degree - (N - 3 - e) = e + 1 := by omega
      simp_rw [hcoeff, hexp]
      have hfac :
          ∑ j : Fin N, lagW Finset.univ α j * H.coeff k *
            ((∏ l : Fin h, baseL 1 l ^ k l).coeff mstar * α j ^ (e + 1)) =
          (H.coeff k * (∏ l : Fin h, baseL 1 l ^ k l).coeff mstar) *
            ∑ j : Fin N, lagW Finset.univ α j * α j ^ (e + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, sum_lagW_mul_pow Finset.univ α hα.injOn (e + 1)
        (by rw [Finset.card_univ, Fintype.card_fin]; omega), mul_zero]
    · have hlt : k.degree < N - 2 := by
        by_cases hmem : ∃ j, k ∈ (R j).support
        · rcases hmem with ⟨j, hj⟩
          exact lt_of_le_of_ne (le_trans (MvPolynomial.le_totalDegree hj) (hdeg j)) hkdeg
        · push Not at hmem
          have : k = ρ := by
            rcases Finset.mem_insert.mp hkS with rfl | hbi
            · rfl
            · rcases Finset.mem_biUnion.mp hbi with ⟨j, _, hj⟩; exact (hmem j hj).elim
          exact absurd (this ▸ hρdeg) hkdeg
      have hbase_zero : (∏ l : Fin h, baseL 1 l ^ k l).coeff mstar = 0 := by
        by_contra hne
        have hwm := weight_prod_slot_pow_le Finset.univ D (fun _ => P) (fun _ _ => le_of_eq hPdeg)
          (fun l => k l) mstar (by
            simpa [baseL, slotP] using MvPolynomial.mem_support_iff.mpr hne)
        have hks : ∑ l : Fin h, k l = k.degree := by simp [Finsupp.degree_eq_sum]
        rw [hks, hmstar_wt] at hwm
        have := Nat.mul_le_mul_left D (show k.degree ≤ N - 3 by omega); omega
      simp [hbase_zero]
  have hfinal : K * H.coeff ρ * ∑ j : Fin N, lagW Finset.univ α j * (r j).coeff d * α j ^ e = 0 := by
    have hsplit :
        ∑ k ∈ S, ∑ j : Fin N,
          (R j).coeff k *
            ((∏ l : Fin h, baseL 1 l ^ k l).coeff mstar * α j ^ (k.degree - (N - 3 - e)) +
             if k = ρ then K * (r j).coeff d * α j ^ e else 0) =
        ∑ j : Fin N, (R j).coeff ρ * (K * (r j).coeff d * α j ^ e) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_zero hvanish_k, zero_add, Finset.sum_eq_single ρ]
      · simp
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd (Finset.mem_insert_self ρ _) hnot
    rw [hsplit] at hsum_swap
    rw [Finset.mul_sum, ← hsum_swap]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcoeff : (R j).coeff ρ = lagW Finset.univ α j * H.coeff ρ := by
      have := congrArg (fun p : MvPolynomial (Fin h) ℚ => p.coeff ρ) (hH j)
      simp only [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hρdeg,
        MvPolynomial.coeff_smul, smul_eq_mul] at this
      exact this
    rw [hcoeff]; ring
  exact (mul_eq_zero.mp hfinal).resolve_left (mul_ne_zero hK hρne)

end PencilHelpers

/-- **Theorem 1.1(3b)** (full-branching pencil rigidity): a star root carrying a polarized
relation of maximal degree `N − 2` is an affine pencil. -/
theorem star_pencil {N h D : ℕ} (hN : 3 ≤ N) (hD : 1 ≤ D) (b : Fin N → ℚ[X])
    (α : Fin N → ℚ) (hα : Function.Injective α)
    (hb : ∀ j, (b j - Polynomial.C (α j) * Polynomial.X ^ D).natDegree < D)
    (R : Fin N → MvPolynomial (Fin h) ℚ) (hR : polSum Finset.univ b h R = 0)
    (hdeg : ∀ j, (R j).totalDegree ≤ N - 2) (hM : ∃ j, (R j).totalDegree = N - 2) :
    ∃ (A P : ℚ[X]) (γ : Fin N → ℚ), ∀ j, b j = A + Polynomial.C (α j) * P + Polynomial.C (γ j) := by
  obtain ⟨H, hH⟩ := star_lagrange hN hD b α hα hb R hR hdeg
  rcases hM with ⟨j₀, hj₀⟩
  have hRj₀_ne : R j₀ ≠ 0 := by
    intro hz; simp [hz] at hj₀; omega
  rcases Finset.exists_max_image (R j₀).support Finsupp.degree
      (MvPolynomial.support_nonempty.mpr hRj₀_ne) with ⟨ρ, hρ_mem, hρ_max⟩
  have hρdeg : ρ.degree = N - 2 := by
    rw [← hj₀]
    exact le_antisymm (MvPolynomial.le_totalDegree hρ_mem) (Finset.sup_le hρ_max)
  have hρne : H.coeff ρ ≠ 0 := by
    have hc := congrArg (fun p : MvPolynomial (Fin h) ℚ => p.coeff ρ) (hH j₀)
    simp only [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hρdeg,
      MvPolynomial.coeff_smul, smul_eq_mul] at hc
    intro hH0
    rw [hH0, mul_zero] at hc
    exact (MvPolynomial.mem_support_iff.mp hρ_mem) hc
  have hstep : ∀ d : ℕ, d < D →
      ∃ (A P : ℚ[X]) (r : Fin N → ℚ[X]),
        P.natDegree = D ∧ P.coeff D = 1 ∧
        (∀ j, b j = A + Polynomial.C (α j) * P + r j) ∧
        (∀ j, (r j).natDegree ≤ d) := by
    intro d
    suffices ∀ k : ℕ, k ≤ D - 1 →
        ∃ (A P : ℚ[X]) (r : Fin N → ℚ[X]),
          P.natDegree = D ∧ P.coeff D = 1 ∧
          (∀ j, b j = A + Polynomial.C (α j) * P + r j) ∧
          (∀ j, (r j).natDegree ≤ D - 1 - k) by
      intro hdD
      have h' := this (D - 1 - d) (by omega)
      have heq : D - 1 - (D - 1 - d) = d := by omega
      rwa [heq] at h'
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, Polynomial.X ^ D, fun j => b j - Polynomial.C (α j) * Polynomial.X ^ D,
        by simp, by simp, fun j => by ring, fun j => ?_⟩
      exact Nat.le_pred_of_lt (hb j)
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨A, P, r, hPdeg, hPtop, hbrep, hrdeg⟩
      let d := D - 1 - k
      have hd1 : 1 ≤ d := by omega
      have hdD : d < D := by omega
      have hrel : polSum Finset.univ (fun j => Polynomial.C (α j) * P + r j) h R = 0 := by
        have hshift := polSum_add_const Finset.univ (fun j => Polynomial.C (α j) * P + r j) A R
        have heq_b : (fun j => Polynomial.C (α j) * P + r j + A) = b := by
          ext j; rw [hbrep j]; ring
        rw [heq_b, hR] at hshift
        exact shiftHom_injective A (by rw [← hshift, map_zero])
      have horth := star_pencil_coeff_eq_zero hN hD hd1 hdD α hα P hPdeg hPtop r hrdeg R hdeg H hH
        hrel ρ hρdeg hρne
      obtain ⟨κ, μ, haff⟩ := lagW_affine_kernel Finset.univ α hα.injOn (fun j => (r j).coeff d)
        (fun e he => horth e (by simp at he; omega))
      let A' : ℚ[X] := A + Polynomial.C μ * Polynomial.X ^ d
      let P' : ℚ[X] := P + Polynomial.C κ * Polynomial.X ^ d
      let r' : Fin N → ℚ[X] := fun j => r j - Polynomial.C ((r j).coeff d) * Polynomial.X ^ d
      have hP'top : P'.coeff D = 1 := by
        simp [P', hPtop, Polynomial.coeff_X_pow, Ne.symm (Nat.ne_of_lt hdD)]
      have hP'deg : P'.natDegree = D := by
        apply le_antisymm
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_of_eq hPdeg) ?_)
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [le_of_lt hdD])
        · exact Polynomial.le_natDegree_of_ne_zero (by rw [hP'top]; exact one_ne_zero)
      refine ⟨A', P', r', hP'deg, hP'top, ?_, ?_⟩
      · intro j
        rw [hbrep j]
        have hj := haff j (Finset.mem_univ j)
        simp only [A', P', r', hj, map_add, map_mul]
        ring
      · intro j
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        have hnd : d ≤ n := by omega
        by_cases hneq : n = d
        · subst hneq
          simp [r', Polynomial.coeff_X_pow]
        · have hgt : d < n := lt_of_le_of_ne hnd (Ne.symm hneq)
          have hrz : (r j).coeff n = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hrdeg j) hgt)
          simp [r', hrz, Polynomial.coeff_X_pow, hneq]
  rcases hstep 0 (by omega) with ⟨A, P, r, _, _, hbrep, hrdeg⟩
  refine ⟨A, P, fun j => (r j).coeff 0, fun j => ?_⟩
  rw [hbrep j, ← Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hrdeg j))]

end PolyProgComplexityLengthFive

end
