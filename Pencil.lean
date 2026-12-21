module

public import Basic
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# Pencil: Lagrange weights and the explicit scalar relation on an affine pencil (Theorem 1.1(3b–c))

For pairwise distinct nodes `α_j` (`j ∈ s`) put `w_j = ∏_{k ≠ j} (α_j − α_k)⁻¹`.  Then
`∑_j w_j α_j^e = 0` for `e ≤ |s| − 2` and `= 1` for `e = |s| − 1` (compare the leading
coefficients in Lagrange interpolation of `x^e`); the solutions `v` of `∑_j v_j α_j^e = 0`
(`e ≤ |s| − 2`) are exactly the multiples of `w`; and the solutions of
`∑_j w_j v_j α_j^e = 0` (`e ≤ |s| − 3`) are exactly the affine functions `v_j = κ α_j + μ`.

On an affine pencil `c_j = A + α_j P + γ_j` the polynomials `Q_j(t) = w_j (t − γ_j)^{N−2}` give a
scalar relation `∑_j Q_j(m + c_j(n)) = ∑_j w_j (m + A + α_j P)^{N−2} = 0` with every
`deg Q_j = N − 2` (Theorem 1.1(3c), case `L = 0`).
-/

namespace PolyProgComplexityLengthFive

open Polynomial

variable {ι : Type*} [DecidableEq ι]

/-- Lagrange weights `w_j = ∏_{k ∈ s, k ≠ j} (α_j − α_k)⁻¹`. -/
noncomputable def lagW (s : Finset ι) (α : ι → ℚ) (j : ι) : ℚ :=
  (∏ k ∈ s.erase j, (α j - α k))⁻¹

theorem lagW_ne_zero (s : Finset ι) (α : ι → ℚ) (hα : Set.InjOn α s) (j : ι) (hj : j ∈ s) :
    lagW s α j ≠ 0 := by
  unfold lagW
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk => ?_)
  rcases Finset.mem_erase.mp hk with ⟨hkj, hks⟩
  exact sub_ne_zero.mpr (fun heq => hkj (hα hks hj heq.symm))

omit [DecidableEq ι] in
private lemma monic_prod_X_sub_C (t : Finset ι) (f : ι → ℚ) :
    (∏ k ∈ t, (X - C (f k))).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

omit [DecidableEq ι] in
private lemma natDegree_prod_X_sub_C (t : Finset ι) (f : ι → ℚ) :
    (∏ k ∈ t, (X - C (f k))).natDegree = t.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

omit [DecidableEq ι] in
private lemma coeff_prod_X_sub_C_top (t : Finset ι) (f : ι → ℚ) :
    (∏ k ∈ t, (X - C (f k))).coeff t.card = 1 := by
  rw [← natDegree_prod_X_sub_C t f]
  exact (monic_prod_X_sub_C t f).leadingCoeff

private lemma coeff_prod_X_sub_C_sub_one (t : Finset ι) (f : ι → ℚ) (ht : t.Nonempty) :
    (∏ k ∈ t, (X - C (f k))).coeff (t.card - 1) = - ∑ k ∈ t, f k := by
  induction t using Finset.induction_on with
  | empty => exact absurd ht Finset.not_nonempty_empty
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, Nat.add_sub_cancel,
      Finset.sum_insert hat]
    set P := ∏ k ∈ t, (X - C (f k))
    have hcoeff : ((X - C (f a)) * P).coeff t.card =
        (X * P).coeff t.card - f a * P.coeff t.card := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
    rw [hcoeff, coeff_prod_X_sub_C_top t f, mul_one]
    by_cases ht' : t.Nonempty
    · have hcard : t.card = (t.card - 1) + 1 :=
        (Nat.sub_add_cancel (Finset.card_pos.mpr ht')).symm
      have hX : (X * P).coeff t.card = P.coeff (t.card - 1) := by
        conv_lhs => rw [hcard]
        exact coeff_X_mul P (t.card - 1)
      rw [hX, ih ht']
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht']
      simp [P]

private lemma lagrange_basis_eq (s : Finset ι) (α : ι → ℚ) (j : ι) :
    Lagrange.basis s α j = C (lagW s α j) * ∏ k ∈ s.erase j, (X - C (α k)) := by
  unfold Lagrange.basis lagW
  have hdiv : ∀ k, Lagrange.basisDivisor (α j) (α k) = C (α j - α k)⁻¹ * (X - C (α k)) := by
    intro k
    rfl
  simp_rw [hdiv]
  rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_inv_distrib]

private lemma coeff_lagrange_basis_top (s : Finset ι) (α : ι → ℚ) (j : ι) (hj : j ∈ s) :
    (Lagrange.basis s α j).coeff (s.card - 1) = lagW s α j := by
  rw [lagrange_basis_eq, coeff_C_mul]
  have hcard : (s.erase j).card = s.card - 1 := Finset.card_erase_of_mem hj
  rw [← hcard, coeff_prod_X_sub_C_top, mul_one]

private lemma sum_lagW_mul_pow_eq (s : Finset ι) (α : ι → ℚ) (hα : Set.InjOn α s) (e : ℕ)
    (he : e < s.card) :
    ∑ j ∈ s, lagW s α j * α j ^ e = (X ^ e : ℚ[X]).coeff (s.card - 1) := by
  have hinterp : Lagrange.interpolate s α (fun j => α j ^ e) = X ^ e := by
    refine (Lagrange.eq_interpolate_of_eval_eq (fun j => α j ^ e) hα ?_ ?_).symm
    · rw [degree_X_pow]
      exact WithBot.coe_lt_coe.mpr he
    · intro j _; simp
  have h := congr_arg (Polynomial.lcoeff ℚ (s.card - 1)) hinterp
  rw [Lagrange.interpolate_apply] at h
  change Polynomial.lcoeff ℚ (s.card - 1) (∑ i ∈ s, C (α i ^ e) * Lagrange.basis s α i) =
    Polynomial.lcoeff ℚ (s.card - 1) (X ^ e) at h
  rw [map_sum] at h
  simp only [Polynomial.lcoeff_apply, coeff_C_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_lagrange_basis_top s α j hj, mul_comm]

theorem sum_lagW_mul_pow (s : Finset ι) (α : ι → ℚ) (hα : Set.InjOn α s) (e : ℕ)
    (he : e + 2 ≤ s.card) : ∑ j ∈ s, lagW s α j * α j ^ e = 0 := by
  rw [sum_lagW_mul_pow_eq s α hα e (by omega), coeff_X_pow]
  simp only [ite_eq_right_iff]
  omega

theorem sum_lagW_mul_pow_top (s : Finset ι) (α : ι → ℚ) (hα : Set.InjOn α s)
    (hs : s.Nonempty) : ∑ j ∈ s, lagW s α j * α j ^ (s.card - 1) = 1 := by
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  rw [sum_lagW_mul_pow_eq s α hα (s.card - 1) (by omega), coeff_X_pow]
  simp

omit [DecidableEq ι] in
/-- For a polynomial `P` of degree `< |s|` and any weight vector `u`, summing `u_j P(α_j)`
expands over the monomial basis. -/
private lemma sum_mul_eval_eq (s : Finset ι) (α : ι → ℚ) (u : ι → ℚ) (P : ℚ[X])
    (hP : P.natDegree < s.card) :
    ∑ j ∈ s, u j * P.eval (α j) =
      ∑ e ∈ Finset.range s.card, P.coeff e * (∑ j ∈ s, u j * α j ^ e) := by
  have heval : ∀ j, P.eval (α j) = ∑ e ∈ Finset.range s.card, P.coeff e * α j ^ e := by
    intro j
    rw [eval_eq_sum_range' hP]
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Evaluating `P_i(X) = ∏_{k ∈ s \ {i}} (X - α_k)` against `u` picks out `u_i / w_i`. -/
private lemma sum_mul_eval_nodal_erase (s : Finset ι) (α : ι → ℚ)
    (u : ι → ℚ) (i : ι) (hi : i ∈ s) :
    ∑ j ∈ s, u j * (∏ k ∈ s.erase i, (X - C (α k))).eval (α j) = u i * (lagW s α i)⁻¹ := by
  rw [Finset.sum_eq_single i]
  · simp [lagW, eval_prod]
  · intro j hjs hji
    have hmem : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hji, hjs⟩
    have hzero : (∏ k ∈ s.erase i, (X - C (α k))).eval (α j) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    rw [hzero, mul_zero]
  · intro h; exact absurd hi h

/-- The Vandermonde kernel is spanned by the Lagrange weights. -/
theorem lagW_kernel (s : Finset ι) (α : ι → ℚ) (hα : Set.InjOn α s) (v : ι → ℚ)
    (hv : ∀ e : ℕ, e + 2 ≤ s.card → ∑ j ∈ s, v j * α j ^ e = 0) :
    ∃ lam : ℚ, ∀ j ∈ s, v j = lam * lagW s α j := by
  refine ⟨∑ j ∈ s, v j * α j ^ (s.card - 1), fun i hi => ?_⟩
  set P := ∏ k ∈ s.erase i, (X - C (α k))
  have hPdeg : P.natDegree < s.card := by
    rw [natDegree_prod_X_sub_C, Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hsum := sum_mul_eval_nodal_erase s α v i hi
  rw [sum_mul_eval_eq s α v P hPdeg] at hsum
  have hcard : s.card = (s.card - 1) + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)).symm
  have hcollapse :
      ∑ e ∈ Finset.range s.card, P.coeff e * (∑ j ∈ s, v j * α j ^ e) =
        P.coeff (s.card - 1) * (∑ j ∈ s, v j * α j ^ (s.card - 1)) := by
    rw [Finset.sum_eq_single (s.card - 1)]
    · intro e he hne
      have he' : e < s.card := Finset.mem_range.mp he
      rw [hv e (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have htop : P.coeff (s.card - 1) = 1 := by
    rw [← Finset.card_erase_of_mem hi]
    exact coeff_prod_X_sub_C_top (s.erase i) α
  rw [hcollapse, htop, one_mul] at hsum
  have hw := lagW_ne_zero s α hα i hi
  calc v i = v i * (lagW s α i)⁻¹ * lagW s α i := by field_simp [hw]
    _ = (∑ j ∈ s, v j * α j ^ (s.card - 1)) * lagW s α i := by rw [hsum]

/-- The `w`-orthogonal complement of `1, α, …, α^{|s|−3}` is spanned by `1` and `α`. -/
theorem lagW_affine_kernel (s : Finset ι) (α : ι → ℚ) (hα : Set.InjOn α s) (v : ι → ℚ)
    (hv : ∀ e : ℕ, e + 3 ≤ s.card → ∑ j ∈ s, lagW s α j * v j * α j ^ e = 0) :
    ∃ κ μ : ℚ, ∀ j ∈ s, v j = κ * α j + μ := by
  by_cases hcard3 : 3 ≤ s.card
  · set u : ι → ℚ := fun j => lagW s α j * v j
    set c1 : ℚ := ∑ j ∈ s, u j * α j ^ (s.card - 1)
    set c2 : ℚ := ∑ j ∈ s, u j * α j ^ (s.card - 2)
    set S : ℚ := ∑ k ∈ s, α k
    refine ⟨c2, c1 - S * c2, fun i hi => ?_⟩
    set P := ∏ k ∈ s.erase i, (X - C (α k))
    have hPdeg : P.natDegree < s.card := by
      rw [natDegree_prod_X_sub_C, Finset.card_erase_of_mem hi]
      omega
    have hsum := sum_mul_eval_nodal_erase s α u i hi
    rw [sum_mul_eval_eq s α u P hPdeg] at hsum
    have hsplit :
        ∑ e ∈ Finset.range s.card, P.coeff e * (∑ j ∈ s, u j * α j ^ e) =
          P.coeff (s.card - 1) * c1 + P.coeff (s.card - 2) * c2 := by
      have h1 : s.card - 1 ∈ Finset.range s.card := Finset.mem_range.mpr (by omega)
      have h2 : s.card - 2 ∈ (Finset.range s.card).erase (s.card - 1) :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
      have hrest :
          ∑ e ∈ ((Finset.range s.card).erase (s.card - 1)).erase (s.card - 2),
              P.coeff e * (∑ j ∈ s, u j * α j ^ e) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        rcases Finset.mem_erase.mp he with ⟨hne2, he'⟩
        rcases Finset.mem_erase.mp he' with ⟨hne1, hr⟩
        have hlt : e < s.card := Finset.mem_range.mp hr
        rw [hv e (by omega), mul_zero]
      rw [hrest, add_zero]
    have htop1 : P.coeff (s.card - 1) = 1 := by
      rw [← Finset.card_erase_of_mem hi]
      exact coeff_prod_X_sub_C_top (s.erase i) α
    have htop2 : P.coeff (s.card - 2) = α i - S := by
      have herase_ne : (s.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
        omega
      have heq : (s.erase i).card - 1 = s.card - 2 := by
        rw [Finset.card_erase_of_mem hi]
        omega
      rw [← heq, coeff_prod_X_sub_C_sub_one (s.erase i) α herase_ne]
      have hS : S = α i + ∑ k ∈ s.erase i, α k := (Finset.add_sum_erase s α hi).symm
      linarith
    rw [hsplit, htop1, htop2, one_mul] at hsum
    have hw := lagW_ne_zero s α hα i hi
    have hvi : v i = u i * (lagW s α i)⁻¹ := by
      simp only [u]
      field_simp [hw]
    rw [hvi, ← hsum]
    ring
  · -- Small cardinality cases: |s| ≤ 2
    have hle : s.card ≤ 2 := by omega
    rcases Nat.le_succ_iff.mp hle with hle1 | h2
    · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
      · refine ⟨0, 0, fun j hj => ?_⟩
        exact absurd (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0) ▸ hj) (Finset.notMem_empty j)
      · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
        refine ⟨0, v a, fun j hj => ?_⟩
        rw [Finset.mem_singleton.mp hj]
        ring
    · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
      have hαne : α b - α a ≠ 0 :=
        sub_ne_zero.mpr (fun heq => hab (hα (by simp) (by simp) heq.symm))
      refine ⟨(v b - v a) / (α b - α a), v a - (v b - v a) / (α b - α a) * α a, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjb
      · ring
      · rw [Finset.mem_singleton.mp hjb]
        field_simp [hαne]
        ring

/-- **Theorem 1.1(3c), pencil case**: an affine pencil carries a scalar relation of degree `N − 2`
at every coordinate. -/
theorem pencil_scalar {N : ℕ} (hN : 2 ≤ N) (c : Fin N → ℚ[X]) (A P : ℚ[X]) (α γ : Fin N → ℚ)
    (hα : Function.Injective α) (hc : ∀ j, c j = A + Polynomial.C (α j) * P + Polynomial.C (γ j)) :
    ∃ Q : Fin N → ℚ[X], ScalRel c Q ∧ ∀ i, (Q i).natDegree = N - 2 := by
  let Q : Fin N → ℚ[X] := fun j => C (lagW Finset.univ α j) * (X - C (γ j)) ^ (N - 2)
  refine ⟨Q, ?_, fun i => ?_⟩
  · -- ScalRel c Q
    unfold ScalRel
    set u : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.X 0 + Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) A
    set v : MvPolynomial (Fin 2) ℚ :=
      Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) P
    have hterm : ∀ j : Fin N,
        Polynomial.aeval (sc c j) (Q j) =
          MvPolynomial.C (lagW Finset.univ α j) *
            (u + MvPolynomial.C (α j) * v) ^ (N - 2) := by
      intro j
      simp only [Q, sc, hc j, map_mul, map_pow, map_sub, map_add, Polynomial.aeval_C,
        Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
      congr 2
      simp only [u, v]
      ring
    simp_rw [hterm, add_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < N - 2 + 1 := Finset.mem_range.mp hk
    have hfactor : ∀ j : Fin N,
        MvPolynomial.C (lagW Finset.univ α j) *
          (u ^ k * (MvPolynomial.C (α j) * v) ^ (N - 2 - k) * ((N - 2).choose k : MvPolynomial (Fin 2) ℚ)) =
        (u ^ k * v ^ (N - 2 - k) * ((N - 2).choose k : MvPolynomial (Fin 2) ℚ)) *
          MvPolynomial.C (lagW Finset.univ α j * α j ^ (N - 2 - k)) := by
      intro j
      rw [mul_pow, map_mul, map_pow]
      ring
    simp_rw [hfactor, ← Finset.mul_sum, ← map_sum]
    have hzero :
        ∑ j : Fin N, lagW Finset.univ α j * α j ^ (N - 2 - k) = 0 := by
      apply sum_lagW_mul_pow Finset.univ α hα.injOn (N - 2 - k)
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rw [hzero, map_zero, mul_zero]
  · -- natDegree (Q i) = N - 2
    have hw : lagW Finset.univ α i ≠ 0 :=
      lagW_ne_zero Finset.univ α hα.injOn i (Finset.mem_univ i)
    simp only [Q, Polynomial.natDegree_C_mul hw, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one]

end PolyProgComplexityLengthFive

end
