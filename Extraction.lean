module

public import Basic

@[expose] public section

/-!
# Extraction: from a good polarized top part to a scalar relation (Theorem 1.2(1))

Let `∑_j R_j(y + c_j^{⊗}) = 0` be a polarized relation and suppose the top part `H` of `R_i`
(degree `D`) is good with witness `e ∈ {0,1}^h` (`GoodTop`).  Put `I = {l : e_l = 1}`.

* **Slot specialization.** Specializing every slot `l ∉ I` at the point
  `(m_l, n_l) = (−c_i(0), 0)` (where `P_i` vanishes) is a ring map; it sends `P_j^{(l)}` to the
  constant `κ_j = c_j(0) − c_i(0)` (`κ_i = 0`).
* **Diagonal multiplication.** Sending every slot `l ∈ I` to `(m, n)` gives the scalar relation
  `Q_j(w) = R_j(w·1_I + κ_j·1_{I^c})`, whose `w^D`-coefficient at `i` is `H(e)`.
* **Derivation-integration (characteristic `0`).** If instead `(∂_{l₀} H)(e) ≠ 0` with
  `l₀ ∈ I`, differentiate the relation in `n_{l₀}` (resp. `m_{l₀}`) before merging the slots:
  with `g_j(w) = (∂_{l₀} R_j)(w·1_I + κ_j·1_{I^c})` and `G_j = ∫₀ g_j`, both partial derivatives
  of `F(m, n) = ∑_j G_j(m + c_j(n))` vanish, so `F` is a constant; subtracting it from `G_i`
  gives a scalar relation whose `w^D`-coefficient at `i` is `(∂_{l₀} H)(e)/D ≠ 0`.

Main result: `extraction`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

/-! ## Helper constructions: specialization, diagonal substitution, antiderivative -/

/-- Specialization homomorphism `PRing h →ₐ[ℚ] ℚ[m, n]` sending active slots (`e l = 1`)
diagonally to `(m, n)` and inactive slots (`e l ≠ 1`) to `(a, 0)`. -/
private noncomputable def specHom {h : ℕ} (e : Fin h → ℚ) (a : ℚ) :
    PRing h →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval fun v : Fin h × Fin 2 =>
    if e v.1 = 1 then MvPolynomial.X v.2
    else if v.2 = 0 then MvPolynomial.C a
    else 0

/-- Diagonal substitution `ℚ[U₁, …, U_h] →ₐ[ℚ] ℚ[w]` sending active slots (`e l = 1`) to `w`
and inactive slots (`e l ≠ 1`) to the constant `κ`. -/
private noncomputable def diagSubst {h : ℕ} (e : Fin h → ℚ) (κ : ℚ) :
    MvPolynomial (Fin h) ℚ →ₐ[ℚ] ℚ[X] :=
  MvPolynomial.aeval fun l : Fin h =>
    if e l = 1 then (Polynomial.X : ℚ[X]) else Polynomial.C κ

private lemma pderiv_aeval_X {σ : Type*} [DecidableEq σ] (u v : σ) (f : ℚ[X]) :
    MvPolynomial.pderiv u (Polynomial.aeval (MvPolynomial.X v : MvPolynomial σ ℚ) f) =
      if v = u then Polynomial.aeval (MvPolynomial.X v : MvPolynomial σ ℚ) (Polynomial.derivative f)
      else 0 := by
  induction f using Polynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    split_ifs <;> ring
  | monomial n a hn =>
    have hstep : Polynomial.aeval (MvPolynomial.X v : MvPolynomial σ ℚ) (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        Polynomial.aeval (MvPolynomial.X v : MvPolynomial σ ℚ) (Polynomial.C a * Polynomial.X ^ n) *
          MvPolynomial.X v := by
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    have hder : Polynomial.derivative (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X +
          Polynomial.C a * Polynomial.X ^ n := by
      rw [show Polynomial.C a * Polynomial.X ^ (n + 1) = (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by
        rw [pow_succ, mul_assoc],
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    rw [hstep, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hn, hder, map_add,
      show Polynomial.aeval (MvPolynomial.X v : MvPolynomial σ ℚ)
          (Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X) =
        Polynomial.aeval (MvPolynomial.X v : MvPolynomial σ ℚ)
          (Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n)) * MvPolynomial.X v by
        rw [map_mul, Polynomial.aeval_X]]
    by_cases hvu : v = u
    · subst hvu
      simp only [↓reduceIte, MvPolynomial.pderiv_X_self]
      ring
    · simp only [hvu, ↓reduceIte, MvPolynomial.pderiv_X_of_ne hvu]
      ring

private lemma specHom_pc {N h : ℕ} (c : Fin N → ℚ[X]) (e : Fin h → ℚ) (i j : Fin N) (l : Fin h) :
    specHom e (-(c i).eval 0) (pc c h j l) =
      if e l = 1 then sc c j else MvPolynomial.C ((c j).eval 0 - (c i).eval 0) := by
  simp only [specHom, pc, map_add, MvPolynomial.aeval_X]
  split_ifs with he
  · simp only [sc]
    have hcomp : (MvPolynomial.aeval fun v : Fin h × Fin 2 =>
        if e v.1 = 1 then (MvPolynomial.X v.2 : MvPolynomial (Fin 2) ℚ)
        else if v.2 = 0 then MvPolynomial.C (-(c i).eval 0) else 0)
        (Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) (c j)) =
      Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (c j) := by
      rw [← Polynomial.aeval_algHom_apply]
      simp [he]
    rw [hcomp]
  · have hzero : (MvPolynomial.aeval fun v : Fin h × Fin 2 =>
        if e v.1 = 1 then (MvPolynomial.X v.2 : MvPolynomial (Fin 2) ℚ)
        else if v.2 = 0 then MvPolynomial.C (-(c i).eval 0) else 0)
        (Polynomial.aeval (MvPolynomial.X (l, 1) : PRing h) (c j)) =
      MvPolynomial.C ((c j).eval 0) := by
      rw [← Polynomial.aeval_algHom_apply]
      simp [he, Polynomial.aeval_def, Polynomial.coeff_zero_eq_eval_zero]
    rw [hzero, ← map_add]
    ring_nf

private lemma aeval_sc_diagSubst {N h : ℕ} (c : Fin N → ℚ[X]) (e : Fin h → ℚ) (i j : Fin N)
    (P : MvPolynomial (Fin h) ℚ) :
    Polynomial.aeval (sc c j) (diagSubst e ((c j).eval 0 - (c i).eval 0) P) =
      specHom e (-(c i).eval 0) (MvPolynomial.aeval (pc c h j) P) := by
  have hcomp :
      (Polynomial.aeval (sc c j)).comp (diagSubst e ((c j).eval 0 - (c i).eval 0)) =
        (specHom e (-(c i).eval 0)).comp (MvPolynomial.aeval (pc c h j)) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, diagSubst, MvPolynomial.aeval_X, specHom_pc]
    split_ifs <;> simp
  exact AlgHom.congr_fun hcomp P

private lemma diagSubst_zero_eq {h : ℕ} (e : Fin h → ℚ) (he : ∀ l, e l = 0 ∨ e l = 1) :
    diagSubst e 0 = MvPolynomial.aeval (fun l : Fin h => Polynomial.C (e l) * Polynomial.X) := by
  apply MvPolynomial.algHom_ext
  intro l
  simp only [diagSubst, MvPolynomial.aeval_X]
  rcases he l with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma diagSubst_zero_homogeneous {h : ℕ} (e : Fin h → ℚ) (he : ∀ l, e l = 0 ∨ e l = 1)
    {d : ℕ} {P : MvPolynomial (Fin h) ℚ} (hP : P.IsHomogeneous d) :
    diagSubst e 0 P = Polynomial.C (MvPolynomial.eval e P) * Polynomial.X ^ d := by
  rw [diagSubst_zero_eq e he]
  rw [P.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := hP (MvPolynomial.mem_support_iff.mp hm)
  simp only [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod]
  rw [show (∏ x ∈ m.support, (Polynomial.C (e x) * Polynomial.X) ^ m x) =
      (∏ x ∈ m.support, Polynomial.C (e x ^ m x)) *
      (∏ x ∈ m.support, (Polynomial.X : ℚ[X]) ^ m x) by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [mul_pow, ← map_pow]]
  rw [← map_prod, Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ x ∈ m.support, m x) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hd
  rw [hsum, ← mul_assoc, ← map_mul]

private lemma coeff_diagSubst_zero {h : ℕ} (e : Fin h → ℚ) (he : ∀ l, e l = 0 ∨ e l = 1)
    (P : MvPolynomial (Fin h) ℚ) (d : ℕ) :
    (diagSubst e 0 P).coeff d = MvPolynomial.eval e (MvPolynomial.homogeneousComponent d P) := by
  have hsum := MvPolynomial.sum_homogeneousComponent P
  conv_lhs => rw [← hsum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  have hterms : ∀ k ∈ Finset.range (P.totalDegree + 1),
      (diagSubst e 0 (MvPolynomial.homogeneousComponent k P)).coeff d =
        if k = d then MvPolynomial.eval e (MvPolynomial.homogeneousComponent d P) else 0 := by
    intro k _
    rw [diagSubst_zero_homogeneous e he (MvPolynomial.homogeneousComponent_isHomogeneous k P)]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hkd : k = d
    · subst hkd; simp
    · simp [hkd, Ne.symm hkd]
  rw [Finset.sum_congr rfl hterms]
  by_cases hd : d ∈ Finset.range (P.totalDegree + 1)
  · simp [hd]
  · simp only [Finset.mem_range, not_lt] at hd
    rw [Finset.sum_eq_zero]
    · have hzero : MvPolynomial.homogeneousComponent d P = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero
        omega
      simp [hzero]
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp [show k ≠ d by omega]

/-! ## Antiderivative in `ℚ[X]` -/

/-- Formal antiderivative `∫₀ p(w) dw` in `ℚ[X]`. -/
private noncomputable def antideriv (p : ℚ[X]) : ℚ[X] :=
  ∑ n ∈ p.support, Polynomial.C (p.coeff n / ((n : ℚ) + 1)) * Polynomial.X ^ (n + 1)

private lemma coeff_antideriv_succ (p : ℚ[X]) (n : ℕ) :
    (antideriv p).coeff (n + 1) = p.coeff n / ((n : ℚ) + 1) := by
  rw [antideriv, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  have hterms : ∀ k ∈ p.support,
      (Polynomial.C (p.coeff k / ((k : ℚ) + 1)) * Polynomial.X ^ (k + 1)).coeff (n + 1) =
        if k = n then p.coeff n / ((n : ℚ) + 1) else 0 := by
    intro k _
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2
    · subst h2; rfl
    · omega
    · omega
    · rfl
  rw [Finset.sum_congr rfl hterms]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp only [Polynomial.mem_support_iff, not_not] at hn
    simp [hn]

private lemma derivative_antideriv (p : ℚ[X]) :
    Polynomial.derivative (antideriv p) = p := by
  ext n
  rw [Polynomial.coeff_derivative, coeff_antideriv_succ]
  exact div_mul_cancel₀ _ (by positivity)

/-! ## Partial derivative chain rules and constancy in characteristic `0` -/

private lemma pderiv_aeval_poly (k : Fin 2) (p : MvPolynomial (Fin 2) ℚ) (f : ℚ[X]) :
    MvPolynomial.pderiv k (Polynomial.aeval p f) =
      Polynomial.aeval p (Polynomial.derivative f) * MvPolynomial.pderiv k p := by
  induction f using Polynomial.induction_on with
  | C a => simp [Polynomial.aeval_C]
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    ring
  | monomial n a hn =>
    have hstep : Polynomial.aeval p (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        Polynomial.aeval p (Polynomial.C a * Polynomial.X ^ n) * p := by
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    have hder : Polynomial.derivative (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X +
          Polynomial.C a * Polynomial.X ^ n := by
      rw [show Polynomial.C a * Polynomial.X ^ (n + 1) = (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by
        rw [pow_succ, mul_assoc],
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    rw [hstep, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hn, hder, map_add,
      show Polynomial.aeval p (Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X) =
        Polynomial.aeval p (Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n)) * p by
        rw [map_mul, Polynomial.aeval_X]]
    ring

private lemma pderiv_aeval_mv {h : ℕ} (v : Fin h × Fin 2) (f : Fin h → PRing h)
    (P : MvPolynomial (Fin h) ℚ) :
    MvPolynomial.pderiv v (MvPolynomial.aeval f P) =
      ∑ l : Fin h, MvPolynomial.aeval f (MvPolynomial.pderiv l P) * MvPolynomial.pderiv v (f l) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  | mul_X p l hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    symm
    calc ∑ x : Fin h,
          MvPolynomial.aeval f (MvPolynomial.pderiv x (p * MvPolynomial.X l)) *
            MvPolynomial.pderiv v (f x)
        = ∑ x : Fin h,
            (MvPolynomial.aeval f (MvPolynomial.pderiv x p) * MvPolynomial.pderiv v (f x) * f l +
              if x = l then MvPolynomial.aeval f p * MvPolynomial.pderiv v (f l) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
            MvPolynomial.aeval_X]
          by_cases hxl : x = l
          · subst hxl
            simp only [↓reduceIte, MvPolynomial.pderiv_X_self, map_one]
            ring
          · simp only [hxl, ↓reduceIte, MvPolynomial.pderiv_X_of_ne (Ne.symm hxl), map_zero]
            ring
      _ = (∑ x : Fin h,
            MvPolynomial.aeval f (MvPolynomial.pderiv x p) * MvPolynomial.pderiv v (f x) * f l) +
          ∑ x : Fin h, if x = l then MvPolynomial.aeval f p * MvPolynomial.pderiv v (f l) else 0 :=
          Finset.sum_add_distrib
      _ = MvPolynomial.aeval f p * MvPolynomial.pderiv v (f l) +
          f l * ∑ x : Fin h,
            MvPolynomial.aeval f (MvPolynomial.pderiv x p) * MvPolynomial.pderiv v (f x) := by
          rw [← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ l]
          simp only [Finset.mem_univ, ↓reduceIte]
          ring

private lemma pderiv_pc_zero {N h : ℕ} (c : Fin N → ℚ[X]) (j : Fin N) (l₀ l : Fin h) :
    MvPolynomial.pderiv (l₀, (0 : Fin 2)) (pc c h j l) = if l = l₀ then 1 else 0 := by
  have hne : (l, (1 : Fin 2)) ≠ (l₀, (0 : Fin 2)) := by
    intro heq
    have := congrArg Prod.snd heq
    simp at this
  simp only [pc, map_add, pderiv_aeval_X, ite_eq_right hne, add_zero]
  by_cases hll : l = l₀
  · subst hll; simp
  · have hne0 : (l, (0 : Fin 2)) ≠ (l₀, (0 : Fin 2)) := fun heq => hll (congrArg Prod.fst heq)
    simp [hll, MvPolynomial.pderiv_X_of_ne hne0]

private lemma pderiv_pc_one {N h : ℕ} (c : Fin N → ℚ[X]) (j : Fin N) (l₀ l : Fin h) :
    MvPolynomial.pderiv (l₀, (1 : Fin 2)) (pc c h j l) =
      if l = l₀ then Polynomial.aeval (MvPolynomial.X (l₀, 1) : PRing h) (Polynomial.derivative (c j))
      else 0 := by
  have hX : MvPolynomial.pderiv (l₀, (1 : Fin 2)) (MvPolynomial.X (l, 0) : PRing h) = 0 := by
    apply MvPolynomial.pderiv_X_of_ne
    intro heq
    have := congrArg Prod.snd heq
    simp at this
  simp only [pc, map_add, hX, zero_add, pderiv_aeval_X]
  by_cases hll : l = l₀
  · subst hll; simp
  · have hne : (l, (1 : Fin 2)) ≠ (l₀, (1 : Fin 2)) := fun heq => hll (congrArg Prod.fst heq)
    simp [hll, hne]

private lemma specHom_aeval_X_one {h : ℕ} (e : Fin h → ℚ) (a : ℚ) (l₀ : Fin h) (hl₀ : e l₀ = 1)
    (f : ℚ[X]) :
    specHom e a (Polynomial.aeval (MvPolynomial.X (l₀, 1) : PRing h) f) =
      Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) f := by
  rw [← Polynomial.aeval_algHom_apply]
  simp [specHom, hl₀]

private lemma eq_C_of_pderiv_eq_zero (F : MvPolynomial (Fin 2) ℚ)
    (h0 : MvPolynomial.pderiv 0 F = 0) (h1 : MvPolynomial.pderiv 1 F = 0) :
    ∃ k : ℚ, F = MvPolynomial.C k := by
  refine ⟨F.coeff 0, ?_⟩
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
    have hex : ∃ k : Fin 2, m k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (Finsupp.ext hall)
    rcases hex with ⟨k, hk⟩
    have hpk : MvPolynomial.pderiv k F = 0 := by
      fin_cases k
      · exact h0
      · exact h1
    let m' : Fin 2 →₀ ℕ := m - Finsupp.single k 1
    have hadd : m' + Finsupp.single k 1 = m := by
      ext j
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hjk
      · subst hjk; omega
      · omega
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℚ => p.coeff m') hpk
    rw [MvPolynomial.coeff_pderiv, hadd] at hcoeff
    have hcoeff0 : F.coeff m * ((m' k : ℚ) + 1) = 0 := by
      simpa using hcoeff
    have hk_eq : (m' k : ℚ) + 1 = (m k : ℚ) := by
      have hnat : m' k + 1 = m k := by
        simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      exact_mod_cast hnat
    rw [hk_eq] at hcoeff0
    exact (mul_eq_zero.mp hcoeff0).resolve_right (Nat.cast_ne_zero.mpr hk)

private lemma pderiv_homogeneousComponent {h : ℕ} (l : Fin h) (d : ℕ)
    (P : MvPolynomial (Fin h) ℚ) (hd : 1 ≤ d) :
    MvPolynomial.pderiv l (MvPolynomial.homogeneousComponent d P) =
      MvPolynomial.homogeneousComponent (d - 1) (MvPolynomial.pderiv l P) := by
  ext m
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_homogeneousComponent,
    MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_pderiv]
  have hdeg : (m + Finsupp.single l 1).degree = m.degree + 1 := by
    rw [map_add]
    congr 1
    exact Finsupp.degree_single l 1
  by_cases hmd : m.degree = d - 1
  · have h1 : (m + Finsupp.single l 1).degree = d := by omega
    simp [h1, hmd]
  · simp only [hdeg, show m.degree + 1 ≠ d by omega, hmd, ↓reduceIte, zero_mul]

/-! ## Main extraction theorem -/

/-- Theorem 1.2(1) (extraction step): a polarized relation whose `i`-th top part is good yields a
scalar relation `Q` with `deg Q_i ≥ deg_tot R_i`. -/
theorem extraction {N : ℕ} (c : Fin N → ℚ[X]) {h : ℕ} (R : Fin N → MvPolynomial (Fin h) ℚ)
    (hR : PolRel c h R) (i : Fin N) (hgood : GoodTop (topPart (R i))) :
    ∃ Q : Fin N → ℚ[X], ScalRel c Q ∧ (R i).totalDegree ≤ (Q i).natDegree := by
  rcases hgood with ⟨e, he, hcase⟩
  let D : ℕ := (R i).totalDegree
  let H : MvPolynomial (Fin h) ℚ := topPart (R i)
  let κ : Fin N → ℚ := fun j => (c j).eval 0 - (c i).eval 0
  have hκi : κ i = 0 := sub_self _
  rcases hcase with hval | ⟨l₀, hl₀, hderiv⟩
  · -- Case 1: H(e) ≠ 0.  Specialize and merge diagonally directly.
    refine ⟨fun j => diagSubst e (κ j) (R j), ?_, ?_⟩
    · show ∑ j, Polynomial.aeval (sc c j) (diagSubst e (κ j) (R j)) = 0
      calc ∑ j, Polynomial.aeval (sc c j) (diagSubst e (κ j) (R j))
          = ∑ j, specHom e (-(c i).eval 0) (MvPolynomial.aeval (pc c h j) (R j)) := by
            refine Finset.sum_congr rfl fun j _ => aeval_sc_diagSubst c e i j (R j)
        _ = specHom e (-(c i).eval 0) (polSum Finset.univ c h R) := by
            rw [polSum, map_sum]
        _ = 0 := by rw [hR, map_zero]
    · apply Polynomial.le_natDegree_of_ne_zero
      dsimp only
      rw [hκi, coeff_diagSubst_zero e he (R i) D]
      exact hval
  · -- Case 2: (∂_{l₀} H)(e) ≠ 0 with e l₀ = 1.  Differentiate in l₀, then integrate.
    have hD_pos : 1 ≤ D := by
      by_contra hnot
      have hD0 : D = 0 := by omega
      have hH0 : MvPolynomial.pderiv l₀ H = 0 := by
        have hcomp : H = MvPolynomial.C (H.coeff 0) := by
          apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          apply Nat.eq_zero_of_le_zero
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_le fun m hm => ?_
          have hh := MvPolynomial.homogeneousComponent_isHomogeneous 0 (R i)
          have hdeg0 := hh (show ((MvPolynomial.homogeneousComponent 0 (R i)).coeff m) ≠ 0 by
            have heq : MvPolynomial.homogeneousComponent 0 (R i) = H := by
              change MvPolynomial.homogeneousComponent 0 (R i) = MvPolynomial.homogeneousComponent D (R i)
              rw [hD0]
            rw [heq]
            exact MvPolynomial.mem_support_iff.mp hm)
          have hsum0 : m.sum (fun _ n => n) = 0 := by
            simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg0
          omega
        rw [hcomp, MvPolynomial.pderiv_C]
      rw [hH0, map_zero] at hderiv
      exact hderiv rfl
    let g : Fin N → ℚ[X] := fun j => diagSubst e (κ j) (MvPolynomial.pderiv l₀ (R j))
    let G : Fin N → ℚ[X] := fun j => antideriv (g j)
    let F : MvPolynomial (Fin 2) ℚ := ∑ j, Polynomial.aeval (sc c j) (G j)
    have hF0 : MvPolynomial.pderiv 0 F = 0 := by
      have hsum : MvPolynomial.pderiv 0 F =
          ∑ j, Polynomial.aeval (sc c j) (g j) := by
        simp only [F, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv_aeval_poly, derivative_antideriv]
        have hsc0 : MvPolynomial.pderiv 0 (sc c j) = 1 := by
          simp only [sc, map_add, pderiv_aeval_X, MvPolynomial.pderiv_X_self,
            ite_eq_right (by decide : (1 : Fin 2) ≠ 0), add_zero]
        rw [hsc0, mul_one]
      rw [hsum]
      calc ∑ j, Polynomial.aeval (sc c j) (g j)
          = ∑ j, specHom e (-(c i).eval 0)
              (MvPolynomial.aeval (pc c h j) (MvPolynomial.pderiv l₀ (R j))) := by
            refine Finset.sum_congr rfl fun j _ =>
              aeval_sc_diagSubst c e i j (MvPolynomial.pderiv l₀ (R j))
        _ = ∑ j, specHom e (-(c i).eval 0)
              (MvPolynomial.pderiv (l₀, (0 : Fin 2)) (MvPolynomial.aeval (pc c h j) (R j))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            rw [pderiv_aeval_mv]
            simp [pderiv_pc_zero]
        _ = specHom e (-(c i).eval 0)
              (MvPolynomial.pderiv (l₀, (0 : Fin 2)) (polSum Finset.univ c h R)) := by
            rw [polSum, map_sum, map_sum]
        _ = 0 := by rw [hR, map_zero, map_zero]
    have hF1 : MvPolynomial.pderiv 1 F = 0 := by
      have hsum : MvPolynomial.pderiv 1 F =
          ∑ j, Polynomial.aeval (sc c j) (g j) *
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (Polynomial.derivative (c j)) := by
        simp only [F, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv_aeval_poly, derivative_antideriv]
        congr 1
        simp only [sc, map_add, pderiv_aeval_X, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
          zero_add, ↓reduceIte]
      rw [hsum]
      calc ∑ j, Polynomial.aeval (sc c j) (g j) *
              Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (Polynomial.derivative (c j))
          = ∑ j, specHom e (-(c i).eval 0)
              (MvPolynomial.aeval (pc c h j) (MvPolynomial.pderiv l₀ (R j)) *
                Polynomial.aeval (MvPolynomial.X (l₀, 1) : PRing h) (Polynomial.derivative (c j))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, aeval_sc_diagSubst c e i j (MvPolynomial.pderiv l₀ (R j)),
              specHom_aeval_X_one e (-(c i).eval 0) l₀ hl₀]
        _ = ∑ j, specHom e (-(c i).eval 0)
              (MvPolynomial.pderiv (l₀, (1 : Fin 2)) (MvPolynomial.aeval (pc c h j) (R j))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            rw [pderiv_aeval_mv]
            simp [pderiv_pc_one]
        _ = specHom e (-(c i).eval 0)
              (MvPolynomial.pderiv (l₀, (1 : Fin 2)) (polSum Finset.univ c h R)) := by
            rw [polSum, map_sum, map_sum]
        _ = 0 := by rw [hR, map_zero, map_zero]
    rcases eq_C_of_pderiv_eq_zero F hF0 hF1 with ⟨k, hk⟩
    refine ⟨fun j => if j = i then G i - Polynomial.C k else G j, ?_, ?_⟩
    · show ∑ j, Polynomial.aeval (sc c j) (if j = i then G i - Polynomial.C k else G j) = 0
      have hsub : ∑ j, Polynomial.aeval (sc c j) (if j = i then G i - Polynomial.C k else G j) =
          F - MvPolynomial.C k := by
        calc ∑ j, Polynomial.aeval (sc c j) (if j = i then G i - Polynomial.C k else G j)
            = ∑ j, (Polynomial.aeval (sc c j) (G j) -
                if j = i then MvPolynomial.C k else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs with hji
              · subst hji; simp [map_sub]
              · simp
          _ = (∑ j, Polynomial.aeval (sc c j) (G j)) -
                ∑ j : Fin N, if j = i then MvPolynomial.C k else 0 := Finset.sum_sub_distrib _ _
          _ = F - MvPolynomial.C k := by simp [F]
      rw [hsub, hk, sub_self]
    · apply Polynomial.le_natDegree_of_ne_zero
      dsimp only
      rw [ite_eq_left rfl, Polynomial.coeff_sub, Polynomial.coeff_C,
        ite_eq_right (by omega : D ≠ 0), sub_zero]
      have hD_succ : D = (D - 1) + 1 := by omega
      change (G i).coeff D ≠ 0
      rw [hD_succ, show G i = antideriv (g i) from rfl, coeff_antideriv_succ]
      rw [show g i = diagSubst e 0 (MvPolynomial.pderiv l₀ (R i)) by simp [g, hκi],
        coeff_diagSubst_zero e he (MvPolynomial.pderiv l₀ (R i)) (D - 1),
        ← pderiv_homogeneousComponent l₀ D (R i) hD_pos]
      apply div_ne_zero hderiv
      exact_mod_cast (by omega : (D - 1) + 1 ≠ 0)

end PolyProgComplexityLengthFive

end
