module

public import Basic

@[expose] public section

/-!
# Hasse: the box-degree multivariate Hermite–Hasse shifted-sum bound (Lemma 2.3)

Let `q₁, …, q_h ≥ 0`, `q = ∑ q_l`, let `α_u ∈ ℚ` (`u ∈ s`) be pairwise distinct and let
`P_u ∈ ℚ[T₁, …, T_h]` be nonzero with `deg_{T_l} P_u ≤ q_l` and every monomial of total degree
`≥ p_u`.  Then `S(T) = ∑_u P_u(T₁ + α_u, …, T_h + α_u)` satisfies
`deg*_tot S ≥ q + 1 − ∑_u (q − p_u + 1)` (with `deg* 0 = −1`).

Proof (Section 2): the vanishing top coefficients of `S` say that the functional
`Λ(f) = ∑_u ∑_{s ≤ q, |s| ≤ q − p_u} γ_{u,s} (D^{(s)} f)(α_u, …, α_u)` kills every `f` with box
degree `≤ q` and total degree `≤ L − 1` (`L = q − deg* S`); the test polynomial
`f = ∏_l (x_l − α₁)^{s*_l} ∏_{u ≥ 2} ∏_l (x_l − α_u)^{e_{u,l}}` has `Λ(f) ≠ 0`.

Main result: `hasse_box_bound`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

/-- The diagonal shift `T_l ↦ T_l + a` on `ℚ[T₁, …, T_h]`. -/
noncomputable def diagShift {h : ℕ} (a : ℚ) : MvPolynomial (Fin h) ℚ →ₐ[ℚ] MvPolynomial (Fin h) ℚ :=
  MvPolynomial.aeval (fun l => MvPolynomial.X l + MvPolynomial.C a)

private noncomputable def toFinsupp {h : ℕ} (f : Fin h → ℕ) : Fin h →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm f

private lemma toFinsupp_apply {h : ℕ} (f : Fin h → ℕ) (l : Fin h) : toFinsupp f l = f l := rfl

private lemma finsupp_degree_eq_sum {h : ℕ} (m : Fin h →₀ ℕ) :
    m.degree = ∑ l : Fin h, m l := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
  · simp
  · intro; simp

private lemma coeff_mul_monomial_single_of_zero {h : ℕ} (p : MvPolynomial (Fin h) ℚ)
    (l : Fin h) (i : ℕ) (c : ℚ) (r : Fin h →₀ ℕ)
    (hp : ∀ m ∈ p.support, m l = 0) :
    (p * MvPolynomial.monomial (Finsupp.single l i) c).coeff r =
      if r l = i then p.coeff (r.erase l) * c else 0 := by
  rw [MvPolynomial.coeff_mul]
  by_cases hri : r l = i
  · rw [ite_eq_left hri]
    have hmem : (r.erase l, Finsupp.single l i) ∈ Finset.antidiagonal r := by
      rw [Finset.mem_antidiagonal]
      ext j
      by_cases hj : j = l
      · subst hj; simp [hri]
      · simp [hj]
    rw [Finset.sum_eq_single (r.erase l, Finsupp.single l i)]
    · simp [MvPolynomial.coeff_monomial]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = Finsupp.single l i
      · exfalso; apply hne
        have hx1 : x.1 = r.erase l := by
          ext j
          have hxj := congrArg (fun f : Fin h →₀ ℕ => f j) hx
          by_cases hj : j = l
          · subst hj
            by_cases h0 : x.1 j = 0
            · simp [h0]
            · simp [hx2, hri] at hxj
              exact False.elim (h0 hxj)
          · simp [hx2, hj] at hxj
            simp [hj, hxj]
        exact Prod.ext hx1 hx2
      · simp [MvPolynomial.coeff_monomial, Ne.symm hx2]
    · intro habs; exact absurd hmem habs
  · rw [ite_eq_right hri]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = Finsupp.single l i
    · by_cases h1 : x.1 ∈ p.support
      · exfalso
        have h0 := hp x.1 h1
        have hxj := congrArg (fun f : Fin h →₀ ℕ => f l) hx
        simp [h0, hx2] at hxj
        exact hri hxj.symm
      · simp [MvPolynomial.notMem_support_iff.mp h1]
    · simp [MvPolynomial.coeff_monomial, Ne.symm hx2]

private lemma coeff_mul_X_add_C_pow {h : ℕ} (p : MvPolynomial (Fin h) ℚ)
    (l : Fin h) (a : ℚ) (n : ℕ) (r : Fin h →₀ ℕ)
    (hp : ∀ m ∈ p.support, m l = 0) :
    (p * (MvPolynomial.X l + MvPolynomial.C a) ^ n).coeff r =
      ((n.choose (r l) : ℚ) * a ^ (n - r l)) * p.coeff (r.erase l) := by
  rw [add_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (p * (MvPolynomial.X l ^ i * MvPolynomial.C a ^ (n - i) * (n.choose i : MvPolynomial (Fin h) ℚ))).coeff r =
        if r l = i then p.coeff (r.erase l) * (a ^ (n - i) * (n.choose i : ℚ)) else 0 := by
    intro i _
    have hEq : MvPolynomial.X l ^ i * MvPolynomial.C a ^ (n - i) * (n.choose i : MvPolynomial (Fin h) ℚ) =
        MvPolynomial.monomial (Finsupp.single l i) (a ^ (n - i) * (n.choose i : ℚ)) := by
      rw [MvPolynomial.X_pow_eq_monomial, ← map_pow, MvPolynomial.C_apply,
        ← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin h) ℚ), MvPolynomial.C_apply,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
      simp
    rw [hEq]
    exact coeff_mul_monomial_single_of_zero p l i _ r hp
  rw [Finset.sum_congr rfl hterm]
  by_cases hle : r l ≤ n
  · rw [Finset.sum_eq_single (r l)]
    · simp [mul_comm]
    · intro i _ hne; simp [Ne.symm hne]
    · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) habs
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)]
    simp only [Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : r l ≠ i := by omega
    simp [hne]

private lemma support_prod_X_add_C_pow_zero {h : ℕ} (S : Finset (Fin h)) (a : ℚ) (k : Fin h →₀ ℕ)
    {l : Fin h} (hl : l ∉ S) :
    ∀ m ∈ (∏ j ∈ S, (MvPolynomial.X j + MvPolynomial.C a) ^ k j).support, m l = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro m hm
    simp [MvPolynomial.support_one] at hm
    simp [hm]
  | insert j S hj ih =>
    have hjl : j ≠ l := fun h => hl (h ▸ Finset.mem_insert_self j S)
    have hlS : l ∉ S := fun h => hl (Finset.mem_insert_of_mem h)
    intro m hm
    rw [Finset.prod_insert hj] at hm
    have hmul := MvPolynomial.support_mul _ _ hm
    rcases Finset.mem_add.mp hmul with ⟨m1, hm1, m2, hm2, rfl⟩
    have hm2_0 : m2 l = 0 := ih hlS m2 hm2
    have hm1_0 : m1 l = 0 := by
      have hpow : ∀ n : ℕ, ∀ u ∈ ((MvPolynomial.X j + MvPolynomial.C a) ^ n).support, u l = 0 := by
        intro n
        induction n with
        | zero =>
          intro u hu; simp [MvPolynomial.support_one] at hu; simp [hu]
        | succ n ihn =>
          intro u hu
          rw [pow_succ] at hu
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu) with ⟨u1, hu1, u2, hu2, rfl⟩
          have hu1_0 := ihn u1 hu1
          have hu2_0 : u2 l = 0 := by
            rcases Finset.mem_union.mp (MvPolynomial.support_add hu2) with hx | hc
            · simp [MvPolynomial.support_X] at hx; simp [hx, hjl.symm]
            · have := MvPolynomial.mem_support_iff.mp hc
              rw [MvPolynomial.coeff_C] at this
              by_cases hu0 : 0 = u2
              · subst hu0; simp
              · exact absurd (by simp [hu0]) this
          simp [hu1_0, hu2_0]
      exact hpow (k j) m1 hm1
    simp [hm1_0, hm2_0]

private lemma coeff_prod_X_add_C_pow {h : ℕ} (S : Finset (Fin h)) (a : ℚ) (k r : Fin h →₀ ℕ) :
    (∏ j ∈ S, (MvPolynomial.X j + MvPolynomial.C a) ^ k j).coeff r =
      if ∀ l ∉ S, r l = 0 then
        ∏ j ∈ S, ((k j).choose (r j) : ℚ) * a ^ (k j - r j)
      else 0 := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_const,
      MvPolynomial.coeff_one]
    by_cases hr : r = 0
    · simp [hr]
    · have : ¬ ∀ l : Fin h, r l = 0 := fun hall => hr (Finsupp.ext hall)
      rw [ite_eq_right (Ne.symm hr), ite_eq_right this]
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, mul_comm,
      coeff_mul_X_add_C_pow _ j a (k j) r (support_prod_X_add_C_pow_zero S a k hj),
      ih (r.erase j)]
    have hcond : (∀ l ∉ S, (r.erase j) l = 0) ↔ (∀ l ∉ insert j S, r l = 0) := by
      constructor
      · intro h l hl
        have hlj : l ≠ j := fun e => hl (e ▸ Finset.mem_insert_self j S)
        have hlS : l ∉ S := fun e => hl (Finset.mem_insert_of_mem e)
        have := h l hlS
        simpa [hlj] using this
      · intro h l hlS
        by_cases hlj : l = j
        · simp [hlj]
        · rw [Finsupp.erase_ne hlj]
          exact h l (by simp [hlj, hlS])
    by_cases hc : ∀ l ∉ insert j S, r l = 0
    · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, Finset.prod_insert hj]
      congr 1
      apply Finset.prod_congr rfl
      intro l hl
      have hlj : l ≠ j := fun e => hj (e ▸ hl)
      simp [hlj]
    · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc, mul_zero]

private lemma diagShift_monomial_coeff {h : ℕ} (a : ℚ) (k r : Fin h →₀ ℕ) :
    (diagShift a (MvPolynomial.monomial k (1 : ℚ))).coeff r =
      ∏ l : Fin h, ((k l).choose (r l) : ℚ) * a ^ (k l - r l) := by
  have hEq : diagShift a (MvPolynomial.monomial k (1 : ℚ)) =
      ∏ l : Fin h, (MvPolynomial.X l + MvPolynomial.C a) ^ k l := by
    rw [diagShift, MvPolynomial.aeval_monomial, map_one, one_mul]
    exact Finsupp.prod_fintype k (fun i e => (MvPolynomial.X i + MvPolynomial.C a) ^ e) (by intro; simp)
  rw [hEq, coeff_prod_X_add_C_pow]
  simp

private lemma diagShift_coeff {h : ℕ} (a : ℚ) (P : MvPolynomial (Fin h) ℚ) (r : Fin h →₀ ℕ) :
    (diagShift a P).coeff r =
      ∑ k ∈ P.support, P.coeff k * ∏ l : Fin h, ((k l).choose (r l) : ℚ) * a ^ (k l - r l) := by
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hsplit : MvPolynomial.monomial k (P.coeff k) =
      MvPolynomial.C (P.coeff k) * MvPolynomial.monomial k (1 : ℚ) := by
    rw [MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
  rw [hsplit, map_mul]
  have hC : diagShift (h := h) a (MvPolynomial.C (P.coeff k)) = MvPolynomial.C (P.coeff k) := by
    simp [diagShift]
  rw [hC, MvPolynomial.coeff_C_mul, diagShift_monomial_coeff]

/-- The binomial identity `C(q, q-s) C(q-s, q-t) = C(q, q-t) C(t, s)` for `s, t ≤ q`. -/
private lemma choose_box_identity {q s t : ℕ} (hs : s ≤ q) (ht : t ≤ q) :
    q.choose (q - s) * (q - s).choose (q - t) = q.choose (q - t) * t.choose s := by
  rw [Nat.choose_symm hs, Nat.choose_symm ht]
  by_cases hst : s ≤ t
  · have hA : (q - s).choose (q - t) = (q - s).choose (t - s) := by
      have hsym := (Nat.choose_symm (show q - t ≤ q - s by omega)).symm
      rw [show q - s - (q - t) = t - s by omega] at hsym
      exact hsym
    rw [hA]
    exact (Nat.choose_mul (n := q) (k := t) (s := s) hst).symm
  · have hlt1 : q - s < q - t := by omega
    have hlt2 : t < s := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2, mul_zero, mul_zero]

/-- Hasse evaluation functional `f ↦ [Z^w] f(Z + a)`. -/
private noncomputable def hasseEval {h : ℕ} (a : ℚ) (w : Fin h →₀ ℕ) :
    MvPolynomial (Fin h) ℚ →ₗ[ℚ] ℚ :=
  (MvPolynomial.lcoeff ℚ w).comp (diagShift a).toLinearMap

private lemma hasseEval_apply {h : ℕ} (a : ℚ) (w : Fin h →₀ ℕ) (f : MvPolynomial (Fin h) ℚ) :
    hasseEval a w f = (diagShift a f).coeff w := rfl

private lemma hasseEval_monomial {h : ℕ} (a : ℚ) (w t : Fin h →₀ ℕ) :
    hasseEval a w (MvPolynomial.monomial t (1 : ℚ)) =
      ∏ l : Fin h, ((t l).choose (w l) : ℚ) * a ^ (t l - w l) :=
  diagShift_monomial_coeff a t w

/-- Every term of a `Finset.univ` sum of natural numbers bounded by `cap` can be split to hit `n`. -/
private lemma exists_le_sum : ∀ {h : ℕ} (cap : Fin h → ℕ) (n : ℕ), n ≤ ∑ l, cap l →
    ∃ a : Fin h → ℕ, (∀ l, a l ≤ cap l) ∧ ∑ l, a l = n
  | 0, _, n, hle => by
    simp at hle; subst hle
    exact ⟨Fin.elim0, fun l => l.elim0, rfl⟩
  | h + 1, cap, n, hle => by
    rw [Fin.sum_univ_succ] at hle
    let a0 := min n (cap 0)
    have hrest : n - a0 ≤ ∑ i : Fin h, cap i.succ := by
      dsimp [a0]; omega
    rcases exists_le_sum (fun i => cap i.succ) (n - a0) hrest with ⟨a', ha'le, ha'sum⟩
    refine ⟨Fin.cons a0 a', ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ ?_ l
      · exact Nat.min_le_right _ _
      · intro i; exact ha'le i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ha'sum]
      dsimp [a0]; omega

/-- Given capacities `cap l` and demands `need u` summing to at most `∑ cap l`,
    allocate `e u l` with `∑ l, e u l = need u` and `∑ u, e u l ≤ cap l`. -/
private lemma exists_alloc {U : Type*} (t : Finset U) (need : U → ℕ) {h : ℕ} (cap : Fin h → ℕ)
    (hle : ∑ u ∈ t, need u ≤ ∑ l, cap l) :
    ∃ e : U → Fin h → ℕ, (∀ u ∈ t, ∑ l, e u l = need u) ∧ (∀ l, ∑ u ∈ t, e u l ≤ cap l) := by
  classical
  induction t using Finset.induction_on generalizing cap with
  | empty => exact ⟨fun _ _ => 0, by simp, by simp⟩
  | insert u t hu ih =>
    rw [Finset.sum_insert hu] at hle
    rcases exists_le_sum cap (need u) (by omega) with ⟨a, ha_le, ha_sum⟩
    have hrem : ∑ v ∈ t, need v ≤ ∑ l, (cap l - a l) := by
      have : ∑ l, (cap l - a l) + ∑ l, a l = ∑ l, cap l := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun l _ => Nat.sub_add_cancel (ha_le l))
      omega
    rcases ih (fun l => cap l - a l) hrem with ⟨e, he_sum, he_cap⟩
    refine ⟨fun v => if v = u then a else e v, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvt
      · simp [ha_sum]
      · have hne : v ≠ u := fun h => hu (h ▸ hvt)
        simp [hne, he_sum v hvt]
    · intro l
      rw [Finset.sum_insert hu]
      simp only [ite_true]
      have hsum_eq : ∑ v ∈ t, (if v = u then a else e v) l = ∑ v ∈ t, e v l := by
        apply Finset.sum_congr rfl
        intro v hv
        have hne : v ≠ u := fun h => hu (h ▸ hv)
        simp [hne]
      rw [hsum_eq]
      have := he_cap l
      have := ha_le l
      omega

private lemma coeff_prod_X_pow_mul {h : ℕ} (sstar w : Fin h →₀ ℕ) (g : MvPolynomial (Fin h) ℚ) :
    ((∏ l : Fin h, MvPolynomial.X l ^ sstar l) * g).coeff w =
      if ∀ l, sstar l ≤ w l then g.coeff (w - sstar) else 0 := by
  have hprod : (∏ l : Fin h, MvPolynomial.X l ^ sstar l) = MvPolynomial.monomial sstar (1 : ℚ) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    exact (Finsupp.prod_fintype sstar (fun i e => (MvPolynomial.X i : MvPolynomial (Fin h) ℚ) ^ e) (by intro; simp)).symm
  rw [hprod, mul_comm, MvPolynomial.coeff_mul]
  by_cases hle : ∀ l, sstar l ≤ w l
  · rw [ite_eq_left hle]
    have hmem : (w - sstar, sstar) ∈ Finset.antidiagonal w := by
      rw [Finset.mem_antidiagonal]
      ext l; simp [Nat.sub_add_cancel (hle l)]
    rw [Finset.sum_eq_single (w - sstar, sstar)]
    · simp [MvPolynomial.coeff_monomial]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = sstar
      · exfalso; apply hne
        have hx1 : x.1 = w - sstar := by
          ext l
          have := congrArg (fun f : Fin h →₀ ℕ => f l) hx
          simp [hx2] at this
          show x.1 l = w l - sstar l
          omega
        exact Prod.ext hx1 hx2
      · simp [MvPolynomial.coeff_monomial, Ne.symm hx2]
    · intro habs; exact absurd hmem habs
  · rw [ite_eq_right hle]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = sstar
    · exfalso; apply hle; intro l
      have := congrArg (fun f : Fin h →₀ ℕ => f l) hx
      simp [hx2] at this
      omega
    · simp [MvPolynomial.coeff_monomial, Ne.symm hx2]

private lemma diagShift_X_sub_C {h : ℕ} (a b : ℚ) (l : Fin h) :
    diagShift a (MvPolynomial.X l - MvPolynomial.C b) = MvPolynomial.X l + MvPolynomial.C (a - b) := by
  simp [diagShift, map_add, sub_eq_add_neg, add_assoc]

private lemma support_prod_coord_le {h : ℕ} {I : Type*} (S : Finset I)
    (g : I → MvPolynomial (Fin h) ℚ) (B : I → Fin h → ℕ)
    (hB : ∀ i ∈ S, ∀ t ∈ (g i).support, ∀ l, t l ≤ B i l) :
    ∀ t ∈ (∏ i ∈ S, g i).support, ∀ l, t l ≤ ∑ i ∈ S, B i l := by
  classical
  induction S using Finset.induction_on with
  | empty => intro t ht l; simp [MvPolynomial.support_one] at ht; simp [ht]
  | insert i S hi ih =>
    intro t ht l
    rw [Finset.prod_insert hi] at ht
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ ht) with ⟨t1, ht1, t2, ht2, rfl⟩
    rw [Finset.sum_insert hi]
    have h1 := hB i (Finset.mem_insert_self i S) t1 ht1 l
    have h2 := ih (fun j hj => hB j (Finset.mem_insert_of_mem hj)) t2 ht2 l
    simp; omega

private lemma hasse_box_contradiction {h : ℕ} (qv : Fin h → ℕ) {U : Type*} (s : Finset U)
    (hs : s.Nonempty) (α : U → ℚ) (hα : Set.InjOn α s) (P : U → MvPolynomial (Fin h) ℚ)
    (p : U → ℕ)
    (_hP0 : ∀ u ∈ s, P u ≠ 0)
    (hbox : ∀ u ∈ s, ∀ m ∈ (P u).support, ∀ l, m l ≤ qv l)
    (hp : ∀ u ∈ s, ∀ m ∈ (P u).support, p u ≤ m.degree)
    (hmin : ∀ u ∈ s, ∃ m ∈ (P u).support, m.degree = p u)
    (hm_le : ∑ u ∈ s, ((∑ l, qv l) - p u + 1) ≤ (∑ l, qv l) + 1)
    (hzero : ∀ t : Fin h →₀ ℕ, (∀ l, t l ≤ qv l) →
      t.degree ≤ (∑ u ∈ s, ((∑ l, qv l) - p u + 1)) - 1 →
      (∑ u ∈ s, diagShift (α u) (P u)).coeff (toFinsupp (fun l => qv l - t l)) = 0) :
    False := by
  classical
  set q := ∑ l : Fin h, qv l
  set d : U → ℕ := fun u => q - p u
  set m := ∑ u ∈ s, (d u + 1)
  have hpu_le_q : ∀ u ∈ s, p u ≤ q := by
    intro u hu
    rcases hmin u hu with ⟨k, hk, hdeg⟩
    rw [← hdeg, finsupp_degree_eq_sum]
    exact Finset.sum_le_sum (fun l _ => hbox u hu k hk l)
  -- Define W_u = { q - k | k ∈ supp(P u) } and γ(u, w)
  let W : U → Finset (Fin h →₀ ℕ) :=
    fun u => (P u).support.image (fun k => toFinsupp (fun l => qv l - k l))
  let γ : U → (Fin h →₀ ℕ) → ℚ :=
    fun u w => (∏ l : Fin h, ((qv l).choose (w l) : ℚ))⁻¹ *
      (P u).coeff (toFinsupp (fun l => qv l - w l))
  have hW_le_q : ∀ u ∈ s, ∀ w ∈ W u, ∀ l, w l ≤ qv l := by
    intro u _ w hw l
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    simp [toFinsupp_apply]
  have hW_deg_le : ∀ u ∈ s, ∀ w ∈ W u, w.degree ≤ d u := by
    intro u hu w hw
    rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
    have hk_le : ∀ l, k l ≤ qv l := hbox u hu k hk
    have hk_deg : p u ≤ k.degree := hp u hu k hk
    have hsum : (toFinsupp (fun l => qv l - k l)).degree + k.degree = q := by
      simp only [finsupp_degree_eq_sum, toFinsupp_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun l _ => Nat.sub_add_cancel (hk_le l))
    dsimp [d]; omega
  -- Define Λ(f) = ∑_{u ∈ s} ∑_{w ∈ W u} γ u w * hasseEval (α u) w f
  let Λ : MvPolynomial (Fin h) ℚ →ₗ[ℚ] ℚ :=
    ∑ u ∈ s, ∑ w ∈ W u, γ u w • hasseEval (α u) w
  have hΛ_apply : ∀ f, Λ f = ∑ u ∈ s, ∑ w ∈ W u, γ u w * hasseEval (α u) w f := by
    intro f; simp [Λ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  -- Step 1: Λ(X^t) = 0 for all t ≤ q with |t| ≤ m - 1
  have hΛ_mon : ∀ t : Fin h →₀ ℕ, (∀ l, t l ≤ qv l) → t.degree ≤ m - 1 →
      Λ (MvPolynomial.monomial t (1 : ℚ)) = 0 := by
    intro t ht hdeg
    have hcoeff0 := hzero t ht hdeg
    rw [MvPolynomial.coeff_sum] at hcoeff0
    have hfactor : (∑ u ∈ s, (diagShift (α u) (P u)).coeff (toFinsupp (fun l => qv l - t l))) =
        (∏ l : Fin h, ((qv l).choose (t l) : ℚ)) * Λ (MvPolynomial.monomial t (1 : ℚ)) := by
      rw [hΛ_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [diagShift_coeff, Finset.mul_sum]
      have hinj : Set.InjOn (fun k : Fin h →₀ ℕ => toFinsupp (fun l => qv l - k l)) (P u).support := by
        intro k1 hk1 k2 hk2 heq
        ext l
        have hl := congrArg (fun f : Fin h →₀ ℕ => f l) heq
        simp only [toFinsupp_apply] at hl
        have h1 := hbox u hu k1 hk1 l
        have h2 := hbox u hu k2 hk2 l
        omega
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro k hk
      set w : Fin h →₀ ℕ := toFinsupp (fun l => qv l - k l)
      have hkl : ∀ l, k l ≤ qv l := hbox u hu k hk
      have hqsubw : toFinsupp (fun l => qv l - w l) = k := by
        ext l; simp [w, toFinsupp_apply]; have := hkl l; omega
      have hpos : (∏ l : Fin h, ((qv l).choose (w l) : ℚ)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro l _
        exact_mod_cast (Nat.choose_pos (show w l ≤ qv l by simp [w, toFinsupp_apply])).ne'
      rw [hasseEval_monomial]
      dsimp [γ]
      rw [hqsubw]
      have hbinom : (∏ l : Fin h, ((qv l).choose (t l) : ℚ)) *
          (∏ l : Fin h, ((t l).choose (w l) : ℚ) * (α u) ^ (t l - w l)) =
          (∏ l : Fin h, ((qv l).choose (w l) : ℚ)) *
          (∏ l : Fin h, ((k l).choose (qv l - t l) : ℚ) * (α u) ^ (k l - (qv l - t l))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro l _
        have hwl : w l = qv l - k l := rfl
        have hkl_eq : k l = qv l - w l := by have := hkl l; omega
        have hwl_le : w l ≤ qv l := by omega
        have htl_le : t l ≤ qv l := ht l
        have hch := choose_box_identity hwl_le htl_le
        have hch_q : ((qv l).choose (qv l - w l) : ℚ) * ((qv l - w l).choose (qv l - t l) : ℚ) =
            ((qv l).choose (qv l - t l) : ℚ) * ((t l).choose (w l) : ℚ) := by
          exact_mod_cast hch
        rw [Nat.choose_symm hwl_le, Nat.choose_symm htl_le] at hch_q
        by_cases hwt : w l ≤ t l
        · have hexp : qv l - w l - (qv l - t l) = t l - w l := by omega
          rw [hkl_eq, hexp]
          calc ((qv l).choose (t l) : ℚ) * (((t l).choose (w l) : ℚ) * (α u) ^ (t l - w l))
              = (((qv l).choose (t l) : ℚ) * ((t l).choose (w l) : ℚ)) * (α u) ^ (t l - w l) := by ring
            _ = (((qv l).choose (w l) : ℚ) * ((qv l - w l).choose (qv l - t l) : ℚ)) * (α u) ^ (t l - w l) := by rw [← hch_q]
            _ = ((qv l).choose (w l) : ℚ) * (((qv l - w l).choose (qv l - t l) : ℚ) * (α u) ^ (t l - w l)) := by ring
        · have h1 : (t l).choose (w l) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h2 : (k l).choose (qv l - t l) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h1, h2]
      simp only [toFinsupp_apply]
      calc (P u).coeff k * ∏ l : Fin h, ((k l).choose (qv l - t l) : ℚ) * (α u) ^ (k l - (qv l - t l))
          = (∏ l : Fin h, ((qv l).choose (w l) : ℚ)) *
              ((∏ l : Fin h, ((qv l).choose (w l) : ℚ))⁻¹ * (P u).coeff k *
              ∏ l : Fin h, ((k l).choose (qv l - t l) : ℚ) * (α u) ^ (k l - (qv l - t l))) := by
                rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
        _ = (∏ l : Fin h, ((qv l).choose (w l) : ℚ))⁻¹ * (P u).coeff k *
              ((∏ l : Fin h, ((qv l).choose (w l) : ℚ)) *
              ∏ l : Fin h, ((k l).choose (qv l - t l) : ℚ) * (α u) ^ (k l - (qv l - t l))) := by
                ring
        _ = (∏ l : Fin h, ((qv l).choose (w l) : ℚ))⁻¹ * (P u).coeff k *
              ((∏ l : Fin h, ((qv l).choose (t l) : ℚ)) *
              ∏ l : Fin h, ((t l).choose (w l) : ℚ) * (α u) ^ (t l - w l)) := by
                rw [hbinom]
        _ = (∏ l : Fin h, ((qv l).choose (t l) : ℚ)) *
              ((∏ l : Fin h, ((qv l).choose (w l) : ℚ))⁻¹ * (P u).coeff k *
              ∏ l : Fin h, ((t l).choose (w l) : ℚ) * (α u) ^ (t l - w l)) := by
                ring
    rw [hfactor] at hcoeff0
    have hq_pos : (∏ l : Fin h, ((qv l).choose (t l) : ℚ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro l _
      exact_mod_cast (Nat.choose_pos (ht l)).ne'
    exact (mul_eq_zero.mp hcoeff0).resolve_left hq_pos
  -- Step 2: Λ(f) = 0 for every f with box degree ≤ q and total degree ≤ m - 1
  have hΛ_kill : ∀ f : MvPolynomial (Fin h) ℚ,
      (∀ t ∈ f.support, (∀ l, t l ≤ qv l) ∧ t.degree ≤ m - 1) → Λ f = 0 := by
    intro f hf
    rw [f.as_sum, map_sum]
    apply Finset.sum_eq_zero
    intro t ht
    have hmon := hΛ_mon t (hf t ht).1 (hf t ht).2
    rw [show MvPolynomial.monomial t (f.coeff t) = f.coeff t • MvPolynomial.monomial t (1 : ℚ) by
      simp [MvPolynomial.smul_monomial]]
    rw [map_smul, smul_eq_mul, hmon, mul_zero]
  -- Step 3: Pick u1 ∈ s, minimal-degree monomial k* ∈ supp(P u1), set s* = q - k*
  obtain ⟨u1, hu1⟩ := hs
  rcases hmin u1 hu1 with ⟨kstar, hkstar, hkstar_deg⟩
  let sstar : Fin h →₀ ℕ := toFinsupp (fun l => qv l - kstar l)
  have hsstar_mem : sstar ∈ W u1 := Finset.mem_image_of_mem _ hkstar
  have hsstar_le_q : ∀ l, sstar l ≤ qv l := fun l => by simp [sstar, toFinsupp_apply]
  have hsstar_deg : sstar.degree = d u1 := by
    have hsum : sstar.degree + kstar.degree = q := by
      simp only [sstar, finsupp_degree_eq_sum, toFinsupp_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun l _ => Nat.sub_add_cancel (hbox u1 hu1 kstar hkstar l))
    dsimp [d]; omega
  -- Step 4: Allocate e u l for u ∈ s.erase u1
  have hneed_le : ∑ u ∈ s.erase u1, (d u + 1) ≤ ∑ l : Fin h, (qv l - sstar l) := by
    have hm_split : m = (d u1 + 1) + ∑ u ∈ s.erase u1, (d u + 1) := by
      dsimp [m]; rw [add_comm]; exact (Finset.sum_erase_add s (fun u => d u + 1) hu1).symm
    have hcap_sum : ∑ l : Fin h, (qv l - sstar l) + sstar.degree = q := by
      rw [finsupp_degree_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun l _ => Nat.sub_add_cancel (hsstar_le_q l))
    omega
  rcases exists_alloc (s.erase u1) (fun u => d u + 1) (fun l => qv l - sstar l) hneed_le with
    ⟨e, he_sum, he_cap⟩
  -- Step 5: Construct the test polynomial f
  let f : MvPolynomial (Fin h) ℚ :=
    (∏ l : Fin h, (MvPolynomial.X l - MvPolynomial.C (α u1)) ^ sstar l) *
    (∏ u ∈ s.erase u1, ∏ l : Fin h, (MvPolynomial.X l - MvPolynomial.C (α u)) ^ e u l)
  -- Helper: support bound for (X l - C a)^n
  have hsupp_lin : ∀ (l : Fin h) (a : ℚ) (n : ℕ),
      ∀ t ∈ ((MvPolynomial.X l - MvPolynomial.C a) ^ n).support,
        (∀ j, j ≠ l → t j = 0) ∧ t l ≤ n := by
    intro l a n
    induction n with
    | zero =>
      intro t ht; simp [MvPolynomial.support_one] at ht; simp [ht]
    | succ n ih =>
      intro t ht
      rw [pow_succ] at ht
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ ht) with ⟨t1, ht1, t2, ht2, rfl⟩
      have h1 := ih t1 ht1
      have h2 : (∀ j, j ≠ l → t2 j = 0) ∧ t2 l ≤ 1 := by
        rw [sub_eq_add_neg] at ht2
        rcases Finset.mem_union.mp (MvPolynomial.support_add ht2) with hx | hc
        · simp [MvPolynomial.support_X] at hx; subst hx
          exact ⟨fun j hj => by simp [hj], by simp⟩
        · have := MvPolynomial.mem_support_iff.mp hc
          rw [← map_neg, MvPolynomial.coeff_C] at this
          by_cases hu0 : 0 = t2
          · subst hu0; exact ⟨fun _ _ => rfl, by simp⟩
          · exact absurd (by simp [hu0]) this
      exact ⟨fun j hj => by simp [h1.1 j hj, h2.1 j hj], by simp; omega⟩
  -- f has box degree ≤ q and total degree ≤ m - 1
  have hf_bounds : ∀ t ∈ f.support, (∀ l, t l ≤ qv l) ∧ t.degree ≤ m - 1 := by
    intro t ht
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ ht) with ⟨t1, ht1, t2, ht2, rfl⟩
    have ht1_le : ∀ l, t1 l ≤ sstar l := by
      have h := support_prod_coord_le Finset.univ
        (fun l : Fin h => ((MvPolynomial.X l - MvPolynomial.C (α u1) : MvPolynomial (Fin h) ℚ) ^ sstar l))
        (fun l j => if j = l then sstar l else 0)
        (fun l _ u hu j => by
          have := hsupp_lin l (α u1) (sstar l) u hu
          by_cases hjl : j = l
          · subst hjl; simp [this.2]
          · simp [hjl, this.1 j hjl])
        t1 ht1
      intro l; simpa using h l
    have ht2_le : ∀ l, t2 l ≤ ∑ u ∈ s.erase u1, e u l := by
      have h := support_prod_coord_le (s.erase u1)
        (fun u => ∏ l : Fin h, ((MvPolynomial.X l - MvPolynomial.C (α u) : MvPolynomial (Fin h) ℚ) ^ e u l))
        e
        (fun u _ v hv l => by
          have h' := support_prod_coord_le Finset.univ
            (fun j : Fin h => ((MvPolynomial.X j - MvPolynomial.C (α u) : MvPolynomial (Fin h) ℚ) ^ e u j))
            (fun j k => if k = j then e u j else 0)
            (fun j _ w hw k => by
              have := hsupp_lin j (α u) (e u j) w hw
              by_cases hkj : k = j
              · subst hkj; simp [this.2]
              · simp [hkj, this.1 k hkj])
            v hv l
          simpa using h')
        t2 (by convert ht2)
      exact h
    constructor
    · intro l
      have := ht1_le l
      have := ht2_le l
      have := he_cap l
      have := hsstar_le_q l
      simp; omega
    · have hm_split : m = (d u1 + 1) + ∑ u ∈ s.erase u1, (d u + 1) := by
        dsimp [m]; rw [add_comm]; exact (Finset.sum_erase_add s (fun u => d u + 1) hu1).symm
      have hsum_e : ∑ l : Fin h, ∑ u ∈ s.erase u1, e u l = ∑ u ∈ s.erase u1, (d u + 1) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun u hu => he_sum u hu)
      have hdeg1 : t1.degree ≤ d u1 := by
        rw [← hsstar_deg, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
        exact Finset.sum_le_sum (fun l _ => ht1_le l)
      have hdeg2 : t2.degree ≤ ∑ u ∈ s.erase u1, (d u + 1) := by
        rw [← hsum_e, finsupp_degree_eq_sum]
        exact Finset.sum_le_sum (fun l _ => ht2_le l)
      rw [map_add]
      omega
  have hΛf_zero : Λ f = 0 := hΛ_kill f hf_bounds
  -- Step 6: Compute Λ(f) = γ(u1, s*) * ∏_{u ≠ u1} (α u1 - α u)^{d u + 1} ≠ 0
  have hterm_other : ∀ u ∈ s, u ≠ u1 → ∀ w ∈ W u, hasseEval (α u) w f = 0 := by
    intro u hu hne w hw
    have hu_er : u ∈ s.erase u1 := Finset.mem_erase.mpr ⟨hne, hu⟩
    rw [hasseEval_apply]
    dsimp [f]
    rw [← Finset.mul_prod_erase (s.erase u1) _ hu_er, map_mul, map_mul]
    have hfac : diagShift (α u) (∏ l : Fin h, (MvPolynomial.X l - MvPolynomial.C (α u)) ^ e u l) =
        ∏ l : Fin h, MvPolynomial.X l ^ e u l := by
      rw [map_prod]; apply Finset.prod_congr rfl; intro l _
      rw [map_pow, diagShift_X_sub_C, sub_self, map_zero, add_zero]
    rw [hfac]
    have hring : ∀ (A B C : MvPolynomial (Fin h) ℚ), A * (B * C) = B * (A * C) := fun A B C => by ring
    have hfac_fs : (∏ l : Fin h, MvPolynomial.X l ^ e u l : MvPolynomial (Fin h) ℚ) =
        ∏ l : Fin h, MvPolynomial.X l ^ (toFinsupp (e u)) l := rfl
    rw [hring, hfac_fs, coeff_prod_X_pow_mul (toFinsupp (e u))]
    have hnot : ¬ ∀ l, toFinsupp (e u) l ≤ w l := by
      intro hall
      have hle_deg : d u + 1 ≤ w.degree := by
        rw [← he_sum u hu_er, finsupp_degree_eq_sum]
        exact Finset.sum_le_sum (fun l _ => hall l)
      have := hW_deg_le u hu w hw
      omega
    rw [ite_eq_right hnot]
  have hterm_u1 : ∀ w ∈ W u1, w ≠ sstar → hasseEval (α u1) w f = 0 := by
    intro w hw hne
    rw [hasseEval_apply]
    dsimp [f]
    have hfac : diagShift (α u1) (∏ l : Fin h, (MvPolynomial.X l - MvPolynomial.C (α u1)) ^ sstar l) =
        ∏ l : Fin h, MvPolynomial.X l ^ sstar l := by
      rw [map_prod]; apply Finset.prod_congr rfl; intro l _
      rw [map_pow, diagShift_X_sub_C, sub_self, map_zero, add_zero]
    rw [map_mul, hfac, coeff_prod_X_pow_mul sstar]
    have hnot : ¬ ∀ l, sstar l ≤ w l := by
      intro hall
      have hdeg_le : w.degree ≤ sstar.degree := by
        rw [hsstar_deg]; exact hW_deg_le u1 hu1 w hw
      apply hne; ext l
      by_contra hl_ne
      have hlt : sstar l < w l := Nat.lt_of_le_of_ne (hall l) (Ne.symm hl_ne)
      have hsum_lt : sstar.degree < w.degree := by
        rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum]
        exact Finset.sum_lt_sum (fun j _ => hall j) ⟨l, Finset.mem_univ l, hlt⟩
      omega
    rw [ite_eq_right hnot]
  have hterm_sstar : hasseEval (α u1) sstar f =
      ∏ u ∈ s.erase u1, (α u1 - α u) ^ (d u + 1) := by
    rw [hasseEval_apply]
    dsimp [f]
    have hfac : diagShift (α u1) (∏ l : Fin h, (MvPolynomial.X l - MvPolynomial.C (α u1)) ^ sstar l) =
        ∏ l : Fin h, MvPolynomial.X l ^ sstar l := by
      rw [map_prod]; apply Finset.prod_congr rfl; intro l _
      rw [map_pow, diagShift_X_sub_C, sub_self, map_zero, add_zero]
    rw [map_mul, hfac, coeff_prod_X_pow_mul sstar, ite_eq_left (fun _ => le_rfl), tsub_self]
    rw [← MvPolynomial.constantCoeff_eq, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro u hu
    rw [map_prod, map_prod]
    have hprod_eq : ∏ l : Fin h, MvPolynomial.constantCoeff
        (diagShift (α u1) ((MvPolynomial.X l - MvPolynomial.C (α u)) ^ e u l)) =
        ∏ l : Fin h, (α u1 - α u) ^ e u l := by
      apply Finset.prod_congr rfl
      intro l _
      rw [map_pow, diagShift_X_sub_C, map_pow, map_add, MvPolynomial.constantCoeff_X,
        MvPolynomial.constantCoeff_C, zero_add]
    rw [hprod_eq, Finset.prod_pow_eq_pow_sum, he_sum u hu]
  have hΛf_eq : Λ f = γ u1 sstar * ∏ u ∈ s.erase u1, (α u1 - α u) ^ (d u + 1) := by
    rw [hΛ_apply, Finset.sum_eq_single u1]
    · rw [Finset.sum_eq_single sstar]
      · rw [hterm_sstar]
      · intro w hw hne; rw [hterm_u1 w hw hne, mul_zero]
      · intro habs; exact absurd hsstar_mem habs
    · intro u hu hne
      apply Finset.sum_eq_zero
      intro w hw; rw [hterm_other u hu hne w hw, mul_zero]
    · intro habs; exact absurd hu1 habs
  have hγ_ne : γ u1 sstar ≠ 0 := by
    dsimp [γ]
    have hpos : (∏ l : Fin h, ((qv l).choose (sstar l) : ℚ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro l _
      exact_mod_cast (Nat.choose_pos (hsstar_le_q l)).ne'
    have hqsub : toFinsupp (fun l => qv l - sstar l) = kstar := by
      ext l; simp [sstar, toFinsupp_apply]
      have := hbox u1 hu1 kstar hkstar l; omega
    rw [hqsub]
    exact mul_ne_zero (inv_ne_zero hpos) (MvPolynomial.mem_support_iff.mp hkstar)
  have hprod_ne : (∏ u ∈ s.erase u1, (α u1 - α u) ^ (d u + 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    rcases Finset.mem_erase.mp hu with ⟨hne, hus⟩
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun heq => hne (hα hus hu1 heq.symm)))
  exact mul_ne_zero hγ_ne hprod_ne (hΛf_eq.symm.trans hΛf_zero)

/-- **Lemma 2.3** (box-degree Hermite–Hasse shifted-sum bound, characteristic `0`). -/
theorem hasse_box_bound {h : ℕ} (qv : Fin h → ℕ) {U : Type*} (s : Finset U) (hs : s.Nonempty)
    (α : U → ℚ) (hα : Set.InjOn α s) (P : U → MvPolynomial (Fin h) ℚ) (p : U → ℕ)
    (hP0 : ∀ u ∈ s, P u ≠ 0)
    (hbox : ∀ u ∈ s, ∀ m ∈ (P u).support, ∀ l, m l ≤ qv l)
    (hp : ∀ u ∈ s, ∀ m ∈ (P u).support, p u ≤ m.degree) :
    ((∑ u ∈ s, diagShift (α u) (P u)) = 0 →
        ((∑ l, qv l : ℕ) : ℤ) + 1 - ∑ u ∈ s, (((∑ l, qv l : ℕ) : ℤ) - p u + 1) ≤ -1) ∧
    ((∑ u ∈ s, diagShift (α u) (P u)) ≠ 0 →
        ((∑ l, qv l : ℕ) : ℤ) + 1 - ∑ u ∈ s, (((∑ l, qv l : ℕ) : ℤ) - p u + 1) ≤
          ((∑ u ∈ s, diagShift (α u) (P u)).totalDegree : ℤ)) := by
  classical
  set q := ∑ l : Fin h, qv l
  -- Replace p by the true minimum total degree p' u ≥ p u attained on supp(P u)
  let p' : U → ℕ := fun u =>
    if hu : (P u).support.Nonempty then (P u).support.inf' hu Finsupp.degree else 0
  have hp_le_p' : ∀ u ∈ s, p u ≤ p' u := by
    intro u hu
    have hne : (P u).support.Nonempty := MvPolynomial.support_nonempty.mpr (hP0 u hu)
    dsimp [p']; rw [dite_eq_left hne]
    exact Finset.le_inf' hne _ (hp u hu)
  have hp'_le : ∀ u ∈ s, ∀ m ∈ (P u).support, p' u ≤ m.degree := by
    intro u hu m hm
    have hne : (P u).support.Nonempty := ⟨m, hm⟩
    dsimp [p']; rw [dite_eq_left hne]
    exact Finset.inf'_le _ hm
  have hp'_min : ∀ u ∈ s, ∃ m ∈ (P u).support, m.degree = p' u := by
    intro u hu
    have hne : (P u).support.Nonempty := MvPolynomial.support_nonempty.mpr (hP0 u hu)
    dsimp [p']; rw [dite_eq_left hne]
    obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_inf' hne Finsupp.degree
    exact ⟨m, hm, heq.symm⟩
  have hp'_le_q : ∀ u ∈ s, p' u ≤ q := by
    intro u hu
    rcases hp'_min u hu with ⟨m, hm, hdeg⟩
    rw [← hdeg, finsupp_degree_eq_sum]
    exact Finset.sum_le_sum (fun l _ => hbox u hu m hm l)
  have hp_le_q : ∀ u ∈ s, p u ≤ q := fun u hu => (hp_le_p' u hu).trans (hp'_le_q u hu)
  have hmono : ((q : ℤ) + 1 - ∑ u ∈ s, ((q : ℤ) - p u + 1)) ≤
      ((q : ℤ) + 1 - ∑ u ∈ s, ((q : ℤ) - p' u + 1)) := by
    have : ∑ u ∈ s, ((q : ℤ) - p' u + 1) ≤ ∑ u ∈ s, ((q : ℤ) - p u + 1) := by
      apply Finset.sum_le_sum
      intro u hu
      have := hp_le_p' u hu
      omega
    omega
  set m' := ∑ u ∈ s, (q - p' u + 1)
  have hm'_pos : 1 ≤ m' := by
    obtain ⟨u, hu⟩ := hs
    have h1 := Finset.single_le_sum (fun v _ => Nat.zero_le (q - p' v + 1)) hu
    omega
  have hm'_cast : (m' : ℤ) = ∑ u ∈ s, ((q : ℤ) - p' u + 1) := by
    simp only [m', Nat.cast_sum, Nat.cast_add, Nat.cast_one]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Nat.cast_sub (hp'_le_q u hu)]
  constructor
  · intro hS0
    by_contra hnot
    have hm'_le : m' ≤ q + 1 := by
      have : (m' : ℤ) ≤ (q : ℤ) + 1 := by omega
      exact_mod_cast this
    exact hasse_box_contradiction qv s hs α hα P p' hP0 hbox hp'_le hp'_min hm'_le
      (fun t _ _ => by simp [hS0])
  · intro hSne
    by_contra hnot
    set D := (∑ u ∈ s, diagShift (α u) (P u)).totalDegree
    have hDm : D + m' ≤ q := by
      have : (D : ℤ) + (m' : ℤ) ≤ (q : ℤ) := by omega
      exact_mod_cast this
    have hm'_le : m' ≤ q + 1 := by omega
    exact hasse_box_contradiction qv s hs α hα P p' hP0 hbox hp'_le hp'_min hm'_le
      (fun t ht hdeg => by
        change t.degree ≤ m' - 1 at hdeg
        by_contra hne_coeff
        have hmem : toFinsupp (fun l => qv l - t l) ∈ (∑ u ∈ s, diagShift (α u) (P u)).support :=
          MvPolynomial.mem_support_iff.mpr hne_coeff
        have hleD : (toFinsupp (fun l => qv l - t l)).degree ≤ D := by
          have := MvPolynomial.le_totalDegree hmem
          rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
          simpa [Finsupp.sum] using this
        have hsum : (toFinsupp (fun l => qv l - t l)).degree + t.degree = q := by
          simp only [finsupp_degree_eq_sum, toFinsupp_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun l _ => Nat.sub_add_cancel (ht l))
        omega)

end PolyProgComplexityLengthFive

end
