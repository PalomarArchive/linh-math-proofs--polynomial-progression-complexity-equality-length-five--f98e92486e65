module

public import WeightLemmas
public import Pencil

@[expose] public section

/-!
# BadShape: mixed top monomials are impossible below the root (Theorem 1.1(3c), `L ≥ 1`)

Let `Cs` be a bottom spine cluster (a star at splitting degree `ds`: `b_j = α_j t^{ds} + …`
with distinct `α_j`), all `deg R_j ≤ M` on `Cs`, and suppose the shifted top sum
`Z = ∑_{j ∈ Cs} H_j(y + α_j t^{ds})` (`H_j` = degree-`M` part of `R_j`) has all `y`-degrees
`≤ M − s + 1` (`s = |Cs|`).  Extracting `[y^{k−u} t^{u·ds}] Z` for `|u| ≤ s − 2` gives
`∑_j [U^k]H_j · α_j^{|u|} = 0`, so `[U^k]H_j = λ_k w_j` (`lagW_kernel`).  For `|u| = s − 1` the
coefficient of `y^{k−u} t^{u·ds}` in `S_{Cs}` is `binom(k,u) λ_k ≠ 0` (`sum_lagW_mul_pow_top`).
Its `D'`-weight is `(M − s + 1) D' + (s − 1) ds`, which is the top `D'`-weight of `S_{Cs}` (a top
monomial of `y`-degree `≤ M − s + 1` exists and every monomial has `ds`-weight `≤ M·ds`).  If
`k_{l₂} ≥ 1` and `|k| − k_{l₂} ≥ s − 2`, choose `u ≤ k` with `u_{l₂} = 1`: per-factor
divisibility at the parent scale `D'` forces `D' ∣ ds`, impossible as `0 < ds < D'`.

Main result: `bad_shape_contra`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

/-- Monomial `y^{k' − u} t^{u·D}` in `PRing h`. -/
private noncomputable def monomOf {h : ℕ} (k' u : Fin h →₀ ℕ) (D : ℕ) : Fin h × Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if v.2 = 0 then k' v.1 - u v.1 else u v.1 * D

private lemma monomOf_left {h : ℕ} (k' u : Fin h →₀ ℕ) (D : ℕ) (l : Fin h) :
    monomOf k' u D (l, 0) = k' l - u l := by
  simp [monomOf]

private lemma monomOf_right {h : ℕ} (k' u : Fin h →₀ ℕ) (D : ℕ) (l : Fin h) :
    monomOf k' u D (l, 1) = u l * D := by
  simp [monomOf]

private lemma exists_le_degree_eq {h : ℕ} (k : Fin h →₀ ℕ) (e : ℕ) (he : e ≤ k.degree) :
    ∃ u : Fin h →₀ ℕ, u ≤ k ∧ u.degree = e := by
  induction e with
  | zero => exact ⟨0, bot_le, by simp⟩
  | succ e ih =>
    rcases ih (Nat.le_of_succ_le he) with ⟨u, hu, hdeg⟩
    have hex : ∃ l : Fin h, u l < k l := by
      by_contra hnone
      push Not at hnone
      have heq : k = u := Finsupp.ext fun l => le_antisymm (hnone l) (hu l)
      rw [heq, hdeg] at he
      omega
    rcases hex with ⟨l, hl⟩
    refine ⟨u + Finsupp.single l 1, ?_, ?_⟩
    · intro l'
      by_cases hll : l' = l
      · subst hll; simp; omega
      · simp [hll]; exact hu l'
    · rw [map_add, hdeg, Finsupp.degree_single]

private lemma coeff_shift_single_pow {h : ℕ} (a : ℚ) (D : ℕ) (hD : 1 ≤ D) (l : Fin h) (n : ℕ)
    (m : Fin h × Fin 2 →₀ ℕ) :
    ((MvPolynomial.X (l, 0) + MvPolynomial.C a * MvPolynomial.X (l, 1) ^ D : PRing h) ^ n).coeff m =
      if (∀ v : Fin h × Fin 2, v.1 ≠ l → m v = 0) ∧
         (∃ r ≤ n, m (l, 0) = n - r ∧ m (l, 1) = r * D)
      then (n.choose (m (l, 1) / D) : ℚ) * a ^ (m (l, 1) / D)
      else 0 := by
  rw [add_comm, add_pow, MvPolynomial.coeff_sum]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      ((MvPolynomial.C a * MvPolynomial.X (l, 1) ^ D : PRing h) ^ r *
        MvPolynomial.X (l, 0) ^ (n - r) * (n.choose r : PRing h)).coeff m =
      if m = Finsupp.single (l, 0) (n - r) + Finsupp.single (l, 1) (r * D)
      then (n.choose r : ℚ) * a ^ r
      else 0 := by
    intro r _
    have hpow : (MvPolynomial.C a * MvPolynomial.X (l, 1) ^ D : PRing h) ^ r *
        MvPolynomial.X (l, 0) ^ (n - r) * (n.choose r : PRing h) =
        MvPolynomial.monomial (Finsupp.single (l, 0) (n - r) + Finsupp.single (l, 1) (r * D))
          ((n.choose r : ℚ) * a ^ r) := by
      rw [mul_pow, ← map_pow, ← pow_mul, MvPolynomial.monomial_eq]
      rw [Finsupp.prod_add_index' (by intro _; simp) (by intro _ _ _; rw [pow_add]),
        Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
      rw [map_mul, map_natCast, map_pow, mul_comm r D]
      ring
    rw [hpow, MvPolynomial.coeff_monomial]
    by_cases heq : Finsupp.single (l, 0) (n - r) + Finsupp.single (l, 1) (r * D) = m
    · rw [ite_eq_left heq, ite_eq_left heq.symm]
    · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]
  rw [Finset.sum_congr rfl hterm]
  have hm_eq_iff : ∀ r : ℕ,
      (m = Finsupp.single (l, 0) (n - r) + Finsupp.single (l, 1) (r * D)) ↔
      (∀ v : Fin h × Fin 2, v.1 ≠ l → m v = 0) ∧ m (l, 0) = n - r ∧ m (l, 1) = r * D := by
    intro r
    constructor
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨l', i⟩ hne
        simp [hne]
      · simp
      · simp
    · rintro ⟨hout, h0, h1⟩
      ext ⟨l', i⟩
      by_cases hll : l' = l
      · subst hll
        fin_cases i
        · simp [h0]
        · simp [h1]
      · simp [hout (l', i) hll, hll]
  split_ifs with hcond
  · rcases hcond with ⟨hout, r, hrn, h0, h1⟩
    rw [Finset.sum_eq_single r]
    · have hr_eq : m (l, 1) / D = r := by
        rw [h1, Nat.mul_div_cancel r (by omega)]
      rw [ite_eq_left ((hm_eq_iff r).mpr ⟨hout, h0, h1⟩), hr_eq]
    · intro r' _ hne
      have hnot : ¬ (m = Finsupp.single (l, 0) (n - r') + Finsupp.single (l, 1) (r' * D)) := by
        intro heq
        have h1' := ((hm_eq_iff r').mp heq).2.2
        have : r' * D = r * D := h1'.symm.trans h1
        exact hne (Nat.eq_of_mul_eq_mul_right (by omega) this)
      rw [ite_eq_right hnot]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hrn))).elim
  · apply Finset.sum_eq_zero
    intro r hr
    have hnot : ¬ (m = Finsupp.single (l, 0) (n - r) + Finsupp.single (l, 1) (r * D)) := by
      intro heq
      rcases (hm_eq_iff r).mp heq with ⟨hout, h0, h1⟩
      exact hcond ⟨hout, r, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), h0, h1⟩
    rw [ite_eq_right hnot]

private lemma coeff_shift_prod_pow {h : ℕ} (a : ℚ) (D : ℕ) (hD : 1 ≤ D) (k₀ : Fin h →₀ ℕ)
    (S : Finset (Fin h)) (m : Fin h × Fin 2 →₀ ℕ) :
    (∏ l ∈ S, (MvPolynomial.X (l, 0) + MvPolynomial.C a * MvPolynomial.X (l, 1) ^ D : PRing h) ^
        (k₀ l)).coeff m =
      if (∀ l, (l ∈ S → ∃ r ≤ k₀ l, m (l, 0) = k₀ l - r ∧ m (l, 1) = r * D) ∧
               (l ∉ S → m (l, 0) = 0 ∧ m (l, 1) = 0))
      then ∏ l ∈ S, ((k₀ l).choose (m (l, 1) / D) : ℚ) * a ^ (m (l, 1) / D)
      else 0 := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, true_and]
    have hm0 : (∀ l : Fin h, m (l, 0) = 0 ∧ m (l, 1) = 0) ↔ m = 0 := by
      constructor
      · intro h0
        ext ⟨l, i⟩
        fin_cases i
        · exact (h0 l).1
        · exact (h0 l).2
      · rintro rfl l
        simp
    by_cases h0 : m = 0
    · simp [h0]
    · simp [h0, MvPolynomial.coeff_one, Ne.symm h0, hm0]
  | @insert l S hl ih =>
    rw [Finset.prod_insert hl, MvPolynomial.coeff_mul]
    let m₁ : Fin h × Fin 2 →₀ ℕ :=
      Finsupp.single (l, 0) (m (l, 0)) + Finsupp.single (l, 1) (m (l, 1))
    let m₂ : Fin h × Fin 2 →₀ ℕ := m - m₁
    have hm_split : m₁ + m₂ = m := by
      ext ⟨l', i⟩
      by_cases hll : l' = l
      · subst hll
        fin_cases i <;> simp [m₁, m₂]
      · fin_cases i <;> simp [m₁, m₂, hll]
    have hm₁_out : ∀ v : Fin h × Fin 2, v.1 ≠ l → m₁ v = 0 := by
      rintro ⟨l', i⟩ hne
      simp [m₁, hne]
    have hm₁_0 : m₁ (l, 0) = m (l, 0) := by simp [m₁]
    have hm₁_1 : m₁ (l, 1) = m (l, 1) := by simp [m₁]
    have hm₂_l : m₂ (l, 0) = 0 ∧ m₂ (l, 1) = 0 := by
      simp [m₁, m₂]
    have hm₂_other : ∀ l' : Fin h, l' ≠ l → m₂ (l', 0) = m (l', 0) ∧ m₂ (l', 1) = m (l', 1) := by
      intro l' hne
      simp [m₁, m₂, hne]
    have hsum_eq :
        ∑ x ∈ Finset.antidiagonal m,
          ((MvPolynomial.X (l, 0) + MvPolynomial.C a * MvPolynomial.X (l, 1) ^ D : PRing h) ^
            (k₀ l)).coeff x.1 *
          (∏ l' ∈ S, (MvPolynomial.X (l', 0) +
            MvPolynomial.C a * MvPolynomial.X (l', 1) ^ D : PRing h) ^ (k₀ l')).coeff x.2 =
        ((MvPolynomial.X (l, 0) + MvPolynomial.C a * MvPolynomial.X (l, 1) ^ D : PRing h) ^
          (k₀ l)).coeff m₁ *
        (∏ l' ∈ S, (MvPolynomial.X (l', 0) +
          MvPolynomial.C a * MvPolynomial.X (l', 1) ^ D : PRing h) ^ (k₀ l')).coeff m₂ := by
      rw [Finset.sum_eq_single (m₁, m₂)]
      · intro x hx hne
        have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        rw [coeff_shift_single_pow a D hD l (k₀ l) x.1, ih x.2]
        by_cases h1 : (∀ v : Fin h × Fin 2, v.1 ≠ l → x.1 v = 0) ∧
            ∃ r ≤ k₀ l, x.1 (l, 0) = k₀ l - r ∧ x.1 (l, 1) = r * D
        · by_cases h2 : ∀ l', (l' ∈ S → ∃ r ≤ k₀ l', x.2 (l', 0) = k₀ l' - r ∧
              x.2 (l', 1) = r * D) ∧ (l' ∉ S → x.2 (l', 0) = 0 ∧ x.2 (l', 1) = 0)
          · exfalso
            apply hne
            have hx1 : x.1 = m₁ := by
              ext ⟨l', i⟩
              have hv := congrArg (fun f : Fin h × Fin 2 →₀ ℕ => f (l', i)) hadd
              by_cases hll : l' = l
              · subst hll
                have hl2 := (h2 l').2 hl
                fin_cases i
                · change x.1 (l', 0) + x.2 (l', 0) = m (l', 0) at hv
                  rw [hl2.1, add_zero] at hv
                  simp [m₁, hv]
                · change x.1 (l', 1) + x.2 (l', 1) = m (l', 1) at hv
                  rw [hl2.2, add_zero] at hv
                  simp [m₁, hv]
              · simp [m₁, h1.1 (l', i) hll, hll]
            have hx2 : x.2 = m₂ := by
              rw [hx1] at hadd
              exact add_left_cancel (hadd.trans hm_split.symm)
            exact Prod.ext hx1 hx2
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_antidiagonal.mpr hm_split)).elim
    rw [hsum_eq, coeff_shift_single_pow a D hD l (k₀ l) m₁, ih m₂]
    have hiff :
        (((∀ v : Fin h × Fin 2, v.1 ≠ l → m₁ v = 0) ∧
            ∃ r ≤ k₀ l, m₁ (l, 0) = k₀ l - r ∧ m₁ (l, 1) = r * D) ∧
         (∀ l', (l' ∈ S → ∃ r ≤ k₀ l', m₂ (l', 0) = k₀ l' - r ∧ m₂ (l', 1) = r * D) ∧
                (l' ∉ S → m₂ (l', 0) = 0 ∧ m₂ (l', 1) = 0))) ↔
        (∀ l', (l' ∈ insert l S → ∃ r ≤ k₀ l', m (l', 0) = k₀ l' - r ∧ m (l', 1) = r * D) ∧
               (l' ∉ insert l S → m (l', 0) = 0 ∧ m (l', 1) = 0)) := by
      constructor
      · rintro ⟨⟨_, hl_ex⟩, hrest⟩ l'
        constructor
        · intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hS
          · simpa [hm₁_0, hm₁_1] using hl_ex
          · have hne : l' ≠ l := fun heq => hl (heq ▸ hS)
            simpa [(hm₂_other l' hne).1, (hm₂_other l' hne).2] using (hrest l').1 hS
        · intro hnot
          have hne : l' ≠ l := fun heq => hnot (Finset.mem_insert.mpr (Or.inl heq))
          have hnotS : l' ∉ S := fun hS => hnot (Finset.mem_insert.mpr (Or.inr hS))
          simpa [(hm₂_other l' hne).1, (hm₂_other l' hne).2] using (hrest l').2 hnotS
      · intro hall
        refine ⟨⟨hm₁_out, ?_⟩, fun l' => ⟨?_, ?_⟩⟩
        · simpa [hm₁_0, hm₁_1] using (hall l).1 (Finset.mem_insert_self l S)
        · intro hS
          have hne : l' ≠ l := fun heq => hl (heq ▸ hS)
          simpa [(hm₂_other l' hne).1, (hm₂_other l' hne).2] using
            (hall l').1 (Finset.mem_insert_of_mem hS)
        · intro hnotS
          by_cases hll : l' = l
          · subst hll; exact hm₂_l
          · have hnot : l' ∉ insert l S := by simp [hll, hnotS]
            simpa [(hm₂_other l' hll).1, (hm₂_other l' hll).2] using (hall l').2 hnot
    by_cases h_all : ∀ l', (l' ∈ insert l S → ∃ r ≤ k₀ l', m (l', 0) = k₀ l' - r ∧
        m (l', 1) = r * D) ∧ (l' ∉ insert l S → m (l', 0) = 0 ∧ m (l', 1) = 0)
    · rcases hiff.mpr h_all with ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h_all, Finset.prod_insert hl, hm₁_1]
      congr 1
      refine Finset.prod_congr rfl fun l' hl' => ?_
      have hne : l' ≠ l := fun heq => hl (heq ▸ hl')
      rw [(hm₂_other l' hne).2]
    · rw [ite_eq_right h_all]
      by_cases h1 : (∀ v : Fin h × Fin 2, v.1 ≠ l → m₁ v = 0) ∧
          ∃ r ≤ k₀ l, m₁ (l, 0) = k₀ l - r ∧ m₁ (l, 1) = r * D
      · have h2 : ¬ (∀ l', (l' ∈ S → ∃ r ≤ k₀ l', m₂ (l', 0) = k₀ l' - r ∧
            m₂ (l', 1) = r * D) ∧ (l' ∉ S → m₂ (l', 0) = 0 ∧ m₂ (l', 1) = 0)) :=
          fun h2 => h_all (hiff.mp ⟨h1, h2⟩)
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]

private lemma coeff_shift_embedY_monomial {h : ℕ} (a : ℚ) (D : ℕ) (hD : 1 ≤ D)
    (k₀ k' u : Fin h →₀ ℕ) (hu : u ≤ k') :
    (shiftHom h (Polynomial.C a * Polynomial.X ^ D)
      (embedY h (MvPolynomial.monomial k₀ (1 : ℚ)))).coeff (monomOf k' u D) =
    if k₀ = k' then (∏ l : Fin h, ((k' l).choose (u l) : ℚ)) * a ^ u.degree else 0 := by
  have heq : shiftHom h (Polynomial.C a * Polynomial.X ^ D)
      (embedY h (MvPolynomial.monomial k₀ (1 : ℚ))) =
      ∏ l : Fin h, (MvPolynomial.X (l, 0) + MvPolynomial.C a * MvPolynomial.X (l, 1) ^ D :
        PRing h) ^ (k₀ l) := by
    rw [MvPolynomial.monomial_eq, map_mul, map_one, map_one, one_mul]
    rw [Finsupp.prod_fintype _ _ (by intro; simp)]
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_pow, map_pow]
    simp [embedY, MvPolynomial.aeval_X, shiftHom_X_left, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X]
  rw [heq, coeff_shift_prod_pow a D hD k₀ Finset.univ (monomOf k' u D)]
  have hcond : (∀ l : Fin h, (l ∈ (Finset.univ : Finset (Fin h)) →
        ∃ r ≤ k₀ l, monomOf k' u D (l, 0) = k₀ l - r ∧ monomOf k' u D (l, 1) = r * D) ∧
      (l ∉ (Finset.univ : Finset (Fin h)) →
        monomOf k' u D (l, 0) = 0 ∧ monomOf k' u D (l, 1) = 0)) ↔ k₀ = k' := by
    constructor
    · intro hall
      ext l
      rcases (hall l).1 (Finset.mem_univ l) with ⟨r, hr, h0, h1⟩
      rw [monomOf_right] at h1
      rw [monomOf_left] at h0
      have hru : r = u l := (Nat.eq_of_mul_eq_mul_right (by omega) h1).symm
      subst hru
      have hule : u l ≤ k' l := hu l
      omega
    · rintro rfl l
      refine ⟨fun _ => ⟨u l, hu l, ?_, ?_⟩, fun h => (h (Finset.mem_univ l)).elim⟩
      · exact monomOf_left k₀ u D l
      · exact monomOf_right k₀ u D l
  by_cases hkk : k₀ = k'
  · subst hkk
    rw [ite_eq_left (hcond.mpr rfl), ite_eq_left rfl]
    have hdiv : ∀ l : Fin h, monomOf k₀ u D (l, 1) / D = u l := fun l => by
      rw [monomOf_right, Nat.mul_div_cancel (u l) (by omega)]
    simp only [hdiv, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finsupp.degree_eq_sum]
  · rw [ite_eq_right (mt hcond.mp hkk), ite_eq_right hkk]

private lemma coeff_shift_embedY {h : ℕ} (a : ℚ) (D : ℕ) (hD : 1 ≤ D)
    (p : MvPolynomial (Fin h) ℚ) (k' u : Fin h →₀ ℕ) (hu : u ≤ k') :
    (shiftHom h (Polynomial.C a * Polynomial.X ^ D) (embedY h p)).coeff (monomOf k' u D) =
      p.coeff k' * (∏ l : Fin h, ((k' l).choose (u l) : ℚ)) * a ^ u.degree := by
  rw [p.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ k₀ ∈ p.support,
      (shiftHom h (Polynomial.C a * Polynomial.X ^ D)
        (embedY h (MvPolynomial.monomial k₀ (p.coeff k₀)))).coeff (monomOf k' u D) =
      if k₀ = k' then p.coeff k' * (∏ l : Fin h, ((k' l).choose (u l) : ℚ)) * a ^ u.degree
      else 0 := by
    intro k₀ _
    have hsmul : MvPolynomial.monomial k₀ (p.coeff k₀) =
        p.coeff k₀ • MvPolynomial.monomial k₀ (1 : ℚ) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsmul, map_smul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      coeff_shift_embedY_monomial a D hD k₀ k' u hu]
    split_ifs with hkk
    · subst hkk; ring
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hk' : k' ∈ p.support
  · rw [Finset.sum_eq_single k']
    · simp
    · intro k₀ _ hne; simp [hne]
    · intro hnot; exact (hnot hk').elim
  · rw [Finset.sum_eq_zero]
    · have : p.coeff k' = 0 := MvPolynomial.notMem_support_iff.mp hk'
      simp [this]
    · intro k₀ hk₀
      have hne : k₀ ≠ k' := fun heq => hk' (heq ▸ hk₀)
      simp [hne]

private lemma weightedHomogeneousComponent_embedY {h : ℕ} (D : ℕ) (hD : 1 ≤ D) (M : ℕ)
    (F : MvPolynomial (Fin h) ℚ) :
    MvPolynomial.weightedHomogeneousComponent (wD D) (D * M) (embedY h F) =
      embedY h (MvPolynomial.homogeneousComponent M F) := by
  have hren : embedY h = MvPolynomial.rename (fun l : Fin h => (l, (0 : Fin 2))) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp [embedY, MvPolynomial.aeval_X, MvPolynomial.rename_X]
  have hinj : Function.Injective (fun l : Fin h => (l, (0 : Fin 2))) :=
    fun _ _ heq => (Prod.mk.inj heq).1
  ext m
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, hren]
  by_cases hm : m ∈ (MvPolynomial.rename (fun l : Fin h => (l, (0 : Fin 2))) F).support
  · have hmem : m ∈ F.support.image (Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2)))) := by
      rwa [← MvPolynomial.support_rename_of_injective hinj]
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    have hl0 : ∀ l : Fin h, Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k (l, 0) = k l := by
      intro l
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp [Finsupp.single_apply]
    have hl1 : ∀ l : Fin h, Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k (l, 1) = 0 :=
      fun l => Finsupp.mapDomain_of_notMem_range k (l, 1) (by rintro ⟨_, heq⟩; simp at heq)
    have hwm : Finsupp.weight (wD D) (Finsupp.mapDomain (fun l : Fin h => (l, (0 : Fin 2))) k) =
        D * k.degree := by
      rw [weight_wD]
      simp [tdeg, ydeg, hl0, hl1, Finsupp.degree_eq_sum]
    rw [hwm, MvPolynomial.coeff_rename_mapDomain _ hinj, MvPolynomial.coeff_rename_mapDomain _ hinj,
      MvPolynomial.coeff_homogeneousComponent]
    have hiff : D * k.degree = D * M ↔ k.degree = M :=
      ⟨Nat.eq_of_mul_eq_mul_left (by omega), congrArg (D * ·)⟩
    simp only [hiff]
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

/-- **No mixed monomial at a non-root bottom cluster** (per-factor divisibility contradiction). -/
theorem bad_shape_contra {ι : Type*} [DecidableEq ι] {h : ℕ} (R : ι → MvPolynomial (Fin h) ℚ)
    (M : ℕ) (Cs : Finset ι) (bs : ι → ℚ[X]) (ds D' : ℕ) (hds : 1 ≤ ds) (hD' : ds < D')
    (α : ι → ℚ) (hα : Set.InjOn α Cs)
    (hstar : ∀ j ∈ Cs, (bs j - Polynomial.C (α j) * Polynomial.X ^ ds).natDegree < ds)
    (hdeg : ∀ j ∈ Cs, (R j).totalDegree ≤ M)
    (hZ : ∀ m ∈ (∑ j ∈ Cs, shiftHom h (Polynomial.C (α j) * Polynomial.X ^ ds)
            (embedY h (MvPolynomial.homogeneousComponent M (R j)))).support,
          ydeg m + Cs.card ≤ M + 1)
    (hdiv : ∀ m ∈ (topW D' (polSum Cs bs h R)).support, ∀ l : Fin h, D' ∣ m (l, 1))
    (hmin : ∃ m ∈ (topW D' (polSum Cs bs h R)).support, ydeg m + Cs.card ≤ M + 1)
    (hcard : 2 ≤ Cs.card)
    (k : Fin h →₀ ℕ) (hk : k.degree = M) (j₀ : ι) (hj₀ : j₀ ∈ Cs) (hcoef : (R j₀).coeff k ≠ 0)
    (l₂ : Fin h) (hl₂ : 1 ≤ k l₂) (hroom : Cs.card + k l₂ ≤ M + 2) : False := by
  -- Step 1: s ≤ M + 1 from hmin (since ydeg ≥ 0).
  rcases hmin with ⟨m₀, hm₀, hm₀y⟩
  have hs_le : Cs.card ≤ M + 1 := by omega
  let Z : PRing h := ∑ j ∈ Cs, shiftHom h (Polynomial.C (α j) * Polynomial.X ^ ds)
    (embedY h (MvPolynomial.homogeneousComponent M (R j)))
  -- Helper: compute ydeg and tdeg of monomOf k u ds when u ≤ k.
  have hydeg_monom : ∀ u : Fin h →₀ ℕ, u ≤ k → ydeg (monomOf k u ds) = M - u.degree := by
    intro u hu
    have hsum : (∑ l : Fin h, (k l - u l)) + (∑ l : Fin h, u l) = ∑ l : Fin h, k l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => Nat.sub_add_cancel (hu l)
    have hkd : ∑ l : Fin h, k l = M := by
      rw [← hk, Finsupp.degree_eq_sum]
    have hud : ∑ l : Fin h, u l = u.degree := by
      rw [Finsupp.degree_eq_sum]
    have : ydeg (monomOf k u ds) = ∑ l : Fin h, (k l - u l) := by
      simp [ydeg, monomOf_left]
    omega
  have htdeg_monom : ∀ u : Fin h →₀ ℕ, tdeg (monomOf k u ds) = u.degree * ds := by
    intro u
    simp only [tdeg, monomOf_right, ← Finset.sum_mul]
    congr 1
    rw [Finsupp.degree_eq_sum]
  -- Helper: Z.coeff (monomOf k u ds) formula.
  have hZ_coeff : ∀ u : Fin h →₀ ℕ, u ≤ k →
      Z.coeff (monomOf k u ds) =
        (∑ j ∈ Cs, (R j).coeff k * α j ^ u.degree) *
        (∏ l : Fin h, ((k l).choose (u l) : ℚ)) := by
    intro u hu
    simp only [Z, MvPolynomial.coeff_sum]
    have hterm : ∀ j ∈ Cs,
        (shiftHom h (Polynomial.C (α j) * Polynomial.X ^ ds)
          (embedY h (MvPolynomial.homogeneousComponent M (R j)))).coeff (monomOf k u ds) =
        (R j).coeff k * α j ^ u.degree * (∏ l : Fin h, ((k l).choose (u l) : ℚ)) := by
      intro j _
      rw [coeff_shift_embedY (α j) ds hds _ k u hu]
      have hhc : (MvPolynomial.homogeneousComponent M (R j)).coeff k = (R j).coeff k := by
        rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left]
        rw [← hk, Finsupp.degree_eq_sum]
      rw [hhc]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  -- Helper: binomial product is nonzero in ℚ when u ≤ k.
  have hbinom_ne : ∀ u : Fin h →₀ ℕ, u ≤ k →
      (∏ l : Fin h, ((k l).choose (u l) : ℚ)) ≠ 0 := by
    intro u hu
    exact Finset.prod_ne_zero_iff.mpr fun l _ =>
      Nat.cast_ne_zero.mpr (Nat.choose_pos (hu l)).ne'
  -- Step 3: Lagrange kernel on k gives (R j).coeff k = lam * lagW Cs α j with lam ≠ 0.
  have hvan : ∀ e : ℕ, e + 2 ≤ Cs.card → ∑ j ∈ Cs, (R j).coeff k * α j ^ e = 0 := by
    intro e he
    have heM : e ≤ k.degree := by omega
    rcases exists_le_degree_eq k e heM with ⟨u, hu, hud⟩
    have hnot : monomOf k u ds ∉ Z.support := by
      intro hmem
      have hy := hZ (monomOf k u ds) hmem
      rw [hydeg_monom u hu, hud] at hy
      omega
    have hz : Z.coeff (monomOf k u ds) = 0 := MvPolynomial.notMem_support_iff.mp hnot
    rw [hZ_coeff u hu, hud] at hz
    exact (mul_eq_zero.mp hz).resolve_right (hbinom_ne u hu)
  rcases lagW_kernel Cs α hα (fun j => (R j).coeff k) hvan with ⟨lam, hlam⟩
  have hlam_ne : lam ≠ 0 := by
    intro hz
    have := hlam j₀ hj₀
    rw [hz, zero_mul] at this
    exact hcoef this
  -- Step 4: choose u ≤ k with u.degree = s - 1 and u l₂ = 1.
  let k'' : Fin h →₀ ℕ := k.erase l₂
  have hk''_deg : k''.degree = M - k l₂ := by
    have h1 : k''.degree + k l₂ = k.degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
      have hsplit : ∑ l : Fin h, k'' l = ∑ l ∈ Finset.univ.erase l₂, k l := by
        rw [← Finset.add_sum_erase Finset.univ (fun l => k'' l) (Finset.mem_univ l₂)]
        simp only [k'', Finsupp.erase_same, zero_add]
        exact Finset.sum_congr rfl fun l hl =>
          Finsupp.erase_ne (Finset.ne_of_mem_erase hl)
      rw [hsplit, add_comm, Finset.add_sum_erase Finset.univ (fun l => k l) (Finset.mem_univ l₂)]
    omega
  have hs2_le : Cs.card - 2 ≤ k''.degree := by omega
  rcases exists_le_degree_eq k'' (Cs.card - 2) hs2_le with ⟨u', hu', hu'd⟩
  let u : Fin h →₀ ℕ := u' + Finsupp.single l₂ 1
  have hu'_l₂ : u' l₂ = 0 := by
    have h := hu' l₂
    simp only [k'', Finsupp.erase_same] at h
    omega
  have hu_le : u ≤ k := by
    intro l
    by_cases hll : l = l₂
    · subst hll; simp [u, hu'_l₂]; exact hl₂
    · simp only [u, Finsupp.coe_add, Pi.add_apply]
      rw [Finsupp.single_eq_of_ne hll, add_zero]
      exact le_trans (hu' l) (by simp [k'', Finsupp.erase_ne hll])
  have hu_l₂ : u l₂ = 1 := by simp [u, hu'_l₂]
  have hu_deg : u.degree = Cs.card - 1 := by
    rw [map_add, hu'd, Finsupp.degree_single]
    omega
  let x : Fin h × Fin 2 →₀ ℕ := monomOf k u ds
  have hx_Z_ne : Z.coeff x ≠ 0 := by
    rw [hZ_coeff u hu_le, hu_deg]
    have hsum : ∑ j ∈ Cs, (R j).coeff k * α j ^ (Cs.card - 1) = lam := by
      have : ∀ j ∈ Cs, (R j).coeff k * α j ^ (Cs.card - 1) =
          lam * (lagW Cs α j * α j ^ (Cs.card - 1)) := fun j hj => by rw [hlam j hj, mul_assoc]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum,
        sum_lagW_mul_pow_top Cs α hα (Finset.card_pos.mp (by omega)), mul_one]
    rw [hsum]
    exact mul_ne_zero hlam_ne (hbinom_ne u hu_le)
  -- Identify Z as the (ds * M)-weighted-homogeneous component of polSum Cs bs h R.
  have hcomp_eq : MvPolynomial.weightedHomogeneousComponent (wD ds) (ds * M)
      (polSum Cs bs h R) = Z := by
    rw [polSum_eq_sum_shift, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hbd : ∀ m ∈ (embedY h (R j)).support, Finsupp.weight (wD ds) m ≤ ds * M := by
      intro m hm
      rcases embedY_support m hm with ⟨ht, k₀, hk₀, hy, _⟩
      rw [weight_wD, ht, hy, add_zero]
      exact Nat.mul_le_mul_left ds (le_trans (MvPolynomial.le_totalDegree hk₀) (hdeg j hj))
    rw [shift_component ds hds (bs j) (α j) (hstar j hj) (embedY h (R j)) (ds * M) hbd,
      weightedHomogeneousComponent_embedY ds hds M (R j)]
  have hx_supp : x ∈ (polSum Cs bs h R).support := by
    rw [MvPolynomial.mem_support_iff]
    intro hz
    apply hx_Z_ne
    rw [← hcomp_eq, MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs <;> simp [hz]
  -- Step 5: x is a top-D' monomial, so hdiv gives D' ∣ ds, contradiction.
  have hydeg_x : ydeg x = M + 1 - Cs.card := by
    rw [hydeg_monom u hu_le, hu_deg]; omega
  have htdeg_x : tdeg x = (Cs.card - 1) * ds := by
    rw [htdeg_monom u, hu_deg]
  have hwds_x : Finsupp.weight (wD ds) x = ds * M := by
    rw [weight_wD, hydeg_x, htdeg_x]
    have h1 : ds * (M + 1 - Cs.card) + (Cs.card - 1) * ds =
        ds * ((M + 1 - Cs.card) + (Cs.card - 1)) := by ring
    rw [h1]
    congr 1
    omega
  have hwD'_x : Finsupp.weight (wD D') x = ds * M + (D' - ds) * ydeg x := by
    rw [weight_wD, ← hwds_x, weight_wD]
    have hadd : D' = ds + (D' - ds) := (Nat.add_sub_of_le (le_of_lt hD')).symm
    calc D' * ydeg x + tdeg x
        = (ds + (D' - ds)) * ydeg x + tdeg x := by rw [← hadd]
      _ = ds * ydeg x + tdeg x + (D' - ds) * ydeg x := by rw [Nat.add_mul]; omega
  have hbs_deg : ∀ j ∈ Cs, (bs j).natDegree ≤ ds := by
    intro j hj
    have hsplit : bs j = (bs j - Polynomial.C (α j) * Polynomial.X ^ ds) +
        Polynomial.C (α j) * Polynomial.X ^ ds := by abel
    rw [hsplit]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_of_lt (hstar j hj)) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  rcases mem_support_topW D' (polSum Cs bs h R) m₀ hm₀ with ⟨hm₀_supp, hm₀_wt, _⟩
  have hm₀_ds : Finsupp.weight (wD ds) m₀ ≤ ds * M :=
    (polSum_weight_le Cs bs R ds M hbs_deg hdeg m₀ hm₀_supp).1
  have hm₀_D' : Finsupp.weight (wD D') m₀ = Finsupp.weight (wD ds) m₀ + (D' - ds) * ydeg m₀ := by
    rw [weight_wD, weight_wD]
    have hadd : D' = ds + (D' - ds) := (Nat.add_sub_of_le (le_of_lt hD')).symm
    calc D' * ydeg m₀ + tdeg m₀
        = (ds + (D' - ds)) * ydeg m₀ + tdeg m₀ := by rw [← hadd]
      _ = ds * ydeg m₀ + tdeg m₀ + (D' - ds) * ydeg m₀ := by rw [Nat.add_mul]; omega
  have hwt_eq : Finsupp.weight (wD D') x = wt D' (polSum Cs bs h R) := by
    apply le_antisymm (le_wt D' (polSum Cs bs h R) x hx_supp)
    rw [← hm₀_wt, hm₀_D', hwD'_x]
    exact Nat.add_le_add hm₀_ds (Nat.mul_le_mul_left (D' - ds) (by omega))
  have hx_top : x ∈ (topW D' (polSum Cs bs h R)).support :=
    mem_support_topW_of D' (polSum Cs bs h R) x hx_supp hwt_eq
  have hdvd : D' ∣ ds := by
    have := hdiv x hx_top l₂
    simpa [x, monomOf_right, hu_l₂] using this
  have hle : D' ≤ ds := Nat.le_of_dvd hds hdvd
  omega

end PolyProgComplexityLengthFive

end
