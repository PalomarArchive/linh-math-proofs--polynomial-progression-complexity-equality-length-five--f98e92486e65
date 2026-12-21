module

public import Basic

@[expose] public section

/-!
# TopForm: which top homogeneous forms are good (Theorem 1.2(1), algebraic core)

For a homogeneous form `H` (the top part of `R_i`), choose a monomial of minimal support `S`
and the `0/1` vector `e = 1_S`.  Then `H(e)` and `(∂_l H)(e)` (`l ∈ S`) only see monomials with
support exactly `S`.  In degree `≤ 3` this always yields a nonzero value (the only obstruction
`u²v − uv²` is detected by `∂_u`), and in degree `4` the only non-good forms are
`∑ c_{ll'} u_l u_{l'} (u_l − u_{l'})²`, all of which contain a mixed monomial `u_l³ u_{l'}`.

Main results:
* `goodTop_of_totalDegree_le_three` — Theorem 1.2(1): every nonzero `F` with `deg F ≤ 3` has a
  good top part.
* `goodTop_of_pure_power` — a top part containing a pure power `U_l^D` is good.
* `mixed_of_not_goodTop_four` — a degree-`4` polynomial whose top part is not good contains a
  monomial `U_{l₁}³ U_{l₂}` with `l₁ ≠ l₂`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

/-- Indicator vector `1_S : Fin h → ℚ`. -/
private def indVec {h : ℕ} (S : Finset (Fin h)) : Fin h → ℚ :=
  fun l => if l ∈ S then 1 else 0

private lemma indVec_zero_or_one {h : ℕ} (S : Finset (Fin h)) (l : Fin h) :
    indVec S l = 0 ∨ indVec S l = 1 := by
  simp only [indVec]
  split_ifs <;> simp

private lemma indVec_mem {h : ℕ} {S : Finset (Fin h)} {l : Fin h} (hl : l ∈ S) :
    indVec S l = 1 := by
  simp [indVec, hl]

private lemma prod_indVec {h : ℕ} (m : Fin h →₀ ℕ) (S : Finset (Fin h)) :
    m.prod (fun l k => indVec S l ^ k) = if m.support ⊆ S then 1 else 0 := by
  split_ifs with hsub
  · refine Finset.prod_eq_one fun l hl => ?_
    simp [indVec, hsub hl]
  · rw [Finset.not_subset] at hsub
    obtain ⟨l, hl, hlS⟩ := hsub
    refine Finset.prod_eq_zero hl ?_
    simp [indVec, hlS, Finsupp.mem_support_iff.mp hl]

private lemma eval_indVec_monomial {h : ℕ} (S : Finset (Fin h)) (m : Fin h →₀ ℕ) (a : ℚ) :
    MvPolynomial.eval (indVec S) (MvPolynomial.monomial m a) =
      if m.support ⊆ S then a else 0 := by
  rw [MvPolynomial.eval_monomial, prod_indVec]
  split_ifs <;> ring

private lemma eval_indVec {h : ℕ} (S : Finset (Fin h)) (H : MvPolynomial (Fin h) ℚ) :
    MvPolynomial.eval (indVec S) H =
      ∑ m ∈ H.support.filter (fun m => m.support ⊆ S), H.coeff m := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_indVec_monomial]

private lemma support_sub_single_subset_iff {h : ℕ} {S : Finset (Fin h)} {l : Fin h}
    (hl : l ∈ S) (m : Fin h →₀ ℕ) :
    (m - Finsupp.single l 1).support ⊆ S ↔ m.support ⊆ S := by
  constructor
  · intro hsub i hi
    by_cases hli : i = l
    · simpa [hli] using hl
    · refine hsub ?_
      rw [Finsupp.mem_support_iff] at hi ⊢
      simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hli] using hi
  · intro hsub i hi
    refine hsub ?_
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro hmi
    exact hi (by simp [Finsupp.tsub_apply, hmi])

private lemma eval_indVec_pderiv {h : ℕ} {S : Finset (Fin h)} {l : Fin h} (hl : l ∈ S)
    (H : MvPolynomial (Fin h) ℚ) :
    MvPolynomial.eval (indVec S) (MvPolynomial.pderiv l H) =
      ∑ m ∈ H.support.filter (fun m => m.support ⊆ S), (m l : ℚ) * H.coeff m := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.pderiv_monomial, eval_indVec_monomial, mul_comm (H.coeff m)]
  by_cases hm : m l = 0
  · simp [hm]
  · simp only [support_sub_single_subset_iff hl]

private lemma eval_indVec_of_minimal {h : ℕ} {S : Finset (Fin h)} {H : MvPolynomial (Fin h) ℚ}
    (hmin : ∀ m ∈ H.support, m.support ⊆ S → m.support = S) :
    MvPolynomial.eval (indVec S) H =
      ∑ m ∈ H.support.filter (fun m => m.support = S), H.coeff m := by
  rw [eval_indVec]
  congr 1
  ext m
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hm, hs⟩ => ⟨hm, hmin m hm hs⟩, fun ⟨hm, hs⟩ => ⟨hm, hs.subset⟩⟩

private lemma eval_indVec_pderiv_of_minimal {h : ℕ} {S : Finset (Fin h)} {l : Fin h} (hl : l ∈ S)
    {H : MvPolynomial (Fin h) ℚ}
    (hmin : ∀ m ∈ H.support, m.support ⊆ S → m.support = S) :
    MvPolynomial.eval (indVec S) (MvPolynomial.pderiv l H) =
      ∑ m ∈ H.support.filter (fun m => m.support = S), (m l : ℚ) * H.coeff m := by
  rw [eval_indVec_pderiv hl]
  congr 1
  ext m
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hm, hs⟩ => ⟨hm, hmin m hm hs⟩, fun ⟨hm, hs⟩ => ⟨hm, hs.subset⟩⟩

private lemma sum_filter_eq_sum_of_cover {h : ℕ} {S : Finset (Fin h)}
    {H : MvPolynomial (Fin h) ℚ} {T : Finset (Fin h →₀ ℕ)}
    (hsub : ∀ m ∈ H.support, m.support = S → m ∈ T)
    (hT : ∀ m ∈ T, m.support = S)
    (g : (Fin h →₀ ℕ) → ℚ) :
    ∑ m ∈ H.support.filter (fun m => m.support = S), g m * H.coeff m =
      ∑ m ∈ T, g m * H.coeff m := by
  refine Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
  · rw [Finset.mem_filter] at hm
    exact hsub m hm.1 hm.2
  · rw [Finset.mem_filter, not_and] at hm
    by_cases hmem : m ∈ H.support
    · exact (hm hmem (hT m (by assumption))).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]

private lemma coeff_topPart_eq {h : ℕ} (F : MvPolynomial (Fin h) ℚ) (m : Fin h →₀ ℕ) :
    (topPart F).coeff m = if m.sum (fun _ k => k) = F.totalDegree then F.coeff m else 0 := by
  unfold topPart
  rw [MvPolynomial.coeff_homogeneousComponent]
  rfl

private lemma sum_eq_totalDegree_of_mem_support_topPart {h : ℕ} {F : MvPolynomial (Fin h) ℚ}
    {m : Fin h →₀ ℕ} (hm : m ∈ (topPart F).support) :
    m.sum (fun _ k => k) = F.totalDegree := by
  rw [MvPolynomial.mem_support_iff, coeff_topPart_eq] at hm
  by_contra hne
  simp [hne] at hm

private lemma topPart_ne_zero {h : ℕ} {F : MvPolynomial (Fin h) ℚ} (hF : F ≠ 0) :
    topPart F ≠ 0 := by
  have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F.support (fun m => m.sum (fun _ k => k)) hne
  have hdeg : m.sum (fun _ k => k) = F.totalDegree := by
    apply le_antisymm
    · exact MvPolynomial.le_totalDegree hm
    · exact Finset.sup_le fun m' hm' => hmax m' hm'
  intro hzero
  have hc : (topPart F).coeff m = 0 := by rw [hzero]; simp
  rw [coeff_topPart_eq, ite_eq_left hdeg] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

private lemma sum_over_support_eq_deg {h : ℕ} {S : Finset (Fin h)} {m : Fin h →₀ ℕ}
    (hs : m.support = S) :
    ∑ l ∈ S, m l = m.sum (fun _ k => k) := by
  rw [Finsupp.sum, hs]

private lemma eq_of_support_subset_singleton {h : ℕ} {l : Fin h} {d : ℕ} {m : Fin h →₀ ℕ}
    (hs : m.support ⊆ {l}) (hd : m.sum (fun _ k => k) = d) :
    m = Finsupp.single l d := by
  have hml : m l = d := by
    rw [Finsupp.sum] at hd
    rw [← hd]
    symm
    refine Finset.sum_subset hs fun i _ hi => ?_
    exact Finsupp.notMem_support_iff.mp hi
  ext i
  by_cases hi : i = l
  · subst hi; simp [hml]
  · rw [Finsupp.single_eq_of_ne hi]
    by_contra hne
    have : i ∈ ({l} : Finset (Fin h)) := hs (Finsupp.mem_support_iff.mpr hne)
    exact hi (Finset.mem_singleton.mp this)

private lemma eq_of_support_eq_card_eq {h : ℕ} {S : Finset (Fin h)} {d : ℕ} {m : Fin h →₀ ℕ}
    (hs : m.support = S) (hd : m.sum (fun _ k => k) = d) (hcard : S.card = d) :
    ∀ i, m i = if i ∈ S then 1 else 0 := by
  have hsum : ∑ l ∈ S, m l = ∑ _l ∈ S, (1 : ℕ) := by
    rw [sum_over_support_eq_deg hs, hd, ← hcard, Finset.sum_const, smul_eq_mul, mul_one]
  have hle : ∀ l ∈ S, 1 ≤ m l := fun l hl => by
    rw [← hs, Finsupp.mem_support_iff] at hl
    omega
  have heq : ∀ l ∈ S, m l = 1 := fun l hl =>
    ((Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm l hl).symm
  intro i
  split_ifs with hi
  · exact heq i hi
  · exact Finsupp.notMem_support_iff.mp (hs ▸ hi)

private lemma exists_min_support_monomial {h : ℕ} {H : MvPolynomial (Fin h) ℚ} (hH : H ≠ 0) :
    ∃ r ∈ H.support, ∀ m ∈ H.support, m.support ⊆ r.support → m.support = r.support := by
  obtain ⟨r, hr, hmin⟩ :=
    Finset.exists_min_image H.support (fun m => m.support.card) (MvPolynomial.support_nonempty.mpr hH)
  exact ⟨r, hr, fun m hm hsub => Finset.eq_of_subset_of_card_le hsub (hmin m hm)⟩

private lemma pair_monomial_mem {h : ℕ} {u v : Fin h} (huv : u ≠ v) {m : Fin h →₀ ℕ}
    (hs : m.support = {u, v}) :
    m = Finsupp.single u (m u) + Finsupp.single v (m v) := by
  ext i
  by_cases hiu : i = u
  · subst hiu; simp [Finsupp.single_eq_of_ne huv]
  · by_cases hiv : i = v
    · subst hiv; simp [Finsupp.single_eq_of_ne (Ne.symm huv)]
    · have hi : i ∉ m.support := by simp [hs, hiu, hiv]
      simp [Finsupp.notMem_support_iff.mp hi, Finsupp.single_eq_of_ne hiu,
        Finsupp.single_eq_of_ne hiv]

private lemma triple_monomial_mem {h : ℕ} {u v w : Fin h} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) {m : Fin h →₀ ℕ} (hs : m.support = {u, v, w}) :
    m = Finsupp.single u (m u) + Finsupp.single v (m v) + Finsupp.single w (m w) := by
  ext i
  by_cases hiu : i = u
  · subst hiu; simp [Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne huw]
  · by_cases hiv : i = v
    · subst hiv; simp [Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_of_ne hvw]
    · by_cases hiw : i = w
      · subst hiw; simp [Finsupp.single_eq_of_ne (Ne.symm huw), Finsupp.single_eq_of_ne (Ne.symm hvw)]
      · have hi : i ∉ m.support := by simp [hs, hiu, hiv, hiw]
        simp [Finsupp.notMem_support_iff.mp hi, Finsupp.single_eq_of_ne hiu,
          Finsupp.single_eq_of_ne hiv, Finsupp.single_eq_of_ne hiw]

private lemma support_add_pair {h : ℕ} {u v : Fin h} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (huv : u ≠ v) :
    (Finsupp.single u a + Finsupp.single v b).support = {u, v} := by
  ext i
  rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hiu : i = u
  · subst hiu; simp [Finsupp.single_eq_of_ne huv, ha]
  · by_cases hiv : i = v
    · subst hiv; simp [Finsupp.single_eq_of_ne (Ne.symm huv), hb]
    · simp [hiu, hiv]

private lemma support_add_triple {h : ℕ} {u v w : Fin h} {a b c : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (Finsupp.single u a + Finsupp.single v b + Finsupp.single w c).support = {u, v, w} := by
  ext i
  rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  by_cases hiu : i = u
  · subst hiu; simp [Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne huw, ha]
  · by_cases hiv : i = v
    · subst hiv; simp [Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_of_ne hvw, hb]
    · by_cases hiw : i = w
      · subst hiw
        simp [Finsupp.single_eq_of_ne (Ne.symm huw), Finsupp.single_eq_of_ne (Ne.symm hvw), hc]
      · simp [hiu, hiv, hiw]

private lemma goodTop_of_card_eq_zero {h : ℕ} {H : MvPolynomial (Fin h) ℚ} {r : Fin h →₀ ℕ}
    (hr : r ∈ H.support) (hcard : r.support.card = 0) : GoodTop H := by
  have hS : r.support = ∅ := Finset.card_eq_zero.mp hcard
  refine ⟨indVec ∅, indVec_zero_or_one ∅, Or.inl ?_⟩
  rw [eval_indVec]
  have hfilt : H.support.filter (fun m => m.support ⊆ ∅) = {r} := by
    ext m
    simp only [Finset.mem_filter, Finset.subset_empty, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hm⟩
      exact (Finsupp.support_eq_empty.mp hm).trans (Finsupp.support_eq_empty.mp hS).symm
    · rintro rfl; exact ⟨hr, hS⟩
  rw [hfilt, Finset.sum_singleton]
  exact MvPolynomial.mem_support_iff.mp hr

private lemma goodTop_of_card_eq_one {h : ℕ} {F : MvPolynomial (Fin h) ℚ} {r : Fin h →₀ ℕ}
    (hr : r ∈ (topPart F).support) (hcard : r.support.card = 1)
    (hmin : ∀ m ∈ (topPart F).support, m.support ⊆ r.support → m.support = r.support) :
    GoodTop (topPart F) := by
  obtain ⟨u, hS⟩ := Finset.card_eq_one.mp hcard
  refine ⟨indVec r.support, indVec_zero_or_one _, Or.inl ?_⟩
  rw [eval_indVec_of_minimal hmin]
  have hfilt : (topPart F).support.filter (fun m => m.support = r.support) = {r} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hs⟩
      have hm' := eq_of_support_subset_singleton (by rw [hs, hS])
        (sum_eq_totalDegree_of_mem_support_topPart hm)
      have hr' := eq_of_support_subset_singleton (by rw [hS])
        (sum_eq_totalDegree_of_mem_support_topPart hr)
      exact hm'.trans hr'.symm
    · rintro rfl; exact ⟨hr, rfl⟩
  rw [hfilt, Finset.sum_singleton]
  exact MvPolynomial.mem_support_iff.mp hr

private lemma goodTop_of_card_eq_deg {h : ℕ} {F : MvPolynomial (Fin h) ℚ} {r : Fin h →₀ ℕ}
    (hr : r ∈ (topPart F).support) (hcard : r.support.card = F.totalDegree)
    (hmin : ∀ m ∈ (topPart F).support, m.support ⊆ r.support → m.support = r.support) :
    GoodTop (topPart F) := by
  refine ⟨indVec r.support, indVec_zero_or_one _, Or.inl ?_⟩
  rw [eval_indVec_of_minimal hmin]
  have hfilt : (topPart F).support.filter (fun m => m.support = r.support) = {r} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hs⟩
      ext i
      rw [eq_of_support_eq_card_eq hs (sum_eq_totalDegree_of_mem_support_topPart hm) hcard i,
        eq_of_support_eq_card_eq rfl (sum_eq_totalDegree_of_mem_support_topPart hr) hcard i]
    · rintro rfl; exact ⟨hr, rfl⟩
  rw [hfilt, Finset.sum_singleton]
  exact MvPolynomial.mem_support_iff.mp hr

private lemma card_support_le_deg {h : ℕ} {m : Fin h →₀ ℕ} {d : ℕ}
    (hd : m.sum (fun _ k => k) = d) : m.support.card ≤ d := by
  calc m.support.card = ∑ _l ∈ m.support, (1 : ℕ) := by simp
    _ ≤ ∑ l ∈ m.support, m l := Finset.sum_le_sum fun l hl => by
        have := Finsupp.mem_support_iff.mp hl; omega
    _ = d := hd

/-- Theorem 1.2(1) (algebraic core): in degree `≤ 3`, every nonzero top part is good. -/
theorem goodTop_of_totalDegree_le_three {h : ℕ} (F : MvPolynomial (Fin h) ℚ) (hF : F ≠ 0)
    (hd : F.totalDegree ≤ 3) : GoodTop (topPart F) := by
  set H := topPart F with hHdef
  have hH : H ≠ 0 := topPart_ne_zero hF
  obtain ⟨r, hr, hmin⟩ := exists_min_support_monomial hH
  have hrdeg : r.sum (fun _ k => k) = F.totalDegree := sum_eq_totalDegree_of_mem_support_topPart hr
  have hle : r.support.card ≤ F.totalDegree := card_support_le_deg hrdeg
  by_cases hc0 : r.support.card = 0
  · exact goodTop_of_card_eq_zero hr hc0
  by_cases hc1 : r.support.card = 1
  · exact goodTop_of_card_eq_one hr hc1 hmin
  by_cases hcd : r.support.card = F.totalDegree
  · exact goodTop_of_card_eq_deg hr hcd hmin
  have hdeg3 : F.totalDegree = 3 := by omega
  have hcard2 : r.support.card = 2 := by omega
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp hcard2
  have huS : u ∈ r.support := by simp [hS]
  let m₁ : Fin h →₀ ℕ := Finsupp.single u 2 + Finsupp.single v 1
  let m₂ : Fin h →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 2
  have hm₁s : m₁.support = r.support := by rw [hS]; exact support_add_pair (by omega) (by omega) huv
  have hm₂s : m₂.support = r.support := by rw [hS]; exact support_add_pair (by omega) (by omega) huv
  have h12 : m₁ ≠ m₂ := by
    intro heq
    have := congrArg (fun f => f u) heq
    simp [m₁, m₂, Finsupp.single_eq_of_ne huv] at this
  have hcover : ∀ m ∈ H.support, m.support = r.support → m ∈ ({m₁, m₂} : Finset (Fin h →₀ ℕ)) := by
    intro m hm hs
    have hsum : m u + m v = 3 := by
      have := sum_eq_totalDegree_of_mem_support_topPart hm
      rw [← sum_over_support_eq_deg hs, hS, Finset.sum_pair huv, hdeg3] at this
      exact this
    have hmu : m u ≠ 0 := Finsupp.mem_support_iff.mp (by rw [hs, hS]; simp)
    have hmv : m v ≠ 0 := Finsupp.mem_support_iff.mp (by rw [hs, hS]; simp)
    have hpair := pair_monomial_mem huv (hs.trans hS)
    have hcases : (m u = 2 ∧ m v = 1) ∨ (m u = 1 ∧ m v = 2) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; left; rw [hpair, h1, h2]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; right; rw [hpair, h1, h2]
  have hT : ∀ m ∈ ({m₁, m₂} : Finset (Fin h →₀ ℕ)), m.support = r.support := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact hm₁s
    · exact (Finset.mem_singleton.mp hm') ▸ hm₂s
  refine ⟨indVec r.support, indVec_zero_or_one _, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨heval0, hpderiv0⟩ := hnot
  have hpdu : MvPolynomial.eval (indVec r.support) (MvPolynomial.pderiv u H) = 0 :=
    hpderiv0 u (indVec_mem huS)
  have hE1 : H.coeff m₁ + H.coeff m₂ = 0 := by
    have := eval_indVec_of_minimal hmin
    rw [heval0] at this
    have hsum := sum_filter_eq_sum_of_cover hcover hT (fun _ => (1 : ℚ))
    simp only [one_mul] at hsum
    rw [hsum, Finset.sum_pair h12] at this
    exact this.symm
  have hE2 : 2 * H.coeff m₁ + H.coeff m₂ = 0 := by
    have := eval_indVec_pderiv_of_minimal huS hmin
    rw [hpdu] at this
    rw [sum_filter_eq_sum_of_cover hcover hT (fun m => (m u : ℚ)), Finset.sum_pair h12] at this
    have hm1u : (m₁ u : ℚ) = 2 := by simp [m₁, Finsupp.single_eq_of_ne huv]
    have hm2u : (m₂ u : ℚ) = 1 := by simp [m₂, Finsupp.single_eq_of_ne huv]
    rw [hm1u, hm2u, one_mul] at this
    exact this.symm
  have hc1 : H.coeff m₁ = 0 := by linarith
  have hc2 : H.coeff m₂ = 0 := by linarith
  rcases Finset.mem_insert.mp (hcover r hr rfl) with hrm | hrm
  · rw [hrm] at hr; exact MvPolynomial.mem_support_iff.mp hr hc1
  · rw [Finset.mem_singleton.mp hrm] at hr; exact MvPolynomial.mem_support_iff.mp hr hc2

/-- A top part containing a pure power `U_l^{deg F}` is good (take `e = e_l`). -/
theorem goodTop_of_pure_power {h : ℕ} (F : MvPolynomial (Fin h) ℚ) (l : Fin h)
    (hc : F.coeff (Finsupp.single l F.totalDegree) ≠ 0) : GoodTop (topPart F) := by
  let r : Fin h →₀ ℕ := Finsupp.single l F.totalDegree
  have hr_deg : r.sum (fun _ k => k) = F.totalDegree := by
    simp [r, Finsupp.sum_single_index]
  have hr_mem : r ∈ (topPart F).support := by
    rw [MvPolynomial.mem_support_iff, coeff_topPart_eq, ite_eq_left hr_deg]
    exact hc
  refine ⟨indVec {l}, indVec_zero_or_one _, Or.inl ?_⟩
  rw [eval_indVec]
  have hfilt : (topPart F).support.filter (fun m => m.support ⊆ {l}) = {r} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hs⟩
      exact eq_of_support_subset_singleton hs (sum_eq_totalDegree_of_mem_support_topPart hm)
    · rintro rfl
      refine ⟨hr_mem, ?_⟩
      exact Finsupp.support_single_subset
  rw [hfilt, Finset.sum_singleton]
  exact MvPolynomial.mem_support_iff.mp hr_mem

/-- In degree `4`, a non-good top part contains a mixed monomial `U_{l₁}³ U_{l₂}`
(`l₁ ≠ l₂`): the non-good quartic forms are exactly `∑ c_{ll'} u_l u_{l'} (u_l − u_{l'})²`. -/
theorem mixed_of_not_goodTop_four {h : ℕ} (F : MvPolynomial (Fin h) ℚ) (hd : F.totalDegree = 4)
    (hF : ¬ GoodTop (topPart F)) :
    ∃ l₁ l₂ : Fin h, l₁ ≠ l₂ ∧
      F.coeff (Finsupp.single l₁ 3 + Finsupp.single l₂ 1) ≠ 0 := by
  set H := topPart F with hHdef
  have hFne : F ≠ 0 := by
    intro hz; rw [hz, MvPolynomial.totalDegree_zero] at hd; omega
  have hH : H ≠ 0 := topPart_ne_zero hFne
  obtain ⟨r, hr, hmin⟩ := exists_min_support_monomial hH
  have hrdeg : r.sum (fun _ k => k) = F.totalDegree := sum_eq_totalDegree_of_mem_support_topPart hr
  have hle : r.support.card ≤ F.totalDegree := card_support_le_deg hrdeg
  have hne0 : r.support.card ≠ 0 := fun hc0 => hF (goodTop_of_card_eq_zero hr hc0)
  have hne1 : r.support.card ≠ 1 := fun hc1 => hF (goodTop_of_card_eq_one hr hc1 hmin)
  have hned : r.support.card ≠ F.totalDegree := fun hcd => hF (goodTop_of_card_eq_deg hr hcd hmin)
  have heval0 : MvPolynomial.eval (indVec r.support) H = 0 := by
    by_contra hne
    exact hF ⟨indVec r.support, indVec_zero_or_one _, Or.inl hne⟩
  have hpderiv0 : ∀ l ∈ r.support, MvPolynomial.eval (indVec r.support) (MvPolynomial.pderiv l H) = 0 := by
    intro l hl
    by_contra hne
    exact hF ⟨indVec r.support, indVec_zero_or_one _, Or.inr ⟨l, indVec_mem hl, hne⟩⟩
  have hcard23 : r.support.card = 2 ∨ r.support.card = 3 := by omega
  rcases hcard23 with hcard2 | hcard3
  · obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp hcard2
    have huS : u ∈ r.support := by simp [hS]
    have hvS : v ∈ r.support := by simp [hS]
    let m₁ : Fin h →₀ ℕ := Finsupp.single u 3 + Finsupp.single v 1
    let m₂ : Fin h →₀ ℕ := Finsupp.single u 2 + Finsupp.single v 2
    let m₃ : Fin h →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 3
    have hm₁s : m₁.support = r.support := by rw [hS]; exact support_add_pair (by omega) (by omega) huv
    have hm₂s : m₂.support = r.support := by rw [hS]; exact support_add_pair (by omega) (by omega) huv
    have hm₃s : m₃.support = r.support := by rw [hS]; exact support_add_pair (by omega) (by omega) huv
    have h12 : m₁ ≠ m₂ := fun heq => by
      have := congrArg (fun f => f u) heq; simp [m₁, m₂, Finsupp.single_eq_of_ne huv] at this
    have h13 : m₁ ≠ m₃ := fun heq => by
      have := congrArg (fun f => f u) heq; simp [m₁, m₃, Finsupp.single_eq_of_ne huv] at this
    have h23 : m₂ ≠ m₃ := fun heq => by
      have := congrArg (fun f => f u) heq; simp [m₂, m₃, Finsupp.single_eq_of_ne huv] at this
    have hcover : ∀ m ∈ H.support, m.support = r.support →
        m ∈ ({m₁, m₂, m₃} : Finset (Fin h →₀ ℕ)) := by
      intro m hm hs
      have hsum : m u + m v = 4 := by
        have := sum_eq_totalDegree_of_mem_support_topPart hm
        rw [← sum_over_support_eq_deg hs, hS, Finset.sum_pair huv, hd] at this
        exact this
      have hmu : m u ≠ 0 := Finsupp.mem_support_iff.mp (by rw [hs, hS]; simp)
      have hmv : m v ≠ 0 := Finsupp.mem_support_iff.mp (by rw [hs, hS]; simp)
      have hpair := pair_monomial_mem huv (hs.trans hS)
      have hcases : (m u = 3 ∧ m v = 1) ∨ (m u = 2 ∧ m v = 2) ∨ (m u = 1 ∧ m v = 3) := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [hpair, h1, h2]
      · right; left; rw [hpair, h1, h2]
      · right; right; rw [hpair, h1, h2]
    have hT : ∀ m ∈ ({m₁, m₂, m₃} : Finset (Fin h →₀ ℕ)), m.support = r.support := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> assumption
    have hsum3 : ∀ g : (Fin h →₀ ℕ) → ℚ,
        ∑ m ∈ ({m₁, m₂, m₃} : Finset (Fin h →₀ ℕ)), g m = g m₁ + g m₂ + g m₃ := by
      intro g
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
      ring
    have hE0 : H.coeff m₁ + H.coeff m₂ + H.coeff m₃ = 0 := by
      have := eval_indVec_of_minimal hmin
      rw [heval0] at this
      have hs := sum_filter_eq_sum_of_cover hcover hT (fun _ => (1 : ℚ))
      simp only [one_mul] at hs
      rw [hs, hsum3] at this
      exact this.symm
    have hEu : 3 * H.coeff m₁ + 2 * H.coeff m₂ + H.coeff m₃ = 0 := by
      have := eval_indVec_pderiv_of_minimal huS hmin
      rw [hpderiv0 u huS] at this
      rw [sum_filter_eq_sum_of_cover hcover hT (fun m => (m u : ℚ)), hsum3] at this
      have hm1u : (m₁ u : ℚ) = 3 := by simp [m₁, Finsupp.single_eq_of_ne huv]
      have hm2u : (m₂ u : ℚ) = 2 := by simp [m₂, Finsupp.single_eq_of_ne huv]
      have hm3u : (m₃ u : ℚ) = 1 := by simp [m₃, Finsupp.single_eq_of_ne huv]
      rw [hm1u, hm2u, hm3u, one_mul] at this
      exact this.symm
    have hEv : H.coeff m₁ + 2 * H.coeff m₂ + 3 * H.coeff m₃ = 0 := by
      have := eval_indVec_pderiv_of_minimal hvS hmin
      rw [hpderiv0 v hvS] at this
      rw [sum_filter_eq_sum_of_cover hcover hT (fun m => (m v : ℚ)), hsum3] at this
      have hm1v : (m₁ v : ℚ) = 1 := by simp [m₁, Finsupp.single_eq_of_ne (Ne.symm huv)]
      have hm2v : (m₂ v : ℚ) = 2 := by simp [m₂, Finsupp.single_eq_of_ne (Ne.symm huv)]
      have hm3v : (m₃ v : ℚ) = 3 := by simp [m₃, Finsupp.single_eq_of_ne (Ne.symm huv)]
      rw [hm1v, hm2v, hm3v, one_mul] at this
      exact this.symm
    have hc1ne : H.coeff m₁ ≠ 0 := by
      intro hc1
      have hc2 : H.coeff m₂ = 0 := by linarith
      have hc3 : H.coeff m₃ = 0 := by linarith
      have hr' := hcover r hr rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
      rcases hr' with hrm | hrm | hrm
      · rw [hrm] at hr; exact MvPolynomial.mem_support_iff.mp hr hc1
      · rw [hrm] at hr; exact MvPolynomial.mem_support_iff.mp hr hc2
      · rw [hrm] at hr; exact MvPolynomial.mem_support_iff.mp hr hc3
    have hm1deg : m₁.sum (fun _ k => k) = F.totalDegree := by
      rw [← sum_over_support_eq_deg (hm₁s.trans hS), Finset.sum_pair huv, hd]
      simp [m₁, Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne (Ne.symm huv)]
    rw [hHdef, coeff_topPart_eq, ite_eq_left hm1deg] at hc1ne
    exact ⟨u, v, huv, hc1ne⟩
  · -- |S| = 3: contradiction since H(e) = ∂_u H(e) = ∂_v H(e) = ∂_w H(e) = 0
    exfalso
    obtain ⟨u, v, w, huv, huw, hvw, hS⟩ := Finset.card_eq_three.mp hcard3
    have huS : u ∈ r.support := by simp [hS]
    have hvS : v ∈ r.support := by simp [hS]
    have hwS : w ∈ r.support := by simp [hS]
    let m₁ : Fin h →₀ ℕ := Finsupp.single u 2 + Finsupp.single v 1 + Finsupp.single w 1
    let m₂ : Fin h →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 2 + Finsupp.single w 1
    let m₃ : Fin h →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 2
    have hm₁s : m₁.support = r.support := by
      rw [hS]; exact support_add_triple (by omega) (by omega) (by omega) huv huw hvw
    have hm₂s : m₂.support = r.support := by
      rw [hS]; exact support_add_triple (by omega) (by omega) (by omega) huv huw hvw
    have hm₃s : m₃.support = r.support := by
      rw [hS]; exact support_add_triple (by omega) (by omega) (by omega) huv huw hvw
    have h12 : m₁ ≠ m₂ := fun heq => by
      have := congrArg (fun f => f u) heq
      simp [m₁, m₂, Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne huw] at this
    have h13 : m₁ ≠ m₃ := fun heq => by
      have := congrArg (fun f => f u) heq
      simp [m₁, m₃, Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne huw] at this
    have h23 : m₂ ≠ m₃ := fun heq => by
      have := congrArg (fun f => f v) heq
      simp [m₂, m₃, Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_of_ne hvw] at this
    have hcover : ∀ m ∈ H.support, m.support = r.support →
        m ∈ ({m₁, m₂, m₃} : Finset (Fin h →₀ ℕ)) := by
      intro m hm hs
      have hsum : m u + m v + m w = 4 := by
        have := sum_eq_totalDegree_of_mem_support_topPart hm
        rw [← sum_over_support_eq_deg hs, hS,
          Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw, hd] at this
        omega
      have hmu : m u ≠ 0 := Finsupp.mem_support_iff.mp (by rw [hs, hS]; simp)
      have hmv : m v ≠ 0 := Finsupp.mem_support_iff.mp (by rw [hs, hS]; simp)
      have hmw : m w ≠ 0 := Finsupp.mem_support_iff.mp (by rw [hs, hS]; simp)
      have htri := triple_monomial_mem huv huw hvw (hs.trans hS)
      have hcases : (m u = 2 ∧ m v = 1 ∧ m w = 1) ∨
                    (m u = 1 ∧ m v = 2 ∧ m w = 1) ∨
                    (m u = 1 ∧ m v = 1 ∧ m w = 2) := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; rw [htri, h1, h2, h3]
      · right; left; rw [htri, h1, h2, h3]
      · right; right; rw [htri, h1, h2, h3]
    have hT : ∀ m ∈ ({m₁, m₂, m₃} : Finset (Fin h →₀ ℕ)), m.support = r.support := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> assumption
    have hsum3 : ∀ g : (Fin h →₀ ℕ) → ℚ,
        ∑ m ∈ ({m₁, m₂, m₃} : Finset (Fin h →₀ ℕ)), g m = g m₁ + g m₂ + g m₃ := by
      intro g
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
      ring
    have hE0 : H.coeff m₁ + H.coeff m₂ + H.coeff m₃ = 0 := by
      have := eval_indVec_of_minimal hmin
      rw [heval0] at this
      have hs := sum_filter_eq_sum_of_cover hcover hT (fun _ => (1 : ℚ))
      simp only [one_mul] at hs
      rw [hs, hsum3] at this
      exact this.symm
    have hEu : 2 * H.coeff m₁ + H.coeff m₂ + H.coeff m₃ = 0 := by
      have := eval_indVec_pderiv_of_minimal huS hmin
      rw [hpderiv0 u huS] at this
      rw [sum_filter_eq_sum_of_cover hcover hT (fun m => (m u : ℚ)), hsum3] at this
      have hm1u : (m₁ u : ℚ) = 2 := by
        simp [m₁, Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne huw]
      have hm2u : (m₂ u : ℚ) = 1 := by
        simp [m₂, Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne huw]
      have hm3u : (m₃ u : ℚ) = 1 := by
        simp [m₃, Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne huw]
      rw [hm1u, hm2u, hm3u, one_mul, one_mul] at this
      exact this.symm
    have hEv : H.coeff m₁ + 2 * H.coeff m₂ + H.coeff m₃ = 0 := by
      have := eval_indVec_pderiv_of_minimal hvS hmin
      rw [hpderiv0 v hvS] at this
      rw [sum_filter_eq_sum_of_cover hcover hT (fun m => (m v : ℚ)), hsum3] at this
      have hm1v : (m₁ v : ℚ) = 1 := by
        simp [m₁, Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_of_ne hvw]
      have hm2v : (m₂ v : ℚ) = 2 := by
        simp [m₂, Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_of_ne hvw]
      have hm3v : (m₃ v : ℚ) = 1 := by
        simp [m₃, Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_of_ne hvw]
      rw [hm1v, hm2v, hm3v, one_mul, one_mul] at this
      exact this.symm
    have hEw : H.coeff m₁ + H.coeff m₂ + 2 * H.coeff m₃ = 0 := by
      have := eval_indVec_pderiv_of_minimal hwS hmin
      rw [hpderiv0 w hwS] at this
      rw [sum_filter_eq_sum_of_cover hcover hT (fun m => (m w : ℚ)), hsum3] at this
      have hm1w : (m₁ w : ℚ) = 1 := by
        simp [m₁, Finsupp.single_eq_of_ne (Ne.symm huw), Finsupp.single_eq_of_ne (Ne.symm hvw)]
      have hm2w : (m₂ w : ℚ) = 1 := by
        simp [m₂, Finsupp.single_eq_of_ne (Ne.symm huw), Finsupp.single_eq_of_ne (Ne.symm hvw)]
      have hm3w : (m₃ w : ℚ) = 2 := by
        simp [m₃, Finsupp.single_eq_of_ne (Ne.symm huw), Finsupp.single_eq_of_ne (Ne.symm hvw)]
      rw [hm1w, hm2w, hm3w, one_mul, one_mul] at this
      exact this.symm
    have hc1 : H.coeff m₁ = 0 := by linarith
    have hc2 : H.coeff m₂ = 0 := by linarith
    have hc3 : H.coeff m₃ = 0 := by linarith
    have hr' := hcover r hr rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with hrm | hrm | hrm
    · rw [hrm] at hr; exact MvPolynomial.mem_support_iff.mp hr hc1
    · rw [hrm] at hr; exact MvPolynomial.mem_support_iff.mp hr hc2
    · rw [hrm] at hr; exact MvPolynomial.mem_support_iff.mp hr hc3

end PolyProgComplexityLengthFive

end
