module

public import Extraction
public import TopForm
public import Spine
public import BadShape
public import StarPencil

@[expose] public section

/-!
# Rigidity: polarized degree `4` forces scalar degree `4` for `N = 6` (Theorem 1.1(3), Theorem 1.2(2))

Let `c : Fin 6 → ℚ[t]` be separated and `R` a polarized relation with `deg_tot R_i = 4 = N − 2`.

1. If the top part of `R_i` is good, `extraction` gives the scalar relation.
2. Otherwise `mixed_of_not_goodTop_four` gives a mixed monomial `U_{l₁}³ U_{l₂}` in `R_i`.
3. By `upper_bound` every `deg R_j ≤ 4`; normalizing at `i`, the root cluster is tight
   (`S = 0`, `4 + 2 = 6`), so `spine_descent` yields the bottom spine cluster `Cs ∋ i`.
4. If `Cs` is a non-root cluster, `bad_shape_contra` (with `k = 3e_{l₁} + e_{l₂}`) is a
   contradiction.  If `Cs` is the root (`L = 0`), `star_pencil` shows the coordinates form an
   affine pencil and `pencil_scalar` gives a scalar relation with `deg Q_i = 4`.

Main result: `rigidity_six`.
-/

namespace PolyProgComplexityLengthFive

open Polynomial

/-- **Theorem 1.1(3) for `N = 6`**: polarized degree `4 = N − 2` at `i` forces a scalar relation of
degree `4` at `i`. -/
theorem rigidity_six (c : Fin 6 → ℚ[X]) (hc : Separated c) {h : ℕ}
    (R : Fin 6 → MvPolynomial (Fin h) ℚ) (hR : PolRel c h R) (i : Fin 6)
    (hi : (R i).totalDegree = 4) :
    ∃ Q : Fin 6 → ℚ[X], ScalRel c Q ∧ 4 ≤ (Q i).natDegree := by
  by_cases hg : GoodTop (topPart (R i))
  · obtain ⟨Q, hQ, hQi⟩ := extraction c R hR i hg
    exact ⟨Q, hQ, hi ▸ hQi⟩
  · obtain ⟨l₁, l₂, hlne, hcoef⟩ := mixed_of_not_goodTop_four (R i) hi hg
    have hRi_ne : R i ≠ 0 := by
      intro hz
      rw [hz, MvPolynomial.totalDegree_zero] at hi
      norm_num at hi
    have hdeg : ∀ j : Fin 6, (R j).totalDegree ≤ 4 := by
      intro j
      by_cases hj : R j = 0
      · simp [hj]
      · have := upper_bound c hc R hR j hj
        omega
    let b : Fin 6 → ℚ[X] := fun j => c j - c i
    have hb_sum : polSum Finset.univ b h R = 0 := by
      have hb_eq : b = fun j => c j + (-c i) := funext fun j => sub_eq_add_neg (c j) (c i)
      rw [hb_eq, polSum_add_const, show polSum Finset.univ c h R = 0 from hR, map_zero]
    have hsep : ∀ j ∈ (Finset.univ : Finset (Fin 6)),
        ∀ k ∈ (Finset.univ : Finset (Fin 6)), j ≠ k → 0 < (b j - b k).natDegree := by
      intro j _ k _ hjk
      have hsub : b j - b k = c j - c k := by dsimp [b]; ring
      rw [hsub]
      exact hc j k hjk
    have hcard_univ : (Finset.univ : Finset (Fin 6)).card = 6 := by
      rw [Finset.card_univ, Fintype.card_fin]
    obtain ⟨Cs, js, ds, α, _hCs_sub, _hjs_mem, hCs_card, hds, hα_inj, hstar,
        _hCs_deg, hnotCs_deg, hZ, hcase⟩ :=
      spine_descent R 4 (by norm_num) Finset.univ (by rw [hcard_univ]; norm_num) b i
        (Finset.mem_univ i) (sub_self (c i)) hsep (fun j _ => hdeg j)
        ⟨i, Finset.mem_univ i, hRi_ne, hi⟩ (Or.inl ⟨hb_sum, by rw [hcard_univ]⟩)
    have hi_Cs : i ∈ Cs := by
      by_contra hnot
      have hlt := hnotCs_deg i (Finset.mem_univ i) hnot
      omega
    rcases hcase with ⟨hCs_eq, _⟩ | ⟨D', hD', hdiv, hmin⟩
    · -- Root star case (L = 0): affine pencil ⇒ scalar relation of degree 4.
      have hα_univ : Set.InjOn α (Finset.univ : Finset (Fin 6)) := hCs_eq ▸ hα_inj
      have hα_all : Function.Injective α :=
        fun x y hxy => hα_univ (Finset.mem_univ x) (Finset.mem_univ y) hxy
      let b' : Fin 6 → ℚ[X] := fun j => b j - b js
      have hb'_sum : polSum Finset.univ b' h R = 0 := by
        have hb'_eq : b' = fun j => b j + (-b js) := funext fun j => sub_eq_add_neg (b j) (b js)
        rw [hb'_eq, polSum_add_const, hb_sum, map_zero]
      have hstar' : ∀ j : Fin 6, (b' j - Polynomial.C (α j) * Polynomial.X ^ ds).natDegree < ds :=
        fun j => hstar j (hCs_eq ▸ Finset.mem_univ j)
      obtain ⟨A, P, γ, hb'_eq⟩ :=
        star_pencil (N := 6) (h := h) (D := ds) (by norm_num) hds b' α hα_all hstar' R hb'_sum
          (by simpa using hdeg) ⟨i, by simpa using hi⟩
      have hc_eq : ∀ j : Fin 6,
          c j = (A + c i + b js) + Polynomial.C (α j) * P + Polynomial.C (γ j) := by
        intro j
        have hj := hb'_eq j
        calc c j = b' j + c i + b js := by dsimp only [b', b]; ring
          _ = (A + Polynomial.C (α j) * P + Polynomial.C (γ j)) + c i + b js := by rw [hj]
          _ = (A + c i + b js) + Polynomial.C (α j) * P + Polynomial.C (γ j) := by ring
      obtain ⟨Q, hQ, hQdeg⟩ :=
        pencil_scalar (N := 6) (by norm_num) c (A + c i + b js) P α γ hα_all hc_eq
      exact ⟨Q, hQ, by have := hQdeg i; omega⟩
    · -- Non-root case (L ≥ 1): contradiction from mixed monomial U_{l₁}³ U_{l₂}.
      exfalso
      let k : Fin h →₀ ℕ := Finsupp.single l₁ 3 + Finsupp.single l₂ 1
      have hk_deg : k.degree = 4 := by
        simp [k, map_add, Finsupp.degree_single]
      have hk_l2 : k l₂ = 1 := by
        simp [k, Finsupp.single_eq_of_ne hlne.symm]
      have hCs_le : Cs.card ≤ 5 := by
        obtain ⟨m, _, hm⟩ := hmin
        omega
      exact bad_shape_contra R 4 Cs (fun j => b j - b js) ds D' hds hD' α hα_inj hstar
        (fun j _ => hdeg j) hZ hdiv hmin hCs_card k hk_deg i hi_Cs hcoef l₂
        (by omega) (by omega)

end PolyProgComplexityLengthFive

end
