import LongTails.Proofs.PooledFeedbackFacets

open LongTails.Setups.PooledErrorFeedback
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PooledFeedback.Shape

open FiniteSumNondualLowerComponents

variable {k d : ℕ} (p : Shape k) (π : Labels d k)

lemma hidden_norm : ‖hiddenPoint π p.a‖ = p.R / 2 := by
  have hh := (SmoothConvexFiniteChain.hiddenPoint_norm_sq π p.a).trans p.radius
  nlinarith [norm_nonneg (hiddenPoint π p.a), p.hR]

lemma obj_ge (x : Vec d) : -(p.c * p.a) ≤ p.obj π x := by
  let z := prox p.L (p.base π (k+1)) x
  have h := mul_le_mul_of_nonneg_left (p.flat π (k+1) z) p.hc.le
  change _ ≤ p.L / 2 * ‖x-z‖ ^ 2 + p.c * p.roof π (k+1) z
  linarith only [h, mul_nonneg (half_pos p.hL).le (sq_nonneg ‖x-z‖)]

lemma obj_min : p.obj π (hiddenPoint π p.a) = -(p.c * p.a) := by
  let u := hiddenPoint π p.a
  have h : p.roof π (k+1) u ≤ -p.a := by
    apply p.roof_le
    · unfold u
      rw [p.hidden_norm]
      linarith [p.small.1, p.hR]
    · exact le_rfl
    · intro j _
      unfold u
      rw [hiddenPoint_apply]
      linarith [mul_nonneg p.hδ.le (Nat.cast_nonneg (α := ℝ) j.val)]
  refine le_antisymm (((p.model π (k+1)).best u u).trans ?_) (p.obj_ge π _)
  simpa [QuadraticEnvelope.cost, base] using mul_le_mul_of_nonneg_left h p.hc.le

lemma minimum : IsMinOn (p.obj π) Set.univ (hiddenPoint π p.a) := by
  intro x _
  exact (p.obj_min π).le.trans (p.obj_ge π x)

lemma gradient_eq : gradient (p.obj π) = p.field π (k+1) := by
  funext x
  exact ((p.model π (k+1)).gradient x).gradient

lemma convex : ConvexOn ℝ Set.univ (p.obj π) := by
  apply OracleTemplate.HiddenDecompositionEnergy.convex_of_gradient_support
    (G := p.field π (k+1))
  intro x y
  have h := (p.model π (k+1)).lower x y
  have hn := le_trans (by have := p.hL; positivity) h
  unfold obj field
  linarith only [hn]

lemma nearby {x y : Vec d} (hy : p.L * ‖x-y‖ ≤ 4 * p.c) : ‖x-y‖ ≤ p.δ / 4 := by
  apply le_of_mul_le_mul_left _ p.hL
  linarith only [hy, p.width]

lemma hidden_field (n : Fin (k+1)) (x : Vec d)
    (hx : ‖x‖ ≤ 3 * p.R → ∀ j : Fin (k+1), n.val ≤ j.val → |x (π j)| ≤ p.δ) :
    p.field π (k+1) x = p.field π (n.val+1) x := by
  apply Model.same (p.model π (k+1)) (p.model π (n.val+1))
  intro y hy
  have hn := p.nearby hy
  unfold base
  congr 1
  apply le_antisymm
  · apply p.roof_le _ _ _ _ (p.wall π _ _) (p.flat π _ _)
    intro j _
    by_cases hj : j.val < n.val+1
    · exact p.facet π _ _ j hj
    by_cases h : ‖x‖ ≤ 3 * p.R
    · have h₁ := (abs_le.mp (hx h j (by omega))).1
      have h₂ := (abs_le.mp (hx h n le_rfl)).2
      have h₃ := (abs_le.mp (coord x y (π j))).2
      have h₄ := (abs_le.mp (coord x y (π n))).1
      have h₅ : (n.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.le_of_not_gt hj
      linarith only [hn, h₁, h₂, h₃, h₄, mul_le_mul_of_nonneg_left h₅ p.hδ.le,
        p.facet π (n.val+1) y n (by omega), p.hδ]
    · have hs : |y (π j)| ≤ ‖y‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y (π j)
      linarith only [p.wall π (n.val+1) y, (abs_le.mp hs).1,
        mul_nonneg p.hδ.le (Nat.cast_nonneg (α := ℝ) j.val), hn,
        norm_sub_norm_le x y, h, p.small.1, p.small.2, p.hR]
  · apply p.roof_le _ _ _ _ (p.wall π _ _) (p.flat π _ _)
    exact fun j _ => p.facet π _ _ j j.isLt

lemma hidden_loss (x : Vec d)
    (hx : ‖x‖ ≤ 3 * p.R → |x (π (Fin.last k))| ≤ p.δ) :
    p.c * p.a / 2 ≤ p.obj π x + p.c * p.a := by
  let z := prox p.L (p.base π (k+1)) x
  have hn : ‖x-z‖ ≤ p.δ / 4 := p.nearby ((p.model π (k+1)).close x)
  have hb : -(p.a / 2) ≤ p.roof π (k+1) z := by
    by_cases h : ‖x‖ ≤ 3 * p.R
    · have hh := p.facet π (k+1) z (Fin.last k) (Fin.last k).isLt
      rw [Fin.val_last] at hh
      linarith only [hh, (abs_le.mp (hx h)).2, (abs_le.mp (coord x z (π (Fin.last k)))).1,
        hn, p.spacing, p.hδ, p.ha]
    · linarith only [hn, norm_sub_norm_le x z, h, p.wall π (k+1) z,
        p.small.1, p.small.2, p.hR, p.ha]
  change _ ≤ p.L / 2 * ‖x-z‖ ^ 2 + p.c * p.roof π (k+1) z + _
  linarith only [mul_le_mul_of_nonneg_left hb p.hc.le,
    mul_nonneg (half_pos p.hL).le (sq_nonneg ‖x-z‖)]

end LongTails.Proofs.PooledFeedback.Shape
