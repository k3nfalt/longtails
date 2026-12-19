import LongTails.Proofs.QuadraticEnvelope
import LongTails.Proofs.CompactConjugate
import LongTails.Proofs.HiddenDecompositionEnergy
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped RealInnerProductSpace

namespace LongTails.Proofs.PooledFeedback

open QuadraticEnvelope

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Model (L c : ℝ) (f : E → ℝ) : Prop where
  pos : 0 < L
  scale : 0 < c
  convex : ConvexOn ℝ Set.univ f
  diff : ∀ x y, f x - f y ≤ 2 * c * ‖x - y‖

def prox (L : ℝ) (f : E → ℝ) (x : E) : E :=
  Classical.epsilon fun z => ∀ y, cost L x (z, f z) ≤ cost L x (y, f y)

def env (L : ℝ) (f : E → ℝ) (x : E) : ℝ := cost L x (prox L f x, f (prox L f x))

def direction (L : ℝ) (f : E → ℝ) (x : E) : E := L • (x - prox L f x)

variable [FiniteDimensional ℝ E] {L c : ℝ} {f : E → ℝ}

lemma Model.best (h : Model L c f) (x y : E) :
    env L f x ≤ cost L x (y, f y) := by
  have hL := h.pos
  have hc := h.scale
  have hf : Continuous f := by simpa using h.convex.continuousOn_interior
  have ht : Continuous (fun z => cost L x (z, f z)) := by unfold cost; fun_prop
  obtain ⟨z,hz,hmin⟩ := (isCompact_closedBall x (4*c/L)).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self (by positivity)⟩ ht.continuousOn
  have ha : ∃ z, ∀ y, cost L x (z, f z) ≤ cost L x (y, f y) := by
    refine ⟨z, fun v => ?_⟩
    by_cases hv : v ∈ Metric.closedBall x (4*c/L)
    · exact hmin hv
    have hb := hmin (Metric.mem_closedBall_self (by positivity : 0 ≤ 4*c/L))
    apply le_trans hb
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hv
    have hh := (div_lt_iff₀ hL).mp hv
    simp only [cost, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add]
    nlinarith only [h.diff x v, mul_le_mul_of_nonneg_right hh.le (norm_nonneg (x-v))]
  exact Classical.epsilon_spec ha y

lemma Model.close (h : Model L c f) (x : E) : L * ‖x - prox L f x‖ ≤ 4 * c := by
  have ha := h.best x x
  simp only [env, cost, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add] at ha
  by_cases hz : ‖x - prox L f x‖ = 0
  · rw [hz, mul_zero]; exact mul_nonneg (by norm_num) h.scale.le
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  linarith only [ha, h.diff x (prox L f x)]

lemma Model.lower (h : Model L c f) (x y : E) :
    L / 2 * ‖(y - prox L f y) - (x - prox L f x)‖ ^ 2 ≤
      env L f y - env L f x - ⟪direction L f x, y - x⟫ := by
  let S := {w : E × ℝ | f w.1 ≤ w.2}
  have hc : Convex ℝ S := by
    intro a ha b hb u v hu hv huv
    exact (h.convex.2 (Set.mem_univ a.1) (Set.mem_univ b.1) hu hv huv).trans
      (add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv))
  have hm : ∀ w ∈ S, cost L x (prox L f x, f (prox L f x)) ≤ cost L x w := by
    intro w hw
    exact (h.best x w.1).trans (add_le_add_right (show f w.1 ≤ w.2 from hw) _)
  have he := optimality h.pos.le hc
    (show (prox L f x, f (prox L f x)) ∈ S from le_refl (f (prox L f x))) hm
    (show (prox L f y, f (prox L f y)) ∈ S from le_refl (f (prox L f y)))
  rw [env, env, direction, cost_difference, show (y - prox L f y) - (x - prox L f x) =
    (y - x) - (prox L f y - prox L f x) by abel]
  exact le_add_of_nonneg_left he

lemma Model.gradient (h : Model L c f) (x : E) :
    HasGradientAt (env L f) (direction L f x) x := by
  apply CompactConjugate.hasGradientAt_of_quadratic_remainder _ _ _ (L / 2)
  intro y
  have hL := h.pos
  refine ⟨le_trans (by positivity) (h.lower x y), ?_⟩
  have hd := cost_difference L x y (prox L f x, f (prox L f x)) (prox L f x, f (prox L f x))
  simp only [sub_self, inner_zero_right, mul_zero, sub_zero, zero_add] at hd
  unfold direction
  unfold env
  have hh := h.best y (prox L f x)
  unfold env at hh
  linarith only [hh, hd]

lemma Model.lip (h : Model L c f) (x y : E) :
    ‖direction L f x - direction L f y‖ ≤ L * ‖x - y‖ := by
  let u := (x - prox L f x) - (y - prox L f y)
  have ha := h.lower x y
  have hb := h.lower y x
  rw [norm_sub_rev, ← neg_sub x y, inner_neg_right] at ha
  have he : L * ‖u‖ ^ 2 ≤ ⟪direction L f x - direction L f y, x - y⟫ := by
    rw [inner_sub_left]
    unfold u
    linarith only [ha, hb]
  have hs : ‖direction L f x - direction L f y‖ = L * ‖u‖ := by
    unfold direction u
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg h.pos.le]
  have ht := he.trans (real_inner_le_norm _ _)
  rw [hs] at ht ⊢
  by_cases hz : ‖u‖ = 0
  · rw [hz, mul_zero]; exact mul_nonneg h.pos.le (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  linarith only [ht]

lemma Model.same {F : E → ℝ} (h : Model L c f) (H : Model L c F) (x : E)
    (he : ∀ y, L * ‖x - y‖ ≤ 4 * c → f y = F y) :
    direction L f x = direction L F x := by
  have h₁ := h.best x (prox L F x)
  have h₂ := H.best x (prox L f x)
  unfold env at h₁ h₂
  rw [he _ (H.close x)] at h₁
  rw [← he _ (h.close x)] at h₂
  have ha : prox L f x = prox L F x := by
    have hm : ∀ y, cost L x (prox L F x, f (prox L F x)) ≤ cost L x (y, f y) := by
      intro y
      rw [he _ (H.close x)]
      exact h₂.trans (h.best x y)
    let z := prox L f x
    let w := prox L F x
    have hh := hm ((1/2 : ℝ) • z + (1/2 : ℝ) • w)
    have hc := h.convex.2 (Set.mem_univ z) (Set.mem_univ w)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hd : x - ((1/2 : ℝ) • z + (1/2 : ℝ) • w) =
        (1/2 : ℝ) • ((x-z) + (x-w)) := by module
    have hp := parallelogram_law_with_norm ℝ (x-z) (x-w)
    rw [show x-z-(x-w) = w-z by abel] at hp
    have hl := h.best x w
    change cost L x (z, f z) ≤ _ at hl
    change cost L x (w, f w) ≤ _ at hh
    simp only [cost, hd, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hl hh
    simp only [smul_eq_mul] at hc
    have ht : L * ‖w-z‖ ^ 2 ≤ 0 := by
      linarith only [hl, hh, hc, congrArg (fun a => L*a) hp]
    have hz : ‖w-z‖ ^ 2 = 0 :=
      le_antisymm (le_of_mul_le_mul_left (by simpa using ht) h.pos) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm
  rw [direction, direction, ha]

end

end LongTails.Proofs.PooledFeedback
