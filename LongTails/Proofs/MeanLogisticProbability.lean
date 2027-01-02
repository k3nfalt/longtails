import LongTails.Proofs.MeanLogisticTrajectory

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

open ProbabilityTheory

variable {q : ℝ}

lemma region_pos (hp : spec.valid p) (qp : 0 < q) : vol p (region p q) ≠ 0 := by
  have rp := (geom hp).2.1
  have h : 0 < q*p.R := by positivity
  exact ((Metric.isOpen_ball.measure_pos (vol p) (Metric.nonempty_ball.mpr h)).trans_le
    (measure_mono Metric.ball_subset_closedBall)).ne'

lemma ratio_eq (hp : spec.valid p) (q : ℝ) (T : ℕ) :
    (vol p).real (outer p T q) = ratio p T * (vol p).real (region p q) := by
  have ⟨gp,rp,_,hh⟩ := geom hp
  have r : 0 < (reach p T + extra p)/p.R := by unfold reach extra; positivity
  have e : q * (reach p T + extra p) = (reach p T + extra p)/p.R * (q*p.R) := by field_simp
  rw [measureReal_def,outer,e,Measure.addHaar_closedBall_mul_of_pos _ _ r,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    show Module.finrank ℝ (Point p) = (p.d:ℕ) by simp [Point]]
  rfl

lemma uniform_eq (hp : spec.valid p) (qp : 0 < q) :
    (uniform p q : Measure (Point p)) = cond (vol p) (region p q) := by
  unfold uniform
  erw [dite_eq_left (region_pos hp qp)]
  rfl

lemma draw_meas (p : Params) (q : ℝ) : Measurable (draw p q) :=
  measurable_const.prodMk measurable_id

lemma draw_risk (I : Instance p) (T : ℕ) (qp : 0 < q) (v : Point p) :
    risk I.val T (draw p q v) = finalLoss I q T v := by
  have a : 0 < p.n*q := by positivity
  simp only [risk,draw,positive,dite_eq_left a,finalLoss]

lemma tail_cost (hp : spec.valid p) (qp : 0 < q) (I : Instance p) (e b : ℝ)
    (A : Set (Point p)) (ha : vol p A ≠ ∞)
    (cost : (vol p).real A ≤ b * unitCost p T q)
    (tail : ∀ v ∈ region p q, e < finalLoss I q T v → v ∈ A) :
    let ν := ((uniform p q).map (draw p q) : Measure (Seed p))
    ν.real {s | e < risk I.val T s} * q ≤ b * ratio p T := by
  intro ν
  let S := {s | e < risk I.val T s}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (measurable_risk _ _)
  have sub : region p q ∩ draw p q ⁻¹' S ⊆ A := by
    rintro v ⟨hv,h⟩
    apply tail v hv
    rw [← draw_risk I T qp]
    exact h
  have a := (measureReal_mono sub ha).trans cost
  rw [unitCost,ratio_eq hp] at a
  have rp := ENNReal.toReal_pos (region_pos hp qp) (finite_ball p _)
  change ν.real S * q ≤ _
  unfold ν
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map,Measure.map_apply (draw_meas p q) hm,
    uniform_eq hp qp,cond_apply (show MeasurableSet (region p q) from measurableSet_closedBall), ENNReal.toReal_mul,
    ENNReal.toReal_inv,← measureReal_def,← measureReal_def]
  change 0 < (vol p).real (region p q) at rp
  rw [mul_assoc,inv_mul_le_iff₀ rp]
  rw [← mul_div_assoc,le_div_iff₀ qp] at a
  linarith only [a]

lemma bounded_risk (hp : spec.valid p) (I : Instance p) (ql : 1 ≤ q) (T : ℕ) :
    let ν := ((uniform p q).map (draw p q) : Measure (Seed p))
    ∀ᵐ s ∂ν, risk I.val T s ≤ q*cap p T := by
  have qp : 0 < q := by linarith
  intro ν
  unfold ν
  rw [ProbabilityMeasure.toMeasure_map, uniform_eq hp qp]
  apply (ae_map_iff (draw_meas p q).aemeasurable
    (measurableSet_le (measurable_risk _ _) measurable_const)).mpr
  apply ae_cond_of_forall_mem measurableSet_closedBall
  intro v hv
  rw [draw_risk I T qp]
  exact loss_cap hp I ql T v hv

end

end LongTails.Proofs.MeanLogistic
