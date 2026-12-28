import LongTails.Proofs.MeanLogisticProbability

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

def meets (δ : ℝ) (I : Instance p) (T : ℕ) (ν : Measure (Seed p)) :=
  (Integrable (risk I.val T) ν ∧ (∫ s, risk I.val T s ∂ν) ≤ p.ε) ∧
    ν (failure I.val T) < ENNReal.ofReal δ

lemma integrate_risk {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ) (fm : Measurable f) (fn : ∀ x, 0 ≤ f x) {e B : ℝ}
    (ep : 0 < e) (ub : ∀ᵐ x ∂ν, f x ≤ B)
    (half : ν.real {x | e/2 < f x} ≤ 1/8)
    (full : ν.real {x | e < f x} * B ≤ e/8) :
    Integrable f ν ∧ (∫ x, f x ∂ν) ≤ e := by
  have hi : Integrable f ν := by
    apply (integrable_const B).mono' fm.aestronglyMeasurable
    filter_upwards [ub] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (fn x)]
  let A := {x | e/2 < f x}
  let C := {x | e < f x}
  have am : MeasurableSet A := measurableSet_lt measurable_const fm
  have cm : MeasurableSet C := measurableSet_lt measurable_const fm
  have ai := (integrable_const (μ := ν) e).indicator am
  have ci := (integrable_const (μ := ν) B).indicator cm
  have low : ∀ᵐ x ∂ν, f x ≤ e/2 + A.indicator (fun _ => e) x + C.indicator (fun _ => B) x := by
    filter_upwards [ub] with x hx
    simp only [Set.indicator,A,C,Set.mem_ofPred_eq]
    split_ifs <;> linarith
  refine ⟨hi,?_⟩
  have i1 : Integrable (fun x => e/2 + A.indicator (fun _ => e) x) ν :=
    (integrable_const _).add ai
  have d := integral_mono_ae hi (i1.add ci) low
  simp only [Pi.add_apply] at d
  rw [integral_add i1 ci] at d
  rw [integral_add (integrable_const _) ai,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ am,integral_indicator_const _ cm,smul_eq_mul,smul_eq_mul] at d
  unfold A C at d
  linarith only [d,full,ep,mul_le_mul_of_nonneg_right half ep.le]

lemma fine_risk (hp : spec.valid p) {δ : ℝ} (hδ : 0 < δ ∧ δ < 1/1024)
    (I : Instance p) (fine : (p.n:ℝ) < 1/Real.sqrt p.ε)
    (time : 32*(p.R/p.γ)^2*(p.n:ℝ) ≤ T) (fit : fits p δ T m) :
    let q := (m:ℝ)^8
    meets δ I T ((uniform p q).map (draw p q) : Measure (Seed p)) := by
  intro q
  let ν := ((uniform p q).map (draw p q) : Measure (Seed p))
  have ⟨gp,rp,ep,_⟩ := geom hp
  have ⟨cp,r,gt⟩ := goal_pos hp hδ.1 T
  have ⟨dp,ds⟩ := hδ
  have mp : 1 ≤ m := fit.1.1
  have ql : 1 ≤ q := one_le_pow₀ (by exact_mod_cast mp)
  have qp : 0 < q := by linarith
  have hl (v : Point p) (hv : v ∈ region p q) := horizon hp I fine time qp fit.2.2.1 v hv
  have first := tail_cost hp qp I (p.ε/2) (single p T) _ (once_finite I T q T)
    (once_bound hp I fit.1 T T) (fun v hv => (hl v hv).1)
  have second := tail_cost hp qp I p.ε (goal p δ T) _ (twice_finite I T q T)
    (twice_bound hp I fit.1 T T gt fit.2.1) (fun v hv => (hl v hv).2)
  let prob := ν.real (failure I.val T)
  change prob * q ≤ goal p δ T * ratio p T at second
  have half : ν.real {s | p.ε/2 < risk I.val T s} ≤ 1/8 := by
    apply (mul_le_mul_iff_left₀ qp).mp
    apply first.trans
    have h : 8 * single p T * ratio p T ≤ q := fit.2.2.2
    linarith
  have full : prob * (q*cap p T) ≤ p.ε*δ / 16 := by
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right second cp.le).trans_eq
    unfold goal
    field_simp
  have pn : 0 ≤ prob := measureReal_nonneg
  have high : 1 ≤ cap p T := by
    have a : 0 ≤ reach p T := by unfold reach; positivity
    unfold cap
    linarith [mul_nonneg a rp.le]
  have small : p.ε < 1 :=
    hp.1.2.2.2.1.trans_le (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have less : prob < δ := by
    linarith only [full,mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ql high) pn,
      mul_lt_mul_of_pos_right small dp,dp]
  refine ⟨integrate_risk ν (risk I.val T) (measurable_risk _ _)
    (fun _ => loss_nonneg _ _) ep (bounded_risk hp I ql T) half ?_,?_⟩
  · change prob * (q*cap p T) ≤ _
    linarith only [full,mul_lt_mul_of_pos_left ds ep,ep]
  change ν (failure I.val T) < _
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal dp.le]
  exact less

end

end LongTails.Proofs.MeanLogistic
