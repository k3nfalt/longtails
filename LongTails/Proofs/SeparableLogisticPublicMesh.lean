import LongTails.Proofs.SeparableLogisticPublicLipschitz

open Set Metric
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate
open LongTails.Proofs.SeparableLogisticPublicGeometry
open LongTails.Proofs.SeparableLogisticPublicLipschitz

namespace LongTails.Proofs.SeparableLogisticPublicMesh

def meshCheck {E : Type*} [NormedAddCommGroup E] (K : Set E) (L : ℝ) (f : E → ℝ) : Prop :=
  ∃ δ > 0, ∃ V : Finset E, (∀ v ∈ V, v ∈ K) ∧ (∀ w ∈ K, ∃ v ∈ V, ‖v-w‖ < δ) ∧
    ∀ v ∈ V, L*δ < f v

private lemma mesh_iff {E : Type*} [NormedAddCommGroup E] {K : Set E}
    (hk : IsCompact K) (hne : K.Nonempty) (f : E → ℝ) (hf : Continuous f) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ v ∈ K, ∀ w ∈ K, f v - f w ≤ L*‖v-w‖) :
    (∀ w ∈ K, 0 < f w) ↔ meshCheck K L f := by
  classical
  constructor
  · intro h
    obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn hne hf.continuousOn
    let δ := f z / (L+1)
    have hδ : 0 < δ := div_pos (h z hz) (by linarith)
    obtain ⟨V,hV,hVF,hcover⟩ := finite_cover_balls_of_compact hk hδ
    refine ⟨δ,hδ,hVF.toFinset,fun v hv => hV (hVF.mem_toFinset.mp hv),?_,?_⟩
    · intro w hw
      obtain ⟨v,hv⟩ := mem_iUnion.mp (hcover hw)
      obtain ⟨hvV,hh⟩ := mem_iUnion.mp hv
      refine ⟨v,hVF.mem_toFinset.mpr hvV,?_⟩
      simpa only [mem_ball,dist_eq_norm,norm_sub_rev w v] using hh
    · intro v hv
      have he : (L+1)*δ = f z := by dsimp [δ]; field_simp
      exact (show L*δ < f z by linarith).trans_le (hmin (hV (hVF.mem_toFinset.mp hv)))
  · rintro ⟨δ,_,V,hV,hnet,hpos⟩ w hw
    obtain ⟨v,hv,hvw⟩ := hnet w hw
    linarith only [hlip v (hV v hv) w hw,hpos v hv,mul_le_mul_of_nonneg_left hvw.le hL]

noncomputable def slope (p : Params) (q : Quadratic (Point p)) (r : ℝ) :=
  ‖q.linear‖ + 2*|q.curvature| * r

lemma mesh_target (p : Params) (k : ℕ) {b : ℝ} (hb : 0 ≤ b) (q : Quadratic (Point p)) :
    let r := 1+k*b*rowBound p
    (∀ w ∈ domain p k b, loss p w ≤ p.ε → q.value w < 0) ↔
      meshCheck (domain p k b) (max (rowBound p) (slope p q r)) (fun w => max (loss p w-p.ε) (-q.value w)) := by
  let r := 1+k*b*rowBound p
  let f := fun w => max (loss p w-p.ε) (-q.value w)
  have hρ := rowBound_nonneg p
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hk {w : Point p} (hw : w ∈ domain p k b) : ‖w‖ ≤ r := by simpa only [domain,mem_closedBall,dist_zero_right] using hw
  have he := mesh_iff (K := domain p k b) (isCompact_closedBall _ _) ⟨0,mem_closedBall_self hr⟩ f
    (((continuous_loss p).sub continuous_const).max (continuous_value q).neg) (hρ.trans (le_max_left _ (slope p q r)))
    (fun v hv w hw => by
      have hl := (le_abs_self _).trans (loss_diff p v w)
      have hq := (neg_le_abs _).trans (value_diff q (hk hv) (hk hw))
      have h₁ := mul_le_mul_of_nonneg_right (le_max_left (rowBound p) (slope p q r)) (norm_nonneg (v-w))
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right (rowBound p) (slope p q r)) (norm_nonneg (v-w))
      change -(q.value v-q.value w) ≤ slope p q r * ‖v-w‖ at hq
      apply (sub_le_iff_le_add).mpr
      apply max_le
      · linarith only [hl,h₁,le_max_left (loss p w-p.ε) (-q.value w)]
      · linarith only [hq,h₂,le_max_right (loss p w-p.ε) (-q.value w)])
  refine Iff.trans ?_ he
  constructor
  · intro h w hw
    by_cases hh : loss p w ≤ p.ε
    · exact (neg_pos.mpr (h w hw hh)).trans_le (le_max_right _ _)
    · exact (sub_pos.mpr (lt_of_not_ge hh)).trans_le (le_max_left _ _)
  · intro h w hw hh
    rcases lt_max_iff.mp (h w hw) with hbad | hq
    · linarith
    · exact neg_pos.mp hq

lemma mesh_drift (p : Params) (k : ℕ) {b η : ℝ} (hη : 0 ≤ η) (hb : η ≤ b)
    (q t : Quadratic (Point p)) :
    let r := 1+k*b*rowBound p
    let L := slope p q r + (1+b*smoothness p)*slope p t (r+b*rowBound p)
    (∀ w ∈ domain p k b, q.value w < t.value (next p η w)) ↔
      meshCheck (domain p k b) L (fun w => t.value (next p η w) - q.value w) := by
  let r := 1+k*b*rowBound p
  let f := fun w => t.value (next p η w) - q.value w
  have hρ := rowBound_nonneg p
  have hb₀ := hη.trans hb
  have hL : 0 ≤ smoothness p := by unfold smoothness; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hB : 0 ≤ r+b*rowBound p := by positivity
  have hQ : 0 ≤ slope p q r := by unfold slope; positivity
  have hT : 0 ≤ slope p t (r+b*rowBound p) := by unfold slope; positivity
  have hk {w : Point p} (hw : w ∈ domain p k b) : ‖w‖ ≤ r := by simpa only [domain,mem_closedBall,dist_zero_right] using hw
  have hnorm {w : Point p} (hw : w ∈ domain p k b) : ‖next p η w‖ ≤ r+b*rowBound p := by
    refine (norm_sub_le _ _).trans (add_le_add (hk hw) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hη]
    exact mul_le_mul hb (norm_gradient_le p w) (norm_nonneg _) hb₀
  have hmap (v w : Point p) : ‖next p η v-next p η w‖ ≤ (1+b*smoothness p)*‖v-w‖ := by
    rw [show next p η v-next p η w = (v-w)-η • (gradient p v-gradient p w) by
      simp only [next,smul_sub]; abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hη,add_mul,one_mul,mul_assoc]
    exact add_le_add_right (mul_le_mul hb (gradient_diff p v w) (norm_nonneg _) hb₀) _
  have hc : Continuous f := ((continuous_value t).comp
    ((continuous_next p).comp (continuous_const.prodMk continuous_id))).sub (continuous_value q)
  have he := mesh_iff (K := domain p k b) (isCompact_closedBall _ _) ⟨0,mem_closedBall_self hr⟩ f hc
    (show 0 ≤ slope p q r + (1+b*smoothness p)*slope p t (r+b*rowBound p) by positivity)
    (fun v hv w hw => by
      have h₁ := (le_abs_self _).trans (value_diff t (hnorm hv) (hnorm hw))
      have h₂ := (neg_le_abs _).trans (value_diff q (hk hv) (hk hw))
      have h₃ := mul_le_mul_of_nonneg_left (hmap v w) hT
      change t.value (next p η v)-t.value (next p η w) ≤ slope p t (r+b*rowBound p)*_ at h₁
      change -(q.value v-q.value w) ≤ slope p q r * _ at h₂
      dsimp only [f]
      nlinarith only [h₁,h₂,h₃])
  exact Iff.trans (by simp only [f,sub_pos]) he

end LongTails.Proofs.SeparableLogisticPublicMesh
