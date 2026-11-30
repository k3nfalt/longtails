import LongTails.Setups.BrightnessRotationRaw
import LongTails.Proofs.BrightnessScaledCoordinates
import LongTails.Proofs.BrightnessOpeningLaw

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace LongTails.Proofs.BrightnessNativeInitialization

open LongTails.Setups
open BrightnessRotationRaw
open ManySampleConvolutionalPerceptron (axis Space)
open TwoSampleQuadraticPerceptron (Features shift margin)
open BrightnessScaledTwoTap (centered)
open ManySampleConvolutionalPerceptronGeometry (axis_inner axis_shift_inner)
open TwoSampleQuadraticPerceptronEmbedding (inner_shift_shift shift_apply)
open BrightnessScaledCoordinates (centered_orthogonal)
open BrightnessOpeningLaw (opening)

lemma inner_reverse {d : ℕ} (x v : Features d) :
    ⟪reverseShift v,x⟫ = ⟪shift x,v⟫ := by
  have h : shift (reverseShift v) = v := by
    ext i
    change v ((finRotate d) ((finRotate d).symm i)) = v i
    rw [Equiv.apply_symm_apply]
  rw [← inner_shift_shift,h,real_inner_comm]

lemma detail_score (X : Cohort) (s : Space X.d) (R : ℝ) (T : ℕ) (i : Fin X.n) :
    ⟪(X.raw s R T).w,X.z i⟫ = X.detailScore s i := by
  have h₁ : ⟪X.z i,axis X.d⟫ = 0 := (real_inner_comm ..).trans (centered_orthogonal X.d.property _)
  have h₂ : ⟪shift (X.z i),axis X.d⟫ = 0 :=
    (real_inner_comm ..).trans ((axis_shift_inner _).trans (centered_orthogonal X.d.property _))
  change ⟪s.1.1 • centered s.2 + s.1.2 • reverseShift (centered s.2),X.z i⟫ = _
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_reverse,real_inner_comm (X.z i) (centered s.2)]
  simp only [Cohort.detailScore,centered,inner_sub_right,real_inner_smul_right,h₁,h₂,mul_zero,sub_zero]

lemma raw_native_score (X : Cohort) (s : Space X.d) (R : ℝ) (T : ℕ)
    (w : ℝ × Features X.d) (i : Fin X.n) :
    score (X.raw s R T).rows w i =
      ⟪w.1 • axis X.d + centered w.2,BrightnessScaledTwoTap.amplify R (X.x i)⟫ := by
  have he : ⟪axis X.d,axis X.d⟫ = (1:ℝ) := axis_inner X.d.property
  have hz : ⟪axis X.d,X.z i⟫ = 0 := centered_orthogonal X.d.property _
  have hw : ⟪centered w.2,axis X.d⟫ = 0 := (real_inner_comm ..).trans (centered_orthogonal X.d.property _)
  change (R*X.dc i)*w.1 + ⟪w.2,X.z i⟫ = ⟪_,X.z i + (R*X.dc i) • axis X.d⟫
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,he,hz,hw,mul_one,mul_zero]
  simp only [centered,inner_sub_left,real_inner_smul_left,hz,mul_zero,sub_zero]
  ring

lemma raw_native_direction (X : Cohort) (s : Space X.d) (R : ℝ) (T : ℕ)
    (w : ℝ × Features X.d) :
    let p := X.raw s R T
    let g : ℝ × Features X.d := (answer p.rows w).1
    g.1 • axis X.d + g.2 =
      (X.n : ℝ)⁻¹ • ∑ i, vote (score p.rows w i) • BrightnessScaledTwoTap.amplify R (X.x i) := by
  let v := fun i => vote (score (X.raw s R T).rows w i)
  change ((X.n : ℝ)⁻¹ * ∑ i, (R*X.dc i)*v i) • axis X.d +
    (X.n : ℝ)⁻¹ • ∑ i, v i • X.z i =
    (X.n : ℝ)⁻¹ • ∑ i, v i • (X.z i + (R*X.dc i) • axis X.d)
  rw [mul_smul,Finset.sum_smul,← smul_add]
  congr 1
  simp only [smul_add,Finset.sum_add_distrib,smul_smul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

lemma matched (X : Cohort) (s : Space X.d) (R : ℝ) (hR : 0 < R) (T : ℕ) (i : Fin X.n) :
    let p := X.raw s R T
    let q := X.joint s R
    score p.rows p.input.start i =
      margin .conv X.d (BrightnessScaledTwoTap.amplify R (X.x i)) (BrightnessScaledTwoTap.start q) := by
  dsimp only
  let q := X.joint s R
  rw [← BrightnessScaledCoordinates.physical_initial q hR]
  change (R*X.dc i) * ((X.raw s R T).t/R) + ⟪(X.raw s R T).w,X.z i⟫ =
    margin .conv q.d (BrightnessScaledTwoTap.amplify q.R (X.x i)) _
  rw [BrightnessScaledCoordinates.physical_margin q (BrightnessScaledCoordinates.initial q) (X.x i) hR
    (centered_orthogonal X.d.property s.2)]
  rw [detail_score]
  have hz : ⟪X.z i,axis X.d⟫ = 0 := (real_inner_comm ..).trans (centered_orthogonal X.d.property _)
  have hsz : ⟪shift (X.z i),axis X.d⟫ = 0 :=
    (real_inner_comm ..).trans ((axis_shift_inner _).trans (centered_orthogonal X.d.property _))
  dsimp [q,Cohort.raw,Cohort.joint,BrightnessScaledCoordinates.initial,
    BrightnessScaledTwoTap.brightness,BrightnessScaledTwoTap.contrast,BrightnessScaledTwoTap.smooth,
    Cohort.detailScore,Cohort.dc]
  change _ = _ + _ * ⟪(Real.sqrt 2)⁻¹ • (X.z i - shift (X.z i)),centered s.2⟫ +
    _ * ⟪(Real.sqrt 2)⁻¹ • (X.z i + shift (X.z i)),centered s.2⟫
  simp only [real_inner_smul_left,inner_sub_left,inner_add_left,centered,inner_sub_right,
    real_inner_smul_right,hz,hsz,mul_zero,sub_zero]
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  field_simp
  ring_nf at *
  simp [ht]

noncomputable def firstVote (X : Cohort) (s : Space X.d) : ℝ :=
  opening X.dc (X.detailScore s) ((s.1.1+s.1.2)*⟪axis X.d,s.2⟫)

lemma raw_opening (X : Cohort) (s : Space X.d) (R : ℝ) (T : ℕ) :
    (X.raw s R T).b = firstVote X s := by
  change (X.n : ℝ)⁻¹ * (∑ i : Fin X.n, X.dc i * vote ((X.raw s R T).t * X.dc i + ⟪(X.raw s R T).w,X.z i⟫)) = _
  unfold firstVote opening
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [detail_score]
  simp [Cohort.raw,vote,Real.sigmoid_def,mul_comm]

lemma shift_vote (X : Cohort) (ab : ℝ × ℝ) (v : Features X.d) (t : ℝ) :
    firstVote X (ab,v+t • axis X.d) =
      opening X.dc (X.detailScore (ab,v)) ((ab.1+ab.2)*(⟪axis X.d,v⟫+t)) := by
  have hz (i : Fin X.n) : ⟪X.z i,axis X.d⟫ = 0 := (real_inner_comm ..).trans (centered_orthogonal X.d.property _)
  have hy (i : Fin X.n) : ⟪shift (X.z i),axis X.d⟫ = 0 :=
    (real_inner_comm ..).trans ((axis_shift_inner _).trans (centered_orthogonal X.d.property _))
  unfold firstVote
  congr 1
  · funext i
    simp only [Cohort.detailScore,inner_add_right,real_inner_smul_right,hz,hy,mul_zero,add_zero]
  · rw [inner_add_right,real_inner_smul_right]
    have he : ⟪axis X.d,axis X.d⟫ = (1:ℝ) := axis_inner X.d.property
    erw [he,mul_one]

lemma vote_continuous (X : Cohort) : Continuous (firstVote X) := by
  unfold firstVote opening Cohort.detailScore
  fun_prop

lemma native_pullback (X : Cohort) (hX : X.Regular) {P : ℝ → Prop}
    (hp : ∀ᵐ y ∂volume, P y) :
    ∀ᵐ s : Space X.d ∂volume, s.1.1+s.1.2 ≠ 0 → P (firstVote X s) := by
  obtain ⟨B,hsub,hB,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have good : ∀ᵐ y ∂volume, y ∉ B := (measure_eq_zero_iff_ae_notMem.mp hnull)
  suffices H : ∀ᵐ s : Space X.d ∂volume, s.1.1+s.1.2 ≠ 0 → firstVote X s ∉ B by
    filter_upwards [H] with s hs hn using not_not.mp (fun hb => hs hn (hsub hb))
  have hm : MeasurableSet {s : Space X.d | s.1.1+s.1.2 ≠ 0 → firstVote X s ∉ B} := by
    apply MeasurableSet.imp
    · exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
    · exact hB.compl.preimage (vote_continuous X).measurable
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply ae_of_all
  intro ab
  by_cases hab : ab.1+ab.2 = 0
  · exact ae_of_all _ fun _ hn => False.elim (hn hab)
  have hh (v : Features X.d) : ∀ᵐ t : ℝ ∂volume, firstVote X (ab,v+t • axis X.d) ∉ B := by
    simp_rw [shift_vote]
    have ho := BrightnessOpeningLaw.ae_opening X.dc (X.detailScore (ab,v)) ⟨X.i,hX.pos.ne'⟩ good
    let c := ab.1+ab.2
    apply BrightnessOpeningLaw.pullback (g := fun _ => c) _ measurable_const (fun _ => hab) _ ho
    · intro t
      simpa [c] using (((hasDerivAt_id t).const_add ⟪axis X.d,v⟫).const_mul c)
    · intro x y he
      dsimp [c] at he
      exact add_left_cancel (mul_left_cancel₀ hab he)
  have hm' : MeasurableSet {z : Features X.d × ℝ | firstVote X (ab,z.1+z.2 • axis X.d) ∉ B} :=
    hB.compl.preimage ((vote_continuous X).comp (by fun_prop)).measurable
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm (μ := volume) (ν := volume) hm').mp
    (ae_of_all _ hh)).exists
  have htr := (measurePreserving_add_right (volume : Measure (Features X.d)) (-(t • axis X.d))).quasiMeasurePreserving.ae ht
  filter_upwards [htr] with v hv
  simpa using fun _ : ab.1+ab.2 ≠ 0 => hv

lemma region_open (X : Cohort) : IsOpen X.region := by
  unfold Cohort.region
  apply IsOpen.inter (isOpen_lt continuous_norm continuous_const)
  apply IsOpen.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  apply IsOpen.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  exact isOpen_lt (g := X.debt) (f := fun _ => (0:ℝ)) continuous_const (by
    unfold Cohort.debt Cohort.detailScore
    fun_prop)

lemma region_nonempty (X : Cohort) (h : X.Regular) : X.region.Nonempty := by
  obtain ⟨u,hu,hsep⟩ : ∃ u : Features X.d, ‖u‖ = 1 ∧
      ∀ i : Fin X.n, X.γ ≤ ⟪u,BrightnessScaledTwoTap.contrast (X.x i)⟫ := h.geometry.2.2.2
  let A := fun i => ⟪X.z i,u⟫
  let B := fun i => ⟪shift (X.z i),u⟫
  have hdiff (i : Fin X.n) : B i < A i := by
    have hi := h.margin.trans_le (hsep i)
    rw [real_inner_comm (BrightnessScaledTwoTap.contrast (X.x i)) u] at hi
    change 0 < ⟪(Real.sqrt 2)⁻¹ • (X.z i-shift (X.z i)),u⟫ at hi
    rw [real_inner_smul_left,inner_sub_left] at hi
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity)).mp hi)
  have hpos : 0 < X.weight * (A X.i - B X.i) + (1-X.weight) * (A X.j - B X.j) := by
    have hi := sub_pos.mpr (hdiff X.i)
    have hj := sub_pos.mpr (hdiff X.j)
    have hw := h.weight
    rcases hw.1.eq_or_lt with h0 | hp
    · simpa [← h0] using hj
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hi) (mul_nonneg (sub_nonneg.mpr hw.2) hj.le)
  by_cases ha : 0 < X.weight*A X.i + (1-X.weight)*A X.j
  · refine ⟨((-1,0),u),?_,by norm_num,by norm_num,?_⟩
    · norm_num [Prod.norm_def,hu]
    · change 0 < -(X.weight*((-1)*A X.i+0*B X.i)+(1-X.weight)*((-1)*A X.j+0*B X.j))
      linarith
  · refine ⟨((0,1),u),?_,by norm_num,by norm_num,?_⟩
    · norm_num [Prod.norm_def,hu]
    · change 0 < -(X.weight*(0*A X.i+1*B X.i)+(1-X.weight)*(0*A X.j+1*B X.j))
      linarith

lemma law_probability (X : Cohort) (hX : X.Regular) : IsProbabilityMeasure X.law := by
  have hfin : volume X.region < ⊤ := lt_of_le_of_lt (measure_mono (t := Metric.ball 0 4)
    (fun s hs => by simpa using hs.1)) measure_ball_lt_top
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    ((region_open X).measure_pos volume (region_nonempty X hX)).ne' hfin.ne

lemma ae_region (X : Cohort) : ∀ᵐ s ∂X.law, s ∈ X.region :=
  Measure.ae_smul_measure (ae_restrict_mem (region_open X).measurableSet) _

lemma ae_native_clearance (X : Cohort) (hX : X.Regular) {a : ℝ} (ha : 1 < a) :
    ∀ᵐ s ∂X.law, ∃ c > (0 : ℝ), ∀ R T k,
      c * BrightnessRotationClearance.radius a k ≤ ‖(X.raw s R T).phase k‖ := by
  let p := X.raw 0 1 0
  have hneg : p.negative < 0 := by
    apply mul_neg_of_pos_of_neg (by positivity : 0 < (p.n : ℝ)⁻¹)
    apply Finset.sum_neg'
    · intro i _
      split <;> linarith
    · exact ⟨X.j,Finset.mem_univ _,by simp [p,Cohort.raw,hX.neg]⟩
  have hpos : 0 ≤ p.positive := by
    apply mul_nonneg (by positivity : 0 ≤ (p.n : ℝ)⁻¹)
    apply Finset.sum_nonneg
    intro i _
    split <;> linarith
  let _ : Fact (0 < p.period) := ⟨sub_pos.mpr (hneg.trans_le hpos)⟩
  let centers := fun k : ℕ => -(k • (p.positive : AddCircle p.period))
  have h := BrightnessRotationClearance.ae_clearance centers
    (BrightnessRotationClearance.radius_pos a) (BrightnessRotationClearance.summable_radius ha)
  have hn := native_pullback X hX (BrightnessRotationClearance.ae_real_projection h)
  have hl : X.law ≪ volume :=
    Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [hl.ae_le hn,ae_region X] with s hs hreg
  obtain ⟨c,hc,hk⟩ := hs hreg.2.1
  refine ⟨c,hc,fun R T k => ?_⟩
  change c * _ ≤ ‖((X.raw s R T).b : AddCircle p.period) + k • (p.positive : AddCircle p.period)‖
  rw [raw_opening]
  simpa only [centers,dist_eq_norm,sub_neg_eq_add] using hk k

end LongTails.Proofs.BrightnessNativeInitialization
