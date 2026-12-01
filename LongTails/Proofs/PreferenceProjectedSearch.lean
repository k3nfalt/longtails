import LongTails.Proofs.PreferenceProbeSampling
import LongTails.Proofs.DuelingReferenceDrift
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory Set OracleTemplate ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Proofs.PreferenceSampling

namespace LongTails.Proofs.PreferenceProjectedSearch

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {Ω Q X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {g : Q → Ω → Bool}

lemma iterate_potential {A : ℕ → Block Q X X} (H : ∀ i, Model ν g (A i))
    (S : ℕ → Set X) (V : ℕ → X → ℝ≥0∞) (hV : ∀ i, Measurable (V i))
    (x : X) (hx : x ∈ S 0) (n : ℕ)
    (hstep : ∀ i < n, ∀ y ∈ S i,
      (∀ z, (H i).val y z ∈ S (i+1)) ∧
      (∫⁻ z, V (i+1) ((H i).val y z) ∂((H i).law : Measure (H i).Draw)) ≤ V i y) :
    let M := Model.iterate H n
    (∀ z, M.val x z ∈ S n) ∧
    (∫⁻ z, V n (M.val x z) ∂(M.law : Measure M.Draw)) ≤ V 0 x := by
  induction n with
  | zero =>
    intro M
    refine ⟨fun _ => hx,?_⟩
    change (∫⁻ _ : M.Draw, V 0 x ∂(M.law : Measure M.Draw)) ≤ V 0 x
    simp
  | succ n ih =>
    intro Next
    let M := Model.iterate H n
    obtain ⟨hs,hint⟩ := ih (fun i hi => hstep i (by omega))
    refine ⟨fun z => (hstep n (by omega) (M.val x z.1) (hs z.1)).1 z.2,?_⟩
    let W := fun z : M.Draw × (H n).Draw => V (n+1) ((H n).val (M.val x z.1) z.2)
    have hm : Measurable W := (hV _).comp ((H n).measurable.comp
      (((M.measurable.of_uncurry_left (x := x)).comp measurable_fst).prodMk measurable_snd))
    change (∫⁻ z, W z ∂(M.law : Measure M.Draw).prod ((H n).law : Measure (H n).Draw)) ≤ _
    rw [lintegral_prod _ hm.aemeasurable]
    exact (lintegral_mono fun z => (hstep n (by omega) (M.val x z) (hs z)).2).trans hint

lemma exp_step {T : Type*} [MeasurableSpace T] (P : Measure T) [IsProbabilityMeasure P]
    {Y : T → ℝ} (hY : Measurable Y) {D : ℝ} (hD : 0 ≤ D) (hy : ∀ z, |Y z| ≤ D)
    {t V : ℝ} (ht : 0 ≤ t) (W : T → ℝ)
    (hw : ∀ z, W z ≤ V + (Y z - ∫ a, Y a ∂P) - D^2*t/2) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (t*W z)) ∂P) ≤ ENNReal.ofReal (Real.exp (t*V)) := by
  have hsg := hasSubgaussianMGF_of_mem_Icc (μ := P) hY.aemeasurable (Filter.Eventually.of_forall (fun z => abs_le.mp (hy z)))
  let c := Real.exp (t*V-D^2*t^2/2)
  have hmul (z : T) : Real.exp (t*W z) ≤ c*Real.exp (t*(Y z-∫ a, Y a ∂P)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (hw z) ht])
  have hb := hsg.mgf_le t
  simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnnorm,Real.norm_eq_abs,
    sub_neg_eq_add,← two_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hD)] at hb
  change (∫ z, Real.exp (t*(Y z-∫ a, Y a ∂P)) ∂P) ≤ Real.exp (((2*D)/2)^2*t^2/2) at hb
  rw [show (2*D)/2 = D by ring] at hb
  have hI := (hsg.integrable_exp_mul t).const_mul c
  refine (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hmul z))).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

lemma exp_probability {T : Type*} [MeasurableSpace T] (P : Measure T)
    {V : T → ℝ} (hV : Measurable V) {t a b : ℝ} (ht : 0 < t)
    (hI : (∫⁻ z, ENNReal.ofReal (Real.exp (t*V z)) ∂P) ≤ ENNReal.ofReal (Real.exp (t*a))) :
    P.real {z | b ≤ V z} ≤ Real.exp (t*(a-b)) := by
  let W := fun z => ENNReal.ofReal (Real.exp (t*V z))
  let c := ENNReal.ofReal (Real.exp (t*b))
  have hW : Measurable W := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hV))
  have he : {z | c ≤ W z} = {z | b ≤ V z} := by
    ext z
    change ENNReal.ofReal (Real.exp (t*b)) ≤ ENNReal.ofReal (Real.exp (t*V z)) ↔ _
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,Real.exp_le_exp,mul_le_mul_iff_right₀ ht]
    rfl
  have h := (mul_meas_ge_le_lintegral hW c).trans hI
  rw [he] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at h'
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h'
  rw [mul_sub,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  simpa only [Measure.real,mul_comm] using h'

variable {d : ℕ} [NeZero d]

noncomputable def stepModel (ν : Measure Ω) [IsProbabilityMeasure ν] {g : Pair d → Ω → Bool}
    (hg : Measurable (Function.uncurry g)) (N : ℕ) : Model ν g (descentStep (d := d) N) :=
  (PreferenceProbeSampling.model ν hg).adapt _
    (by change Measurable (fun z : DescentState d => ((1-2*z.1.1) • (z.2.1 : Point d),z.1)); fun_prop) _
    (by
      apply Measurable.prodMk (measurable_fst.comp measurable_fst)
      apply Measurable.prodMk
      · apply DuelingReferenceSampling.measurable_retract.comp
        change Measurable (fun z : DescentState d × Point d => (z.1.2.1 : Point d) - (z.1.1.1 / (d*Real.sqrt N)) • z.2)
        fun_prop
      · change Measurable (fun z : DescentState d × Point d => z.1.2.2 + (1-2*z.1.1.1) • (z.1.2.1 : Point d))
        fun_prop)

noncomputable def postModel (ν : Measure Ω) [IsProbabilityMeasure ν] {g : Pair d → Ω → Bool}
    (hg : Measurable (Function.uncurry g)) (N : ℕ) (ε cutoff scale : ℝ) :
    Model ν g (descent (d := d) N ε cutoff scale) :=
  (Model.iterate (fun _ => stepModel ν hg N) N).adapt _
    (by change Measurable (fun z : RangeState d => ((min (1/4:ℝ) (ε/(scale*z.1)),z.2.1),center d,(0:Point d))); fun_prop) _
    (by
      apply Measurable.ite (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const) measurable_const
      apply DuelingReferenceSampling.measurable_retract.comp
      change Measurable (fun z : RangeState d × DescentState d => (N:ℝ)⁻¹ • z.2.2.2)
      fun_prop)

omit [NeZero d] in
lemma average_append {f : Point d → ℝ} (hf : ConvexOn ℝ (Ball d) f) (i : ℕ) {u w : Point d}
    (hu : (i:ℝ)⁻¹ • u ∈ Ball d) (hz : i = 0 → u = 0) (hw : w ∈ Ball d) :
    (((i+1:ℕ):ℝ)⁻¹ • (u+w) ∈ Ball d) ∧
    ((i+1:ℕ):ℝ)*f (((i+1:ℕ):ℝ)⁻¹ • (u+w)) ≤ (i:ℝ)*f ((i:ℝ)⁻¹ • u)+f w := by
  by_cases hi : i = 0
  · simp [hi,hz hi,hw]
  have hi' : (i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  have hd : 0 < (i:ℝ)+1 := by positivity
  let a := (i:ℝ)/(i+1)
  let b := ((i:ℝ)+1)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := inv_nonneg.mpr hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp
  have he : a • ((i:ℝ)⁻¹ • u) + b • w = b • (u+w) := by
    rw [smul_smul,smul_add,show a*(i:ℝ)⁻¹ = b by dsimp [a,b]; field_simp]
  push_cast
  refine ⟨he ▸ hf.1 hu hw ha hb hab,?_⟩
  have h := hf.2 hu hw ha hb hab
  rw [he] at h
  simp only [smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h hd.le
  dsimp only [a,b] at h'
  field_simp at h' ⊢
  linarith only [h']

omit [NeZero d] in
lemma projection_energy (w x : Ball d) (v : Point d) {τ : ℝ} (hτ : 0 < τ) :
    (‖(retract ((w:Point d)-τ • v) : Point d)-x.val‖^2-‖w.val-x.val‖^2)/(2*τ) ≤
      -⟪v,w.val-x.val⟫ + τ*‖v‖^2/2 := by
  have h := OracleTemplate.norm_clip_sub_le (by norm_num : (0:ℝ)≤1) (DuelingReferenceDrift.norm_ball x.property) (w.val-τ • v)
  change ‖(retract (w.val-τ • v):Point d)-x.val‖ ≤ _ at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [show w.val-τ • v-x.val = (w.val-x.val)-τ • v by abel,norm_sub_sq_real (w.val-x.val) (τ • v),real_inner_smul_right,
    real_inner_comm v (w.val-x.val),norm_smul,Real.norm_eq_abs,abs_of_pos hτ,mul_pow] at hs
  apply (div_le_iff₀ (by positivity : 0 < 2*τ)).mpr
  linarith only [hs]

end

end LongTails.Proofs.PreferenceProjectedSearch
