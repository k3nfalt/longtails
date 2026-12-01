import LongTails.Proofs.PreferenceReferenceDrift
import LongTails.Proofs.PreferenceDirectionEstimate
import LongTails.Proofs.PreferenceSurvey

open MeasureTheory Set Metric OracleTemplate
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball score)
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Algorithms.DuelingReferenceDescent (Direction retract)
open LongTails.Proofs.PreferenceSampling LongTails.Proofs.PreferenceScreening LongTails.Proofs.PreferenceScouting
open LongTails.Proofs.PreferenceLocalObjective LongTails.Proofs.PreferenceRangeMoments

namespace LongTails.Proofs.PreferenceGrowth

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {g : Pair d → Ω → Bool}

noncomputable def scoreModel (hg : Measurable (Function.uncurry g)) (n : ℕ) : Model ν g (repeatedScore n) :=
  ⟨Fin n → Ω,⟨Measure.pi fun _ : Fin n => ν,inferInstance⟩,meanBit g,measurable_meanBit hg n,scoreRepresents g n⟩

noncomputable def candidateModel (hg : Measurable (Function.uncurry g)) (N n : ℕ) (c : ℝ) (q : ℕ) :
    Model ν g (growthCandidate N n c q) := by
  let B := (PreferenceProbeSampling.model ν hg).copies N
  let V := B.adapt (fun s : RangeState d => ((0:Point d),(1/4:ℝ),s.2.1))
    (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_snd)))
    (fun _ vs => retract (NormedSpace.normalize (∑ i, vs i))) (by
      apply DuelingReferenceSampling.measurable_retract.comp
      unfold NormedSpace.normalize
      fun_prop)
  exact V.combine (scoreModel hg n) (fun _ y => (y,center d)) (measurable_snd.prodMk measurable_const)
    (fun s y r => (y,decide (2*c*(2*s.1)^q ≤ r))) (by
      apply Measurable.prodMk (measurable_snd.comp measurable_fst)
      apply measurable_to_bool
      simp only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq]
      apply measurableSet_le _ measurable_snd
      fun_prop)

noncomputable def growLevelModel (hg : Measurable (Function.uncurry g)) (N n K : ℕ) (c : ℝ) (q : ℕ) :
    Model ν g (growthLevel N n K c q) :=
  ((candidateModel hg N n c q).copies (K+1)).adapt id measurable_id _ (by
    apply Measurable.ite
    · simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact (measurableSet_eq_fun ((measurable_snd.comp measurable_snd).comp measurable_fst) measurable_const).inter
        (measurableSet_le measurable_const (measurable_const.mul ((flagCount_measurable _).comp measurable_snd)))
    · exact (measurable_const.mul (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_store.comp measurable_snd).prodMk measurable_const)
    · exact (measurable_fst.comp measurable_fst).prodMk (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_const))

noncomputable def growStageModel {p : Params} {g : Pair p.d → Ω → Bool} (hg : Measurable (Function.uncurry g))
    (ε δ : ℝ) (i : ℕ) : Model ν g (growthStage p ε δ i) := growLevelModel hg _ _ _ _ _

noncomputable def growthModel {p : Params} {g : Pair p.d → Ω → Bool} (hg : Measurable (Function.uncurry g))
    (ε δ : ℝ) : Model ν g (grow p ε δ) := Model.iterate (growStageModel hg ε δ) _

lemma probe_gradient {p : Params} {g : Pair p.d → Ω → Bool} (hg : Measurable (Function.uncurry g))
    {f : Point p.d → ℝ} {ψ : ℝ → ℝ}
    (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val-f x.2.val))
    (R : References p.d) {F : Point p.d → ℝ} {L : NNReal} (hL : LipschitzWith L F)
    (heq : ∀ x ∈ Ball p.d, F x = scoreAt ψ f R (f x)) (x : Point p.d) {s : ℝ} (hs : 0 < s)
    (hmem : ∀ u : Direction p.d, x+s • (u:Point p.d) ∈ Ball p.d) :
    let M := PreferenceProbeSampling.model ν hg
    let v := ∫ z, M.val (x,s,R) z ∂(M.law : Measure M.Draw)
    HasGradientAt (ZerothOrder.ballSmooth F s) v x := by
  intro M v
  have hv : v = LocalPopulationSmoothing.boundaryField F s x := by
    change (∫ z, PreferenceProbeSampling.sample g (x,s,R) z ∂(drawLaw p.d : Measure _).prod ν) = _
    rw [PreferenceProbeSampling.sample_mean ν hg f ψ hmean (x,s,R)]
    unfold LocalPopulationSmoothing.boundaryField
    apply integral_congr_ae
    filter_upwards [] with u
    simp only [DuelingReferenceDrift.retract_eq (hmem u),heq _ (hmem u),center_value,scoreAt]
  rw [hv]
  exact LocalPopulationSmoothing.ball_smooth_gradient_lipschitz_function hL hs x

lemma empirical_alignment {g : Pair d → Ω → Bool} (hg : Measurable (Function.uncurry g))
    (R : References d) {n : ℕ} (hn : 0 < n) {v : Point d}
    (hmean : (∫ z, PreferenceProbeSampling.sample g ((0:Point d),1/4,R) z ∂(drawLaw d : Measure _).prod ν) = v)
    {t : ℝ} (ht : 0 < t) (h1 : t ≤ ‖v‖/4) (h2 : t*(64*d/Real.sqrt n) ≤ ‖v‖^2/4)
    (h3 : 64*Real.sqrt d ≤ Real.sqrt n*‖v‖) :
    let W := PreferenceProbeSampling.sample g ((0:Point d),1/4,R)
    let M := (drawLaw d : Measure (ProbeDraw d)).prod ν
    (Measure.pi fun _ : Fin n => M).real {z | ⟪v,NormedSpace.normalize (∑ i, W (z i))⟫ < t} ≤ 1/16 := by
  intro W M
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hsn := Real.sqrt_pos.mpr hn'
  have hvn : 0 < ‖v‖ := by linarith only [ht,h1]
  let a := 64*(d:ℝ)/Real.sqrt n
  let b := ‖v‖^2/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hD (z) : ‖W z‖ ≤ 4*(d:ℝ) := by
    rw [PreferenceProbeSampling.norm_sample]
    change |(d:ℝ)/(1/4)| ≤ _
    rw [abs_of_pos (by positivity)]; linarith
  have hV := PreferenceProbeSampling.projection_second_moment ν g ((0:Point d),1/4,R) v
  change (∫ z, ⟪v,W z⟫^2 ∂M) = ((d:ℝ)/(1/4))^2 * (‖v‖^2/d) at hV
  have hV' : (∫ z, ⟪v,W z⟫^2 ∂M) ≤ 16*d*‖v‖^2 := by rw [hV]; field_simp; ring_nf; norm_num
  have H := PreferenceDirectionEstimate.average_direction ((PreferenceProbeSampling.measurable_sample hg).of_uncurry_left
    (x := ((0:Point d),1/4,R))) hmean hD hV' hn ha hb
  refine (measureReal_mono ?_).trans (H.trans ?_)
  · intro z hbad
    by_contra! hz
    let w := (1/(n:ℝ)) • ∑ i, W (z i)
    change ¬(a < ‖w-v‖ ∨ b < |⟪v,w⟫-‖v‖^2|) at hz
    push Not at hz
    have hzero := (abs_le.mp hz.2).1
    change -(‖v‖^2/2) ≤ ⟪v,w⟫-‖v‖^2 at hzero
    have hpr : ‖v‖^2/2 ≤ ⟪v,w⟫ := by linarith only [hzero]
    have h' := PreferenceDirectionEstimate.aligned_normalize (norm_ne_zero_iff.mp hvn.ne') ht.le hz.1 hpr h1 h2
    rw [show NormedSpace.normalize w = NormedSpace.normalize (∑ i, W (z i)) from
      NormedSpace.normalize_smul_of_pos (by positivity) _] at h'
    exact (not_lt_of_ge h') hbad
  · have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 64*Real.sqrt d) h3 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hn'.le] at hsq
    have h₁ : 4*(4*(d:ℝ))^2/(n*a^2) ≤ 1/64 := by
      dsimp [a]; rw [div_pow,Real.sq_sqrt hn'.le]; field_simp; ring_nf; norm_num
    have h₂ : 16*(d:ℝ)*‖v‖^2/(n*b^2) ≤ 1/64 := by
      apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)*b^2)).mpr
      dsimp [b]
      nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖v‖)]
    linarith only [h₁,h₂]

lemma growth_scales {p : Params} (hc : 0 < p.c) (hC : p.c ≤ p.C) (hk : 0 < p.k)
    {h ε Δ u B N v : ℝ} (hε : 0 < ε) (hu : 0 < u) (huh : u ≤ h)
    (hinit : firstHeight p.d ε ≤ h) (hΔ : ε/8 < Δ) (hfar : 8*forecast p*h < Δ)
    (hB : 0 ≤ B) (hr : p.c*h^p.k ≤ 4*p.C*B)
    (hN : 0 < N) (hbatch : (2:ℝ)^(p.k+1+20)*(1+p.C/p.c)*forecast p*p.d/(p.c*ε^2*u^(p.k-1)) ≤ N)
    (hv : PreferenceLocalObjective.slope p B*(Δ-forecast p*h) ≤ v) :
    let m := PreferenceLocalObjective.slope p B
    let t := m*(forecast p+7)*h
    0 < t ∧ t ≤ v/4 ∧ t*(64*p.d/N) ≤ v^2/4 ∧ 64*Real.sqrt p.d ≤ N*v := by
  intro m t
  let K := 1+p.C/p.c
  let F := forecast p
  have hK : 1 ≤ K := by dsimp [K]; linarith only [div_nonneg (hc.le.trans hC) hc.le]
  have hK0 := zero_lt_one.trans_le hK
  have h1 := one_le_pow₀ (by norm_num : (1:ℝ)≤65536) (n := p.k)
  have hq : 1 ≤ ((p.k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.k)
  have hF : 128 ≤ F := by
    change 128 ≤ (65536:ℝ)^(p.k+1)*((p.k+1:ℕ):ℝ)*K^2
    rw [pow_succ]
    nlinarith only [mul_le_mul h1 (one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ hK (n := 2))) (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(65536:ℝ)^p.k)]
  have hFp : 0 < F := by linarith
  have hh := hu.trans_le huh
  have hD : 0 < Δ := (by positivity : 0 < ε/8).trans hΔ
  have hBp : 0 < B := by
    by_contra! he
    have hb := le_antisymm he hB
    rw [hb,mul_zero] at hr
    exact (not_le_of_gt (mul_pos hc (pow_pos hh _))) hr
  have hm : 0 < m := mul_pos (div_pos hc (by positivity)) hBp
  have hd : (0:ℝ) < p.d := Nat.cast_pos.mpr (NeZero.pos p.d)
  have hsqrt := Real.sqrt_pos.mpr hd
  let D := 16*2^p.k*K
  have hden : 0 < D := by dsimp [D]; positivity
  have hweight : p.c*h^p.k ≤ m*D := by
    have H := PreferenceReferenceDrift.width_scale hc hB hr
    refine (mul_le_mul_of_nonneg_left H hc.le).trans_eq ?_
    dsimp [m,PreferenceLocalObjective.slope,D,K]
    field_simp
    ring
  have hhpow : u^(p.k-1)*h ≤ h^p.k := by
    have hw := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le huh (p.k-1)) hh.le
    rwa [← pow_succ, Nat.sub_add_cancel hk] at hw
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhpow hc.le |>.trans hweight)
    (mul_nonneg hN.le (sq_nonneg ε))
  have hbatch' := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < p.c*ε^2*u^(p.k-1))).mp hbatch) hh.le
  have hpow : (2:ℝ)^(p.k+1+20) = 2097152*2^p.k := by rw [pow_add, pow_succ]; ring
  rw [hpow] at hbatch'
  have hmain : 131072*F*p.d*h ≤ N*m*ε^2 := by
    apply le_of_mul_le_mul_right _ hden
    change _*(16*2^p.k*K) ≤ _*(16*2^p.k*K)
    change _ ≤ N*ε^2*(m*(16*2^p.k*K)) at hmul
    change 2097152*2^p.k*K*F*p.d*h ≤ _ at hbatch'
    linarith only [hbatch',hmul]
  have hδsq : ε^2 ≤ 64*Δ^2 := by nlinarith only [pow_le_pow_left₀ hε.le (by linarith only [hΔ] : ε ≤ 8*Δ) 2]
  have hMd : 2048*F*p.d*h ≤ N*m*Δ^2 := by
    linarith only [hmain,mul_le_mul_of_nonneg_left hδsq (mul_nonneg hN.le hm.le)]
  have hv' : m*Δ/2 ≤ v := by
    change m*(Δ-F*h) ≤ v at hv
    change 8*F*h < Δ at hfar
    linarith only [hv,mul_le_mul_of_nonneg_left hfar.le hm.le,mul_nonneg hm.le (mul_nonneg hFp.le hh.le)]
  have ht : 0 < t := by change 0 < m*(F+7)*h; positivity
  refine ⟨ht,?_,?_,?_⟩
  · change m*(F+7)*h ≤ v/4
    change 8*F*h < Δ at hfar
    change m*(Δ-F*h) ≤ v at hv
    nlinarith only [hv,mul_le_mul_of_nonneg_left hfar.le hm.le,
      mul_le_mul_of_nonneg_right hF (mul_nonneg hm.le hh.le),mul_nonneg hm.le hh.le]
  · have hv2 := pow_le_pow_left₀ (by positivity : 0 ≤ m*Δ/2) hv' 2
    rw [← mul_div_assoc,div_le_iff₀ hN]
    dsimp only [t]
    change m*(F+7)*h*(64*(p.d:ℝ)) ≤ v^2/4*N
    nlinarith only [mul_le_mul_of_nonneg_left hMd hm.le,mul_le_mul_of_nonneg_right hv2 hN.le,
      mul_le_mul_of_nonneg_right (show (7:ℝ) ≤ F by linarith) (show 0 ≤ m*h*(p.d:ℝ) by positivity)]
  · have hεh := (div_le_iff₀ (by positivity : 0 < 8192*Real.sqrt p.d)).mp hinit
    have hsmall : 16*F*Real.sqrt p.d*ε ≤ 131072*F*p.d*h := by
      have hx := mul_le_mul_of_nonneg_left hεh (show 0 ≤ 16*F*Real.sqrt p.d by positivity)
      nlinarith only [hx,show F*h*(Real.sqrt p.d)^2 = F*h*p.d by rw [Real.sq_sqrt hd.le]]
    have hmid : 16*F*Real.sqrt p.d ≤ N*m*ε := by
      apply le_of_mul_le_mul_right _ hε
      nlinarith only [hsmall,hmain]
    nlinarith only [hmid,mul_le_mul_of_nonneg_left (show ε ≤ 8*Δ by linarith) (mul_nonneg hN.le hm.le),
      mul_le_mul_of_nonneg_left hv' hN.le,mul_le_mul_of_nonneg_right hF hsqrt.le,hsqrt.le]


noncomputable def directionPoint {n : ℕ} (g : Pair d → Ω → Bool) (R : References d)
    (z : Fin n → ProbeDraw d × Ω) : Ball d :=
  retract (NormedSpace.normalize (∑ i, PreferenceProbeSampling.sample g ((0:Point d),1/4,R) (z i)))

omit [NeZero d] in
lemma directionPoint_measurable {n : ℕ} (hg : Measurable (Function.uncurry g)) (R : References d) :
    Measurable (directionPoint (n := n) g R) := by
  apply DuelingReferenceSampling.measurable_retract.comp
  unfold NormedSpace.normalize
  have hm : Measurable (fun z : Fin n → ProbeDraw d × Ω =>
    ∑ i, PreferenceProbeSampling.sample g ((0:Point d),1/4,R) (z i)) := Finset.measurable_sum _
      (fun i _ => ((PreferenceProbeSampling.measurable_sample hg).of_uncurry_left).comp (measurable_pi_apply i))
  exact hm.norm.inv.smul hm

lemma direction_success {p : Params} {G : NNReal} {f : Point p.d → ℝ} {ψ : ℝ → ℝ}
    (hψ : Transfer p ψ) (hf : Objective p G f) {g : Pair p.d → Ω → Bool} (hg : Measurable (Function.uncurry g))
    (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val-f x.2.val)) (R : References p.d)
    (hc : 0 < p.c) (hC : p.c ≤ p.C) (hk : 0 < p.k) {h ε u : ℝ} (hε : 0 < ε) (hu : 0 < u)
    (huh : u ≤ h) (hinit : firstHeight p.d ε ≤ h) (xstar : Ball p.d)
    (hΔ : ε/8 < f 0-f xstar) (hfar : 8*forecast p*h < f 0-f xstar)
    (hr : p.c*h^p.k ≤ 4*p.C*width p f R)
    (hmom : (∫ z : Direction p.d, positive f z^(p.k+1) ∂(ZerothOrder.sphereLaw (Point p.d) : Measure _)) ≤ 2*(6*h)^(p.k+1))
    {n : ℕ} (hn : 0 < n)
    (hcount : ((2:ℝ)^(p.k+1+20)*(1+p.C/p.c)*forecast p*p.d/(p.c*ε^2*u^(p.k-1)))^2 ≤ n) :
    (Measure.pi fun _ : Fin n => (drawLaw p.d : Measure _).prod ν).real
      {z | f (directionPoint g R z)-f 0 ≤ 6*h} ≤ 1/16 := by
  obtain ⟨F,⟨L,hL⟩,heq⟩ := score_extension hf hψ hc.le (hc.le.trans hC) R
  let M := PreferenceProbeSampling.model ν hg
  let v := ∫ z, PreferenceProbeSampling.sample g ((0:Point p.d),1/4,R) z ∂(drawLaw p.d : Measure _).prod ν
  have hv := probe_gradient hg hmean R hL heq 0 (by norm_num : 0<(1/4:ℝ)) (fun z => by
    rw [zero_add,Ball,mem_closedBall_zero_iff,norm_smul,mem_sphere_zero_iff_norm.mp z.property]; norm_num)
  change HasGradientAt (ZerothOrder.ballSmooth F (1/4)) v 0 at hv
  let m := PreferenceLocalObjective.slope p (width p f R)
  let Δ := f 0-f xstar
  let t := m*(forecast p+7)*h
  have hh := hu.trans_le huh
  have hupper (w : Ball p.d) (hlo : f w-f 0 ≤ 6*h) := PreferenceReferenceDrift.forecast_drift
    hψ hf hc hC R hh hr hmom hL.continuous heq hv w hlo
  have hg0 : m*(Δ-forecast p*h) ≤ ‖v‖ := by
    have h := hupper xstar (by nlinarith only [hΔ,hh,hε])
    have ha := (neg_le_abs ⟪v,xstar.val⟫).trans ((abs_real_inner_le_norm v xstar.val).trans
      (mul_le_mul_of_nonneg_left (DuelingReferenceDrift.norm_ball xstar.property) (norm_nonneg v)))
    change ⟪v,xstar.val⟫ ≤ m*(_+_) at h
    dsimp only [Δ]
    linarith only [h,ha]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hN := Real.le_sqrt_of_sq_le hcount
  obtain ⟨ht,h1,h2,h3⟩ := growth_scales hc hC hk hε hu huh hinit hΔ hfar (width_nonneg R) hr
    (Real.sqrt_pos.mpr hn') hN hg0
  have htail := empirical_alignment (ν := ν) hg R hn (v := v) rfl ht h1 h2 h3
  refine (measureReal_mono ?_).trans htail
  intro z hz
  let w := directionPoint g R z
  have hp := hupper w hz
  let V := ∑ i, PreferenceProbeSampling.sample g ((0:Point p.d),1/4,R) (z i)
  have hw : (w : Point p.d) = NormedSpace.normalize V := by
    apply DuelingReferenceDrift.retract_eq
    apply DuelingReferenceDrift.mem_ball
    change ‖NormedSpace.normalize V‖ ≤ 1
    by_cases H : V = 0
    · simp [H]
    · rw [NormedSpace.norm_normalize H]
  have hm : 0 < m := by
    by_contra! H
    have ha := mul_nonpos_of_nonpos_of_nonneg H
      (show 0 ≤ forecast p+7 by linarith only [PreferenceReferenceDrift.forecast_one hc hC])
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ha hh.le)) ht
  change ⟪v,NormedSpace.normalize V⟫ < m*(forecast p+7)*h
  rw [← hw]
  change ⟪v,w.val⟫ ≤ m*(f w-f 0+forecast p*h) at hp
  change f w-f 0 ≤ 6*h at hz
  nlinarith only [hp,mul_le_mul_of_nonneg_left hz hm.le,mul_pos hm hh]

lemma test_errors {p : Params} {g : Pair p.d → Ω → Bool} {ψ : ℝ → ℝ} (hψ : Transfer p ψ)
    (hg : Measurable (Function.uncurry g)) {f : Ball p.d → ℝ} (hf : Measurable f)
    (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1-f x.2))
    (hwin : ∀ x, f x-f (center p.d) ∈ Icc (-p.r) p.r)
    (hc : 0 < p.c) (hr : 0 ≤ p.r) {h u : ℝ} (hu : 0 < u) (huh : u ≤ h)
    {N n : ℕ} (hn : 0 < n) (hsize : 256/(p.c*(2*u)^(p.k+1))^2 ≤ n)
    (s : RangeState p.d) (hs : s.1 = h) :
    let Z := candidateModel (ν := ν) hg N n p.c (p.k+1)
    let J := Measure.pi fun _ : Fin N => (drawLaw p.d : Measure _).prod ν
    (Z.law : Measure Z.Draw).real {z | (Z.val s z).2 = true ∧ ¬useful p f (2*h) (Z.val s z).1} ≤ 1/32 ∧
    (J.real {z | f (directionPoint g s.2.1 z)-f (center p.d) ≤ 6*h} ≤ 1/16 →
      7/8 ≤ (Z.law : Measure Z.Draw).real {z | (Z.val s z).2 = true}) := by
  intro Z J
  let L := Measure.pi fun _ : Fin n => ν
  let A := {z : Z.Draw | (Z.val s z).2 = true}
  let B := {z : Z.Draw | (Z.val s z).2 = true ∧ ¬useful p f (2*h) (Z.val s z).1}
  let C := {z : Fin N → ProbeDraw p.d × Ω | f (directionPoint g s.2.1 z)-f (center p.d) ≤ 6*h}
  have hx := Z.measurable.of_uncurry_left (x := s)
  have ha : MeasurableSet A := measurableSet_eq_fun (measurable_snd.comp hx) measurable_const
  have hb : MeasurableSet B := ha.inter (((useful_measurable hf _).preimage (measurable_fst.comp hx)).compl)
  have hcm : MeasurableSet C := measurableSet_le ((hf.comp (directionPoint_measurable hg _)).sub_const _) measurable_const
  have hh := hu.trans_le huh
  have hv := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤2) hu.le)
    (mul_le_mul_of_nonneg_left huh (by norm_num : (0:ℝ)≤2)) (p.k+1)
  have hgain := pow_le_pow_left₀ (by positivity : 0 ≤ p.c*(2*u)^(p.k+1)) (mul_le_mul_of_nonneg_left hv hc.le) 2
  have he : 2*Real.exp (-(n:ℝ)*(p.c*(2*h)^(p.k+1)/4)^2/2) ≤ 1/32 := by
    have h' := (div_le_iff₀ (by positivity : 0 < (p.c*(2*u)^(p.k+1))^2)).mp hsize
    have hx' : -(n:ℝ)*(p.c*(2*h)^(p.k+1)/4)^2/2 ≤ -8 := by
      nlinarith only [h',mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg n)]
    have hex : 64 ≤ Real.exp 8 := by
      rw [show (8:ℝ) = 2+2+(2+2) by norm_num,Real.exp_add,Real.exp_add]
      nlinarith only [Real.add_one_le_exp 2, pow_le_pow_left₀ (by norm_num : 0≤(3:ℝ)) (by linarith only [Real.add_one_le_exp 2] : 3≤Real.exp 2) 4]
    have hlow := Real.exp_le_exp.mpr hx'
    rw [Real.exp_neg] at hlow
    have hinv := inv_anti₀ (by norm_num : (0:ℝ)<64) hex
    linarith only [hlow,hinv]
  have hsingle (x : Ball p.d) := single_test (ν := ν) hψ hg hmean hwin (by positivity : 0 < 2*h) hc hr hn x
  constructor
  · refine HeavyTailedSospDetection.product_event_upper J L hb (fun z => ?_)
    refine (measureReal_mono ?_).trans ((hsingle (directionPoint g s.2.1 z)).trans he)
    intro w hw
    change (decide (2*p.c*(2*s.1)^(p.k+1) ≤ meanBit g (directionPoint g s.2.1 z,center p.d) w) = true ∧ _) at hw
    exact Or.inl ⟨by simpa only [hs,decide_eq_true_eq] using hw.1,hw.2⟩
  · intro hrare
    have hc' := two_stage_bad J L hcm ha.compl (by norm_num : (0:ℝ) ≤ 1/32) (fun z hz => by
      refine (measureReal_mono ?_).trans ((hsingle (directionPoint g s.2.1 z)).trans he)
      intro w hw
      change ¬decide (2*p.c*(2*s.1)^(p.k+1) ≤ meanBit g (directionPoint g s.2.1 z,center p.d) w) = true at hw
      change ¬ f (directionPoint g s.2.1 z)-f (center p.d) ≤ 6*h at hz
      apply Or.inr
      refine ⟨by linarith only [lt_of_not_ge hz],?_⟩
      simpa only [decide_eq_true_eq,hs,not_le] using hw)
    have hcomp := measureReal_add_measureReal_compl (μ := (Z.law : Measure Z.Draw)) ha
    rw [probReal_univ] at hcomp
    change (Z.law : Measure Z.Draw).real Aᶜ ≤ J.real C+1/32 at hc'
    linarith only [hc',hcomp,hrare]


end

end LongTails.Proofs.PreferenceGrowth
