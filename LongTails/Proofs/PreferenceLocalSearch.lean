import LongTails.Proofs.PreferenceAdaptiveRange
import LongTails.Proofs.PreferenceDescentExecution

open MeasureTheory OracleTemplate Set Metric
open LongTails.Setups.StronglyConvexDueling (Point Ball score)
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Proofs.PreferenceSampling LongTails.Proofs.PreferenceScreening LongTails.Proofs.PreferenceSurvey
open LongTails.Proofs.PreferenceGrowth LongTails.Proofs.PreferenceAdaptiveRange LongTails.Proofs.PreferenceProjectedSearch
open LongTails.Proofs.PreferenceLocalObjective LongTails.Proofs.PreferenceReferenceDrift

namespace LongTails.Proofs.PreferenceLocalSearch

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {p : Params} {G : NNReal} {f : Point p.d → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Pair p.d → Ω → Bool}

noncomputable def rangeModel (hg : Measurable (Function.uncurry g)) (G ε δ : ℝ) :
    Model ν g ((scan p G ε δ).combine (grow p ε δ) (fun _ s => s) (fun _ _ s => s)) :=
  (scanModel hg G ε δ).combine (growthModel hg ε δ) _ measurable_snd _ measurable_snd

noncomputable def candidateModel (hg : Measurable (Function.uncurry g)) (G ε δ : ℝ) :
    Model ν g (((scan p G ε δ).combine (grow p ε δ) (fun _ s => s) (fun _ _ s => s)).combine
      (post p ε δ) (fun _ s => s) (fun _ _ x => x)) :=
  (rangeModel hg G ε δ).combine (postModel ν hg _ _ _ _) _ measurable_snd _ measurable_snd

noncomputable def localModel (hg : Measurable (Function.uncurry g)) (G ε δ : ℝ) :
    Model ν g (localSearch p G ε δ) :=
  (candidateModel hg G ε δ).combine (scoreModel hg _) _ (measurable_snd.prodMk measurable_const) _
    (Measurable.ite (measurableSet_lt measurable_snd measurable_const) (measurable_snd.comp measurable_fst) measurable_const)

lemma post_scales (hc : 0 < p.c) (hC : p.c ≤ p.C) (hk : 0 < p.k)
    {h B ε L : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (hε : 0 < ε) (hL : 1 ≤ L)
    (hr : p.c*h^p.k ≤ 4*p.C*B) (hcut : ε/(8*forecast p) < h) {n : ℕ}
    (hcount : ((2:ℝ)^(p.k+1+20)*(1+p.C/p.c)*shrink p*(8*forecast p)^(p.k-1)*p.d/(p.c*ε^(p.k+1)))^2*L ≤ n) :
    let s := min (1/4) (ε/(shrink p*h))
    0 < n ∧ 0 < s ∧ s ≤ 1/4 ∧ s*(shrink p*h) ≤ ε ∧ 0 < PreferenceLocalObjective.slope p B ∧
      32*((p.d:ℝ)/s)*Real.sqrt L ≤ Real.sqrt n*PreferenceLocalObjective.slope p B*ε := by
  intro s
  let F := forecast p
  let K := 1+p.C/p.c
  let S := shrink p
  let m := PreferenceLocalObjective.slope p B
  have hF : 1 ≤ F := forecast_one hc hC
  have hFp := zero_lt_one.trans_le hF
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [div_nonneg (hc.le.trans hC) hc.le]
  have hKp := zero_lt_one.trans_le hK
  have hd : (0:ℝ) < p.d := Nat.cast_pos.mpr (NeZero.pos p.d)
  have hq : (1:ℝ) ≤ (p.k+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.k)
  have hS : 32*F ≤ S := by
    have h1 : 512*F ≤ (512*F)^(p.k+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 512*F) (show 1≤p.k+1 by omega)
    have h2 := one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ hK (n := 2))
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (512*F)^(p.k+1) by positivity)
    change 32*F ≤ 256*(512*F)^(p.k+1)*((p.k+1:ℕ):ℝ)*K^2
    linarith only [h1,h3,hFp]
  have hSp : 0 < S := (by positivity : 0 < 32*F).trans_le hS
  have hcut' : ε < h*(8*F) := (div_lt_iff₀ (by positivity : 0<8*F)).mp hcut
  have hs' : ε/(S*h) ≤ 1/4 := (div_le_iff₀ (mul_pos hSp hh)).mpr (by nlinarith only [hcut',mul_le_mul_of_nonneg_right hS hh.le])
  have hse : s = ε/(S*h) := min_eq_right hs'
  have hsp : 0 < s := hse ▸ div_pos hε (mul_pos hSp hh)
  have hBp : 0 < B := by
    by_contra! H
    have he := le_antisymm H hB
    rw [he,mul_zero] at hr
    exact (not_le_of_gt (mul_pos hc (pow_pos hh _))) hr
  have hm : 0 < m := mul_pos (div_pos hc (by positivity)) hBp
  let A := (2:ℝ)^(p.k+1+20)*K*S*(8*F)^(p.k-1)*p.d
  have hA : 0 < A := by dsimp only [A]; positivity
  have hLp := zero_lt_one.trans_le hL
  have hsl := Real.sqrt_pos.mpr hLp
  have hden := mul_pos hc (pow_pos hε (p.k+1))
  change (A/(p.c*ε^(p.k+1)))^2*L ≤ n at hcount
  have hn : 0 < (n:ℝ) := (mul_pos (sq_pos_of_pos (div_pos hA hden)) hLp).trans_le hcount
  refine ⟨Nat.cast_pos.mp hn,hsp,hse ▸ hs',?_,hm,?_⟩
  · rw [hse]; exact (div_mul_cancel₀ _ (mul_pos hSp hh).ne').le
  · have hroot : A*Real.sqrt L ≤ Real.sqrt n*(p.c*ε^(p.k+1)) := by
      apply (div_le_iff₀ hden).mp
      apply Real.le_sqrt_of_sq_le
      rw [show A*Real.sqrt L/(p.c*ε^(p.k+1)) = (A/(p.c*ε^(p.k+1)))*Real.sqrt L by ring,mul_pow,Real.sq_sqrt hLp.le]
      exact hcount
    have hhpow := pow_le_pow_left₀ hε.le hcut'.le (p.k-1)
    rw [mul_pow] at hhpow
    have he : ε^(p.k+1) = ε^2 * ε^(p.k-1) := by rw [← pow_add]; congr 1; omega
    have hh' : ε^(p.k+1)*h ≤ ε^2 * h^p.k * (8*F)^(p.k-1) := by
      have h' := mul_le_mul_of_nonneg_right hhpow (mul_nonneg (sq_nonneg ε) hh.le)
      have heh : h^p.k = h^(p.k-1)*h := by rw [← pow_succ,Nat.sub_add_cancel hk]
      rw [he,heh]
      linarith only [h']
    have hw := width_scale hc hB hr
    have hwt : p.c*h^p.k ≤ m*(16*2^p.k*K) := by
      refine (mul_le_mul_of_nonneg_left hw hc.le).trans_eq ?_
      dsimp [m,PreferenceLocalObjective.slope,K]
      field_simp; ring
    have h1 := mul_le_mul_of_nonneg_right hroot hh.le
    have h2 := mul_le_mul_of_nonneg_left hh' (mul_nonneg (Real.sqrt_nonneg (n:ℝ)) hc.le)
    have h3 := mul_le_mul_of_nonneg_right hwt (show 0 ≤ Real.sqrt n*ε^2*(8*F)^(p.k-1) by positivity)
    have he2 : (2:ℝ)^(p.k+1+20)=2097152*2^p.k := by rw [pow_add,pow_succ]; ring
    dsimp only [A] at h1
    rw [he2] at h1
    change 32*(p.d/s)*Real.sqrt L ≤ Real.sqrt n*m*ε
    rw [hse,div_div_eq_mul_div]
    rw [show 32*(p.d*(S*h)/ε)*Real.sqrt L = (32*p.d*S*h*Real.sqrt L)/ε by ring,div_le_iff₀ hε]
    have hcommon : 0 < (2:ℝ)^p.k*K*(8*F)^(p.k-1) := by positivity
    apply le_of_mul_le_mul_right _ hcommon
    nlinarith only [h1,h2,h3,show 0 ≤ (2:ℝ)^p.k*K*(8*F)^(p.k-1)*S*p.d*Real.sqrt L*h by positivity]

noncomputable def acceptable (p : Params) (f : Point p.d → ℝ) (xstar : Ball p.d) (ε : ℝ) : Set (Ball p.d) :=
  {x | min (f x-f xstar) (f 0-f xstar) ≤ ε/2 ∨ (x = center p.d ∧ f 0-f xstar ≤ ε)}

lemma acceptable_measurable (hf : Continuous f) (xstar : Ball p.d) (ε : ℝ) : MeasurableSet (acceptable p f xstar ε) := by
  apply MeasurableSet.union
  · exact measurableSet_le (((hf.measurable.comp measurable_subtype_coe).sub_const _).min measurable_const) measurable_const
  · exact (measurableSet_eq_fun measurable_id measurable_const).inter (MeasurableSet.const _ )

lemma final_choice {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hc : 0 < p.c) (hr : 0 ≤ p.r)
    {ε : ℝ} (hε : 0 < ε) (xstar x : Ball p.d) (ha : x ∈ acceptable p f xstar ε)
    (hwin : f x-f 0 ∈ Icc (-p.r) p.r) {z : ℝ} (hz : |z-ψ (f x-f 0)| ≤ p.c*(ε/4)^(p.k+1)/2) :
    f (if z < 0 then x else center p.d).val-f xstar ≤ ε := by
  let b := ε/4
  let e := p.c*b^(p.k+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have he : 0 < e := mul_pos hc (pow_pos hb _)
  have h0 : (0:ℝ) ∈ Icc (-p.r) p.r := ⟨neg_nonpos.mpr hr,hr⟩
  let t := f x-f 0
  have hp (h : b ≤ t) : e ≤ ψ t := by
    have ht := hb.le.trans h
    have hs := (hψ.increments 0 h0 t ⟨ht,hwin.2⟩).1
    rw [hψ.tied] at hs
    simp only [signedPower,abs_of_nonneg ht,zero_mul,sub_zero] at hs
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h (p.k+1)) hc.le).trans ?_
    simpa only [pow_succ,mul_comm t] using hs
  have hn (h : b ≤ -t) : ψ t ≤ -e := by
    have ht : t ≤ 0 := by linarith
    have hs := (hψ.increments t hwin 0 ⟨ht,hr⟩).1
    rw [hψ.tied] at hs
    simp only [signedPower,zero_mul,zero_sub,abs_of_nonpos ht] at hs
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h (p.k+1)) hc.le
    rw [pow_succ (-t)] at hh
    dsimp only [e]; linarith only [hs,hh]
  change |z-ψ t| ≤ e/2 at hz
  rcases ha with ha | ⟨rfl,ha⟩
  · by_cases H : z < 0
    · rw [ite_eq_left H]
      by_contra! hbad
      have hbase := (min_le_iff.mp ha).resolve_left (by linarith only [hbad,hε])
      have h := hp (by dsimp [b,t]; linarith only [hbad,hbase,hε])
      linarith only [h,H,(abs_le.mp hz).1,he]
    · rw [ite_eq_right H,center_value]
      by_contra! hbad
      have hx := (min_le_iff.mp ha).resolve_right (by linarith only [hbad,hε])
      have h := hn (by dsimp [b,t]; linarith only [hbad,hx,hε])
      linarith only [h,le_of_not_gt H,(abs_le.mp hz).2,he]
  · simpa only [ite_self,center_value] using ha

lemma post_success {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hf : Objective p G f)
    (hg : Measurable (Function.uncurry g)) (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val-f x.2.val))
    (hk : 0 < p.k) (hc : 0 < p.c) (hC : p.c ≤ p.C) (xstar : Ball p.d) (hmin : IsMinOn f (Ball p.d) xstar.val)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ ≤ 1) (s : RangeState p.d)
    (hh : 0 < s.1) (hr : rich p (fun x => f x.val) s.1 s.2.1)
    (hmom : moment p f ≤ 2*(6*s.1)^(p.k+1)) (hgap : f 0-f xstar ≤ 8*forecast p*s.1) :
    let q := p.k+1
    let A := (2:ℝ)^(q+20)*(1+p.C/p.c)*shrink p*(8*forecast p)^(p.k-1)
    let n := ⌈(A*p.d/(p.c*ε^q))^2*Real.log (16/δ)⌉₊
    let H := postModel (d := p.d) ν hg n ε (8*forecast p) (shrink p)
    (H.law : Measure H.Draw).real {z | H.val s z ∉ acceptable p f xstar ε} ≤ δ/16 := by
  intro q A n H
  have hF := zero_lt_one.trans_le (forecast_one hc hC)
  have hcutoff : 0 < 8*forecast p := by positivity
  by_cases hcut : s.1 ≤ ε/(8*forecast p)
  · have ha : center p.d ∈ acceptable p f xstar ε := Or.inr ⟨rfl,by
        linarith only [hgap,(le_div_iff₀ hcutoff).mp hcut]⟩
    have he : {z : H.Draw | H.val s z ∉ acceptable p f xstar ε} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      apply hz
      change (if s.1 ≤ ε/(8*forecast p) then center p.d else _) ∈ _
      rwa [ite_eq_left hcut]
    rw [he,measureReal_empty]; positivity
  · let L := Real.log (16/δ)
    let r := min (1/4) (ε/(shrink p*s.1))
    let B := width p f s.2.1
    let m := PreferenceLocalObjective.slope p B
    have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by positivity)).mpr ((le_div_iff₀ hδ).mpr (by
      linarith only [Real.exp_one_lt_three,mul_le_mul_of_nonneg_left hδ' (Real.exp_pos 1).le]))
    have hw : p.c*s.1^p.k ≤ 4*p.C*B := by simpa only [B,rich,width,center_value] using hr
    obtain ⟨hn,hrp,hr',hsize,hm,hscale⟩ := post_scales hc hC hk hh (width_nonneg s.2.1) hε hL hw (lt_of_not_ge hcut)
      (n := n) (Nat.le_ceil _)
    obtain ⟨F,⟨M,hM⟩,heq⟩ := score_extension hf hψ hc.le (hc.le.trans hC) s.2.1
    have hrow (w : Ball p.d) := effective_post_drift hψ hf hc hC s.2.1 hh hε.le hw hrp.le hr' hsize hmom
      xstar hmin hgap hM.continuous heq w (probe_gradient hg hmean s.2.1 hM heq ((1-2*r) • w.val) hrp (fun u => by
        apply DuelingReferenceDrift.mem_ball
        have hα : 0 ≤ 1-2*r := by change r ≤ 1/4 at hr'; linarith
        have h := norm_add_le ((1-2*r) • w.val) (r • (u:Point p.d))
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hα,abs_of_pos hrp,
          mem_sphere_zero_iff_norm.mp u.property] at h
        linarith only [h,mul_le_mul_of_nonneg_left (DuelingReferenceDrift.norm_ball w.property) hα,hrp]))
    have ht := PreferenceDescentExecution.averaged_descent hg hrp hr' s.2.1 hn hf.lipschitz.continuous hf.convex xstar hm hε hL hscale hrow
    rw [show Real.exp (-L) = δ/16 by dsimp only [L]; rw [Real.exp_neg,Real.exp_log (by positivity),inv_div]] at ht
    refine (measureReal_mono ?_).trans ht
    intro z hz
    by_contra! ha
    apply hz
    change (if s.1 ≤ ε/(8*forecast p) then center p.d else _) ∈ _
    rw [ite_eq_right hcut]
    exact Or.inl ((min_le_left _ _).trans (le_of_not_gt ha))


lemma range_success {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hf : Objective p G f)
    (hg : Measurable (Function.uncurry g)) (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val-f x.2.val))
    (hk : 0 < p.k) (hc : 0 < p.c) (hC : p.c ≤ p.C) (hr : 0 ≤ p.r) (xstar : Ball p.d)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hfar : ε/8 < f 0-f xstar) :
    let H := rangeModel (ν := ν) hg G ε δ
    let J := Nat.clog 2 ⌈128*Real.sqrt p.d⌉₊ + 1
    (H.law : Measure H.Draw).real {z | H.val () z ∉ validRange p f ε (f 0-f xstar) J} ≤ δ/8 := by
  intro H J
  let A := scanModel (ν := ν) hg G ε δ
  let B := growthModel (ν := ν) hg ε δ
  let n := Nat.clog 2 ⌈(G:ℝ)/firstHeight p.d ε⌉₊ + 1
  let S := scanned p (fun x => f x.val) ε n
  let T := validRange p f ε (f 0-f xstar)
  have hfm : Measurable (fun x : Ball p.d => f x.val) := hf.lipschitz.continuous.measurable.comp measurable_subtype_coe
  have hmS : MeasurableSet S := scanned_measurable hfm ε n
  have hmT := validRange_measurable (p := p) hf.lipschitz.continuous ε (f 0-f xstar)
  have hmA := A.measurable.of_uncurry_left (x := ())
  have hscan := scan_safe (ν := ν) hψ hg hfm hmean (fun x => abs_le.mp ((ball_range hf x (center p.d)).trans hf.window))
    (G := (G:ℝ)) hε hδ hδ' hc hC hr
  have h := two_stage_bad (A.law : Measure A.Draw) (B.law : Measure B.Draw)
    (hmS.compl.preimage hmA)
    ((hmT J).compl.preimage (B.measurable.comp ((hmA.comp measurable_fst).prodMk measurable_snd)))
    (by positivity : 0 ≤ δ/16) (fun z hz => by
      have hinit := scan_initial hf hε hk xstar hfar (not_not.mp hz)
      exact (iterate_safe (fun i => growStageModel (ν := ν) hg ε δ i) T hmT
        (fun i => δ/(16*((i:ℝ)+1)*(i+2))) (fun _ => by positivity) J (A.val () z) hinit
        (fun i _ y hy => grow_safe_step hψ hf hg hmean hk hc hC hr xstar hε hδ hδ' hfar i y hy)).trans (failure_sum hδ.le J))
  change (H.law : Measure H.Draw).real {z | H.val () z ∉ T J} ≤ (A.law : Measure A.Draw).real {z | A.val () z ∉ S}+δ/16 at h
  change (A.law : Measure A.Draw).real {z | A.val () z ∉ S} ≤ δ/16 at hscan
  linarith only [h,hscan]

lemma local_success {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hf : Objective p G f)
    (hg : Measurable (Function.uncurry g)) (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val-f x.2.val))
    (hk : 0 < p.k) (hc : 0 < p.c) (hC : p.c ≤ p.C) (hr : 0 ≤ p.r)
    (xstar : Ball p.d) (hmin : IsMinOn f (Ball p.d) xstar.val)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    let H := localModel (ν := ν) hg G ε δ
    (H.law : Measure H.Draw).real {z | ε < f (H.val () z)-f xstar} ≤ δ := by
  intro H
  let Δ := f 0-f xstar
  let J := Nat.clog 2 ⌈128*Real.sqrt p.d⌉₊ + 1
  let R := rangeModel (ν := ν) hg G ε δ
  let q := p.k+1
  let A := (2:ℝ)^(q+20)*(1+p.C/p.c)*shrink p*(8*forecast p)^(p.k-1)
  let n := ⌈(A*p.d/(p.c*ε^q))^2*Real.log (16/δ)⌉₊
  let B := postModel (d := p.d) ν hg n ε (8*forecast p) (shrink p)
  let C := candidateModel (ν := ν) hg G ε δ
  let T := acceptable p f xstar ε
  have hT : MeasurableSet T := acceptable_measurable hf.lipschitz.continuous xstar ε
  have hmR := R.measurable.of_uncurry_left (x := ())
  have hpre : (C.law : Measure C.Draw).real {z | C.val () z ∉ T} ≤ δ/4 := by
    by_cases HΔ : ε/8 < Δ
    · have hs := range_success hψ hf hg hmean hk hc hC hr xstar hε hδ hδ' HΔ
      let V := validRange p f ε Δ J
      have hmv : MeasurableSet V := validRange_measurable hf.lipschitz.continuous ε Δ J
      have h := two_stage_bad (R.law : Measure R.Draw) (B.law : Measure B.Draw)
        (hmv.compl.preimage hmR)
        (hT.compl.preimage (B.measurable.comp ((hmR.comp measurable_fst).prodMk measurable_snd)))
        (by positivity : 0 ≤ δ/16) (fun z hz => by
          have hg' := growth_terminal (show 0 < Δ by linarith only [hε,HΔ]) hc hC (not_not.mp hz)
          exact post_success hψ hf hg hmean hk hc hC xstar hmin hε hδ hδ' (R.val () z) hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2)
      change (C.law : Measure C.Draw).real {z | C.val () z ∉ T} ≤ (R.law : Measure R.Draw).real {z | R.val () z ∉ V}+δ/16 at h
      change (R.law : Measure R.Draw).real {z | R.val () z ∉ V} ≤ δ/8 at hs
      linarith only [hs,h,hδ]
    · have he : {z : C.Draw | C.val () z ∉ T} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun z H =>
          H (Or.inl ((min_le_right _ _).trans (by linarith only [le_of_not_gt HΔ,hε] : Δ ≤ ε/2))))
      rw [he,measureReal_empty]; positivity
  let t := p.c*(ε/4)^q
  let N := ⌈128*Real.log (16/δ)/t^2⌉₊
  let M := scoreModel (ν := ν) hg N
  have ht : 0 < t := mul_pos hc (pow_pos (by positivity) _)
  have h16 : 1 < 16/δ := (lt_div_iff₀ hδ).mpr (by linarith)
  have hL := Real.log_pos h16
  have hN : 0 < N := Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) hL) (sq_pos_of_pos ht))
  have hc' := C.measurable.of_uncurry_left (x := ())
  have hbad : MeasurableSet {z : H.Draw | ε < f (H.val () z)-f xstar} :=
    measurableSet_lt measurable_const (((hf.lipschitz.continuous.measurable.comp measurable_subtype_coe).comp
      (H.measurable.of_uncurry_left (x := ()))).sub_const _)
  have he := two_stage_bad (C.law : Measure C.Draw) (M.law : Measure M.Draw) (hT.compl.preimage hc') hbad
    (by positivity : 0 ≤ δ/4) (fun z hz => by
      let x := C.val () z
      have hwin : f x-f 0 ∈ Icc (-p.r) p.r := by
        simpa only [mem_Icc,center_value] using (abs_le.mp ((ball_range hf x (center p.d)).trans hf.window))
      have hh := PreferenceScouting.meanBit_tail (ν := ν) g (x,center p.d) (hg.of_uncurry_left (x := (x,center p.d))) hN
        (by positivity : 0≤t/2)
      rw [hmean,center_value] at hh
      refine (measureReal_mono ?_).trans (hh.trans ?_)
      · intro ds hb
        by_contra! hno
        apply not_lt_of_ge (final_choice hψ hc hr hε xstar x (not_not.mp hz) hwin (le_of_not_gt hno)) hb
      · have hn' := (div_le_iff₀ (sq_pos_of_pos ht)).mp (Nat.le_ceil (128*Real.log (16/δ)/t^2))
        change 128*Real.log (16/δ) ≤ (N:ℝ)*t^2 at hn'
        have hneg : -(N:ℝ)*(t/2)^2/2 ≤ -Real.log (16/δ) := by nlinarith only [hn',hL]
        have hex := Real.exp_le_exp.mpr hneg
        rw [Real.exp_neg,Real.exp_log (by positivity),inv_div] at hex
        linarith only [hex,hδ])
  exact he.trans ((add_le_add hpre (le_refl (δ/4))).trans (by linarith only [hδ]))


end

end LongTails.Proofs.PreferenceLocalSearch
