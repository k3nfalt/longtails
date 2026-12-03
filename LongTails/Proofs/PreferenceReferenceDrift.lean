import LongTails.Proofs.PreferenceLocalDescent
import LongTails.Proofs.PreferenceScreening

open MeasureTheory Set Metric OracleTemplate
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Algorithms.DuelingReferenceDescent (Direction)
open LongTails.Proofs.PreferenceLocalObjective LongTails.Proofs.PreferenceRangeMoments

namespace LongTails.Proofs.PreferenceReferenceDrift

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {p : Params} {G : NNReal} {f : Point p.d → ℝ}
local notation "S" => Direction p.d
local notation "Q" => (ZerothOrder.sphereLaw (Point p.d) : Measure S)
local notation "P" => (Measure.prod (ZerothOrder.radialLaw p.d (NeZero.pos p.d) : Measure ℝ) Q)

lemma width_scale (hc : 0 < p.c) {B h : ℝ} (hB : 0 ≤ B)
    (hr : p.c*h^p.k ≤ 4*p.C*B) : h^p.k ≤ 4*(1+p.C/p.c)*B := by
  apply le_of_mul_le_mul_left _ hc
  have he : p.c*(4*(1+p.C/p.c)*B) = 4*p.c*B+4*p.C*B := by field_simp
  rw [he]
  linarith only [hr,mul_nonneg hc.le hB]

lemma weighted_bias (hc : 0 < p.c) (hC : p.c ≤ p.C) {B h D : ℝ}
    (hB : 0 ≤ B) (hh : 0 ≤ h) (hD : 1 ≤ D) (hr : p.c*h^p.k ≤ 4*p.C*B) :
    upperSlope p*(B*(2*D*h)+(D*h)^(p.k+1)) ≤
      PreferenceLocalObjective.slope p B*h*(6*(4*D)^(p.k+1)*(p.k+1:ℝ)*(1+p.C/p.c)^2) := by
  let K := 1+p.C/p.c
  let q := p.k+1
  have hC0 := hc.le.trans hC
  have hK : 1 ≤ K := by dsimp [K]; linarith only [div_nonneg hC0 hc.le]
  have hK0 := zero_le_one.trans hK
  have hD0 := zero_le_one.trans hD
  have hDQ := pow_le_pow_right₀ hD (show 1 ≤ q by dsimp [q]; omega)
  simp only [pow_one] at hDQ
  have h1 : 2*D ≤ 2*K*D^q := by nlinarith only [hDQ,mul_le_mul_of_nonneg_right hK (pow_nonneg hD0 q)]
  have hw := width_scale hc hB hr
  have hp : (D*h)^q ≤ D^q * (4*K*B*h) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by simpa [q,pow_succ] using mul_le_mul_of_nonneg_right hw hh) (pow_nonneg hD0 _)
  have hab : B*(2*D*h)+(D*h)^q ≤ 6*K*D^q*(B*h) := by
    nlinarith only [hp,mul_le_mul_of_nonneg_right h1 (mul_nonneg hB hh)]
  have hC' : p.C ≤ p.c*K := by dsimp [K]; field_simp; linarith only [hc]
  have hU : 0 ≤ upperSlope p := by unfold upperSlope; positivity
  refine (mul_le_mul_of_nonneg_left hab hU).trans ?_
  unfold upperSlope PreferenceLocalObjective.slope
  change p.C*(p.k+1:ℝ)*2^p.k*(6*K*D^q*(B*h)) ≤ p.c/(4*2^p.k)*B*h*(6*(4*D)^q*(p.k+1:ℝ)*K^2)
  have hc' := mul_le_mul_of_nonneg_right hC' (show 0 ≤ (p.k+1:ℝ)*2^p.k*(6*K*D^q*(B*h)) by positivity)
  have he : p.c*K*((p.k+1:ℝ)*2^p.k*(6*K*D^q*(B*h))) =
      p.c/(4*2^p.k)*B*h*(6*(4*D)^q*(p.k+1:ℝ)*K^2) := by
    rw [mul_pow (4:ℝ) D,show (4:ℝ)^q = 4*((2:ℝ)^p.k)^2 by
      dsimp [q]; rw [pow_succ,show (4:ℝ)=2^2 by norm_num,← pow_mul, Nat.mul_comm 2, pow_mul]; ring]
    field_simp
  linarith only [hc',he]

lemma discovery_error {h : ℝ} (hh : 0 < h) (hf : Objective p G f)
    (hm : (∫ u:S, positive f u^(p.k+1) ∂Q) ≤ 2*(6*h)^(p.k+1)) :
    let T := fun z : ℝ × S => PreferenceDiscovery.deviation f (6*h) ((1/4:ℝ) • ZerothOrder.ballOffset z)
    (∫ z, T z ∂P) ≤ 2*(90*h) ∧ (∫ z, T z^(p.k+1) ∂P) ≤ (90*h)^(p.k+1) := by
  intro T
  have hc := hf.lipschitz.continuous
  let E := fun z : ℝ × S => (1+(2:ℝ))*max (6*h) (envelope f z.2)
  have hct : Continuous (PreferenceDiscovery.deviation f (6*h)) := by unfold PreferenceDiscovery.deviation; fun_prop
  have hi : Integrable T P := by simpa only [T,zero_add] using ZerothOrder.ball_offset_continuous_integrable hct (0:Point p.d) (1/4)
  have hiq : Integrable (fun z => T z^(p.k+1)) P := by
    simpa only [T,zero_add,Pi.pow_apply] using ZerothOrder.ball_offset_continuous_integrable (hct.pow (p.k+1)) (0:Point p.d) (1/4)
  have hcE : Continuous (fun u : S => (1+(2:ℝ))*max (6*h) (envelope f u)) :=
    continuous_const.mul (continuous_const.max (envelope_continuous hc))
  have hiE : Integrable (fun z => E z^(p.k+1)) P := (measurePreserving_snd (μ := (ZerothOrder.radialLaw p.d (NeZero.pos p.d) : Measure ℝ)) (ν := Q)).integrable_comp_of_integrable
    (integrableOn_univ.mp ((hcE.pow _).continuousOn.integrableOn_compact isCompact_univ))
  have hT (z : ℝ × S) : 0 ≤ T z := by dsimp [T,PreferenceDiscovery.deviation]; positivity
  have hpt (z : ℝ × S) : T z ≤ E z := by
    have ha := radial_le_envelope hf.convex (by norm_num : (0:ℝ)≤1/4) (by norm_num) z
    have hb := radial_le_envelope hf.convex (by norm_num : (0:ℝ)≤1/2) (by norm_num) z
    dsimp only [T,E,PreferenceDiscovery.deviation]
    rw [smul_smul,show 2*(1/4:ℝ)=1/2 by norm_num]
    linarith only [ha,hb,le_max_left (6*h) (envelope f z.2),le_max_right (6*h) (envelope f z.2)]
  have hu := envelope_shift hc (by positivity : 0 ≤ 6*h) p.k hm (le_refl _) 2 (by norm_num)
  rw [show 5*(1+(2:ℝ))*(6*h) = 90*h by ring] at hu
  have ht := (integral_mono hiq hiE (fun z => pow_le_pow_left₀ (hT z) (hpt z) _)).trans hu
  refine ⟨?_,ht⟩
  simpa only [pow_one] using moment_interpolate hT (by positivity : 0 < 90*h) (show 1 ≤ p.k+1 by omega)
    (by simpa only [pow_one] using hi) hiq ht

lemma forecast_drift {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hf : Objective p G f)
    (hc : 0 < p.c) (hC : p.c ≤ p.C) (R : References p.d) {h : ℝ} (hh : 0 < h)
    (hr : p.c*h^p.k ≤ 4*p.C*width p f R)
    (hmom : (∫ u:S, positive f u^(p.k+1) ∂Q) ≤ 2*(6*h)^(p.k+1))
    {F : Point p.d → ℝ} (hF : Continuous F) (heq : ∀ x ∈ Ball p.d, F x = scoreAt ψ f R (f x))
    {g : Point p.d} (hg : HasGradientAt (ZerothOrder.ballSmooth F (1/4)) g 0)
    (w : Ball p.d) (hw : f w-f 0 ≤ 6*h) :
    ⟪g,w.val⟫ ≤ PreferenceLocalObjective.slope p (width p f R)*(f w-f 0 + forecast p*h) := by
  obtain ⟨xmin,xmax,hmin,hmax⟩ := minmax hf
  let B := width p f R
  let m := PreferenceLocalObjective.slope p B
  let U := upperSlope p
  let K := 1+p.C/p.c
  have hB : 0 ≤ B := width_nonneg R
  have hC0 := hc.le.trans hC
  have hU : 0 ≤ U := by unfold U upperSlope; positivity
  have hm : 0 ≤ m := mul_nonneg (div_nonneg hc.le (by positivity)) hB
  have hmU : m ≤ U*B := by
    apply mul_le_mul_of_nonneg_right _ hB
    have hp := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := p.k)
    have h1 : p.c/(4*2^p.k) ≤ p.c := div_le_self hc.le (by linarith only [hp])
    have h2 : p.C ≤ p.C*(p.k+1:ℝ) := le_mul_of_one_le_right hC0 (by linarith only [Nat.cast_nonneg (α := ℝ) p.k])
    exact h1.trans (hC.trans (h2.trans (le_mul_of_one_le_right (by positivity) hp)))
  have hd := PreferenceDiscovery.discovery_drift hf.lipschitz.continuous hF hf.convex (scoreAt ψ f R) heq hm hU hmU
    (fun x hx y hy hxy => (slopes hf hψ hc.le hC0 R (hmin hx) hxy (hmax hy)).1)
    (fun x hx y hy hxy => (slopes hf hψ hc.le hC0 R (hmin hx) hxy (hmax hy)).2)
    hg w.property (by positivity) hw
  have herr := discovery_error hh hf hmom
  have ha := add_le_add (mul_le_mul_of_nonneg_left herr.1 hB) herr.2
  have hb := weighted_bias hc hC hB hh.le (by norm_num : (1:ℝ) ≤ 90) hr
  let q := p.k+1
  have h18 : (18:ℝ) ≤ 18^q := by
    dsimp [q]; rw [pow_succ]; linarith only [one_le_pow₀ (by norm_num : (1:ℝ)≤18) (n := p.k)]
  have hex : 18*(4*90:ℝ)^q ≤ 65536^q := by
    apply (mul_le_mul_of_nonneg_right h18 (by positivity : 0≤(4*90:ℝ)^q)).trans
    rw [← mul_pow]; apply pow_le_pow_left₀ <;> norm_num
  have hcoef := mul_le_mul_of_nonneg_right hex (show 0 ≤ (q:ℝ)*K^2 by positivity)
  change _ ≤ m*(f w-f 0+forecast p*h)
  have h' := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3*U)
  have hfinal := mul_le_mul_of_nonneg_left hcoef (mul_nonneg hm hh.le)
  dsimp only [q] at hcoef hfinal
  push_cast at hfinal
  dsimp only [forecast]
  push_cast
  change ⟪g,w.val⟫ ≤ m*(f w-f 0)+_ at hd
  change U*(B*(2*90*h)+(90*h)^(p.k+1)) ≤ m*h*(6*(4*90)^(p.k+1)*(p.k+1:ℝ)*K^2) at hb
  dsimp only [K] at hfinal hb
  nlinarith only [hd,h',mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤3),hfinal]

lemma post_error {h : ℝ} (hh : 0 < h) (hf : Objective p G f) (xstar : Ball p.d)
    (hmin : IsMinOn f (Ball p.d) xstar.val) {F : ℝ} (hF : 1 ≤ F) (hgap : f 0-f xstar ≤ 8*F*h)
    (hmom : (∫ u:S, positive f u^(p.k+1) ∂Q) ≤ 2*(6*h)^(p.k+1)) :
    let Δ := f 0-f xstar
    let X := fun z : ℝ × S => f ((1/2:ℝ) • ZerothOrder.ballOffset z) - f xstar
    (∫ z, X z ∂P) ≤ 2*(120*F*h) ∧ (∫ z, (Δ+X z)^(p.k+1) ∂P) ≤ (120*F*h)^(p.k+1) := by
  intro Δ X
  have hc := hf.lipschitz.continuous
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hmin (by simp [Ball] : (0:Point p.d) ∈ Ball p.d))
  have hX (z : ℝ × S) : 0 ≤ X z := by
    apply sub_nonneg.mpr; apply hmin
    apply DuelingReferenceDrift.mem_ball
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (1/2:ℝ))]
    linarith only [ZerothOrder.ballOffset_norm z]
  let E := fun z : ℝ × S => (1+(2:ℝ))*max (8*F*h) (envelope f z.2)
  have hct : Continuous (fun w : Point p.d => Δ+(f w-f xstar)) := continuous_const.add (hc.sub continuous_const)
  have hi : Integrable X P := by
    have hct' : Continuous (fun w : Point p.d => f w-f xstar) := hc.sub continuous_const
    simpa only [X,zero_add] using ZerothOrder.ball_offset_continuous_integrable hct' (0:Point p.d) (1/2)
  have hiq : Integrable (fun z => (Δ+X z)^(p.k+1)) P := by
    simpa only [X,zero_add,Pi.pow_apply] using ZerothOrder.ball_offset_continuous_integrable (hct.pow (p.k+1)) (0:Point p.d) (1/2)
  have hcE : Continuous (fun u : S => (1+(2:ℝ))*max (8*F*h) (envelope f u)) :=
    continuous_const.mul (continuous_const.max (envelope_continuous hc))
  have hiE : Integrable (fun z => E z^(p.k+1)) P := (measurePreserving_snd (μ := (ZerothOrder.radialLaw p.d (NeZero.pos p.d) : Measure ℝ)) (ν := Q)).integrable_comp_of_integrable
    (integrableOn_univ.mp ((hcE.pow _).continuousOn.integrableOn_compact isCompact_univ))
  have hpt (z : ℝ × S) : Δ+X z ≤ E z := by
    have ha := radial_le_envelope hf.convex (by norm_num : (0:ℝ)≤1/2) le_rfl z
    dsimp only [Δ,X,E]
    linarith only [hgap,(le_abs_self _).trans ha,le_max_left (8*F*h) (envelope f z.2),le_max_right (8*F*h) (envelope f z.2)]
  have hu := envelope_shift hc (by positivity : 0 ≤ 6*h) p.k hmom
    (by nlinarith only [mul_le_mul_of_nonneg_right hF hh.le,hh] : 6*h ≤ 8*F*h) 2 (by norm_num)
  rw [show 5*(1+(2:ℝ))*(8*F*h) = 120*F*h by ring] at hu
  have ht := (integral_mono hiq hiE (fun z => pow_le_pow_left₀ (add_nonneg hΔ (hX z)) (hpt z) _)).trans hu
  have hFp := zero_lt_one.trans_le hF
  have hfirst := moment_interpolate (fun z => add_nonneg hΔ (hX z)) (by positivity : 0 < 120*F*h)
    (show 1 ≤ p.k+1 by omega) (by simpa only [pow_one] using (show Integrable (fun z => Δ+X z) P from (integrable_const Δ).add hi)) hiq ht
  refine ⟨(integral_mono hi ((integrable_const Δ).add hi) (fun z => le_add_of_nonneg_left hΔ)).trans ?_,ht⟩
  simpa only [pow_one,Pi.add_apply] using hfirst

lemma forecast_one (hc : 0 < p.c) (hC : p.c ≤ p.C) : 1 ≤ forecast p := by
  have hK : 1 ≤ 1+p.C/p.c := by linarith only [div_nonneg (hc.le.trans hC) hc.le]
  have hq : (1:ℝ) ≤ (p.k+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.k)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num) (n := p.k+1)) hq)
    (one_le_pow₀ hK (n := 2))

lemma effective_post_drift {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hf : Objective p G f)
    (hc : 0 < p.c) (hC : p.c ≤ p.C) (R : References p.d) {h ε s : ℝ} (hh : 0 < h) (hε : 0 ≤ ε)
    (hr : p.c*h^p.k ≤ 4*p.C*width p f R) (hs : 0 ≤ s) (hs' : s ≤ 1/4) (hsize : s*(shrink p*h) ≤ ε)
    (hmom : (∫ u:S, positive f u^(p.k+1) ∂Q) ≤ 2*(6*h)^(p.k+1))
    (xstar : Ball p.d) (hmin : IsMinOn f (Ball p.d) xstar.val) (hgap : f 0-f xstar ≤ 8*forecast p*h)
    {F : Point p.d → ℝ} (hF : Continuous F) (heq : ∀ x ∈ Ball p.d, F x = scoreAt ψ f R (f x))
    (x : Ball p.d) {g : Point p.d}
    (hg : HasGradientAt (ZerothOrder.ballSmooth F s) g ((1-2*s) • x.val)) :
    PreferenceLocalObjective.slope p (width p f R)*(f ((1-2*s) • x.val)-f xstar - ε/8) ≤
      ⟪g,(1-2*s) • (x.val-xstar.val)⟫ := by
  obtain ⟨_,xmax,_,hmax⟩ := minmax hf
  let B := width p f R
  let m := PreferenceLocalObjective.slope p B
  let U := upperSlope p
  let A := forecast p
  let K := 1+p.C/p.c
  have hA : 1 ≤ A := forecast_one hc hC
  have hB : 0 ≤ B := width_nonneg R
  have hm : 0 ≤ m := mul_nonneg (div_nonneg hc.le (by positivity)) hB
  have hC0 := hc.le.trans hC
  have hU : 0 ≤ U := by dsimp [U,upperSlope]; positivity
  have hd := PreferenceLocalDescent.post_drift hf hψ hc.le hC hmin hmax R hF heq x hs hs' hg
  have ht := post_error hh hf xstar hmin hA hgap hmom
  have ha := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 hB) ht.2)
    (by positivity : 0 ≤ (2*s)*U)
  have hb := weighted_bias hc hC hB hh.le (by linarith only [hA] : 1 ≤ 120*A) hr
  change U*(B*(2*(120*A)*h)+(120*A*h)^(p.k+1)) ≤ m*h*(6*(4*(120*A))^(p.k+1)*(p.k+1:ℝ)*K^2) at hb
  have hpow := pow_le_pow_left₀ (show 0 ≤ 4*(120*A) by linarith) (show 4*(120*A) ≤ 512*A by linarith) (p.k+1)
  have hcoef := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 12*s*m*h*(p.k+1:ℝ)*K^2 by positivity)
  change s*(256*(512*A)^(p.k+1)*(p.k+1:ℕ)*K^2*h) ≤ ε at hsize
  push_cast at hsize
  let X := fun z : ℝ × S => f ((1/2:ℝ) • ZerothOrder.ballOffset z) - f xstar
  let I := B*(∫ z, X z ∂P)+(∫ z, (f 0-f xstar+X z)^(p.k+1) ∂P)
  change m*(f ((1-2*s) • x.val)-f xstar)-(2*s)*U*I ≤ _ at hd
  change (2*s)*U*I ≤ (2*s)*U*(B*(2*(120*A*h))+(120*A*h)^(p.k+1)) at ha
  change m*(_-_-ε/8) ≤ _
  nlinarith only [hd,ha,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*s),hcoef,
    mul_le_mul_of_nonneg_left hsize hm,mul_nonneg hm hε]


end

end LongTails.Proofs.PreferenceReferenceDrift
