import LongTails.Proofs.PreferenceLocalObjective
import LongTails.Proofs.PreferenceProbeSampling

open MeasureTheory Set Metric OracleTemplate
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Proofs.PreferenceLocalObjective LongTails.Proofs.PreferenceRangeGeometry

namespace LongTails.Proofs.PreferenceLocalDescent

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {p : Params} {G : NNReal} {f : Point p.d → ℝ}
local notation "S" => sphere (0 : Point p.d) 1
local notation "P" => (Measure.prod (ZerothOrder.radialLaw p.d (NeZero.pos p.d) : Measure ℝ)
  (ZerothOrder.sphereLaw (Point p.d) : Measure S))

lemma post_drift {ψ : ℝ → ℝ} (hf : Objective p G f) (hψ : Transfer p ψ)
    (hc : 0 ≤ p.c) (hC : p.c ≤ p.C) {xstar xmax : Ball p.d}
    (hmin : IsMinOn f (Ball p.d) xstar.val) (hmax : IsMaxOn f (Ball p.d) xmax.val)
    (R : References p.d) {F : Point p.d → ℝ} (hF : Continuous F)
    (heq : ∀ z ∈ Ball p.d, F z = scoreAt ψ f R (f z))
    (x : Ball p.d) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/4) {g : Point p.d}
    (hg : HasGradientAt (ZerothOrder.ballSmooth F s) g ((1-2*s) • x.val)) :
    let m := slope p (width p f R)
    let Δ := f 0-f xstar
    let X := fun z : ℝ × S => f ((1/2:ℝ) • ZerothOrder.ballOffset z) - f xstar
    let u := (1-2*s) • x.val
    m*(f u - f xstar) -
      (2*s)*upperSlope p*(width p f R*(∫ z, X z ∂P) + ∫ z, (Δ+X z)^(p.k+1) ∂P) ≤
        ⟪g,(1-2*s) • (x.val-xstar.val)⟫ := by
  intro m Δ X u
  let B := width p f R
  let U := upperSlope p
  let η := 2*s
  let zstar := (1-η) • xstar.val
  have hη : 0 ≤ η := by dsimp [η]; linarith
  have hη' : η ≤ 1 := by dsimp [η]; linarith
  have hB : 0 ≤ B := width_nonneg R
  have hC0 := hc.trans hC
  have hm : 0 ≤ m := by
    dsimp only [m,PreferenceLocalObjective.slope]
    exact mul_nonneg (div_nonneg hc (by positivity)) hB
  have hU : 0 ≤ U := by dsimp [U,upperSlope]; positivity
  have hmU : m ≤ U*B := by
    apply mul_le_mul_of_nonneg_right _ hB
    unfold U upperSlope
    have hk := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p.k)
    have h1 : p.c/(4*2^p.k) ≤ p.c := div_le_self hc (by linarith)
    have h2 : p.C ≤ p.C*(p.k+1:ℝ) := le_mul_of_one_le_right hC0 (by linarith only [Nat.cast_nonneg (α := ℝ) p.k])
    exact h1.trans (hC.trans (h2.trans (le_mul_of_one_le_right (by positivity) hk)))
  have hz (v : ℝ × S) : (1/2:ℝ) • ZerothOrder.ballOffset v ∈ Ball p.d := by
    apply DuelingReferenceDrift.mem_ball
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [ZerothOrder.ballOffset_norm v]
  have pert (a : Ball p.d) (v : ℝ × S) : (1-η) • a.val + s • ZerothOrder.ballOffset v ∈ Ball p.d := by
    have h := DuelingReferenceDrift.convex_ball a.property (hz v) hη hη'
    simpa only [smul_smul,show η*(1/2) = s by dsimp [η]; ring] using h
  have hup (v : ℝ × S) : f (zstar+s • ZerothOrder.ballOffset v) ≤ f xstar + η*X v := by
    have h := hf.convex.2 xstar.property (hz v) (sub_nonneg.mpr hη') hη (sub_add_cancel 1 η)
    rw [smul_smul,show η*(1/2) = s by dsimp [η]; ring] at h
    simp only [smul_eq_mul] at h
    dsimp [zstar,X]
    linarith only [h]
  have hX (v : ℝ × S) : 0 ≤ X v := sub_nonneg.mpr (hmin (hz v))
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hmin (by simp [Ball] : (0:Point p.d) ∈ Ball p.d))
  let error := fun v : ℝ × S => η*U*(B*X v + (Δ+X v)^(p.k+1))
  let e := fun v : ℝ × S => error v - m*(f (u+s • ZerothOrder.ballOffset v)-f xstar)
  have hXi : Integrable X P := by
    have hh : Continuous (fun y : Point p.d => f y - f xstar) := hf.lipschitz.continuous.sub continuous_const
    simpa only [X,zero_add] using ZerothOrder.ball_offset_continuous_integrable hh (0:Point p.d) (1/2)
  have hYi : Integrable (fun v => (Δ+X v)^(p.k+1)) P := by
    have hcont : Continuous (fun y : Point p.d => (Δ+(f y-f xstar))^(p.k+1)) := (continuous_const.add (hf.lipschitz.continuous.sub continuous_const)).pow _
    simpa only [X,zero_add] using ZerothOrder.ball_offset_continuous_integrable hcont (0:Point p.d) (1/2)
  have hfi := ZerothOrder.ball_offset_continuous_integrable hf.lipschitz.continuous u s
  have herr : Integrable error P := ((hXi.const_mul B).add hYi).const_mul (η*U)
  have hei : Integrable e P := herr.sub ((hfi.sub (integrable_const (f xstar))).const_mul m)
  have hh := integrated_direction hF hg e hei (w := zstar-u) (by
    intro t ht v
    let Y := u+s • ZerothOrder.ballOffset v
    let Z := zstar+s • ZerothOrder.ballOffset v
    let W := u+t • (zstar-u)+s • ZerothOrder.ballOffset v
    have hY : Y ∈ Ball p.d := pert x v
    have hZ : Z ∈ Ball p.d := pert xstar v
    have he : W = (1-t) • Y+t • Z := by dsimp [W,Y,Z]; module
    have hW : W ∈ Ball p.d := he ▸ hf.convex.1 hY hZ (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    let vbar := (1-t)*f Y+t*f Z
    have hconv : f W ≤ vbar := by rw [he]; exact hf.convex.2 hY hZ (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    have hup' : vbar ≤ f xmax := by
      dsimp [vbar]
      nlinarith only [mul_le_mul_of_nonneg_left (hmax hY) (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left (hmax hZ) ht.1.le]
    have hmono := (slopes hf hψ hc hC0 (xstar := xstar) (xmax := xmax) R (hmin hW) hconv hup').1
    let M := U*(B+(Δ+X v)^p.k)
    have hT0 : 0 ≤ Δ+X v := add_nonneg hΔ (hX v)
    have hmM : m ≤ M := hmU.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hT0 p.k)) hU)
    have heh := score_segment_drift (h := scoreAt ψ f R) (u := f Y) (v := f Z)
      (w := f W) (fmin := f xstar.val) (B := η*X v) ht.1.le ht.2 hm hmM (hmin hY) (hup v)
      (mul_nonneg hη (hX v)) (by linarith only [hmono,mul_nonneg hm (sub_nonneg.mpr hconv)]) (by
        intro a b ha hab hb
        exact (slopes hf hψ hc hC0 (xstar := xstar) (xmax := xmax) R ((le_min (hmin hY) (hmin hZ)).trans ha)
          hab (hb.trans (max_le (hmax hY) (hmax hZ)))).1) (by
        intro a b ha hab hb
        have hrng (w : ℝ) (ha' : f xstar ≤ w) (hb' : w ≤ f xstar + η*X v) : |w-f 0| ≤ Δ+X v := by
          apply abs_le.mpr
          dsimp [Δ]
          constructor <;> linarith only [ha',hb',hΔ,hX v,mul_le_mul_of_nonneg_right hη' (hX v)]
        have hm' : f xstar+η*X v ≤ f xmax := by
          have h1 := hmax (hz v)
          have h2 := hX v
          dsimp [X] at h1 h2 ⊢
          linarith only [h1,mul_le_mul_of_nonneg_right hη' h2]
        exact (slopes hf hψ hc hC0 (xstar := xstar) (xmax := xmax) R ha hab (hb.trans hm')).2 _
          (hrng a ha (hab.trans hb)) (hrng b (ha.trans hab) hb))
    change F W - F Y ≤ t*e v
    rw [heq _ hW,heq _ hY]
    refine heh.trans (mul_le_mul_of_nonneg_left ?_ ht.1.le)
    dsimp [M,e,error]
    have hprod := mul_le_mul_of_nonneg_left (show X v ≤ Δ+X v by linarith) (pow_nonneg hT0 p.k)
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hprod (mul_nonneg hη hU)])
  have hJ := LocalPopulationModels.ball_smoothing_lower_on hf.lipschitz.continuous hf.convex
    (Metric.isClosed_closedBall) u s (pert x)
  change ⟪g,zstar-u⟫ ≤ ∫ v, error v - m*(f (u+s • ZerothOrder.ballOffset v)-f xstar) ∂P at hh
  have hdiff : Integrable (fun v => f (u+s • ZerothOrder.ballOffset v)-f xstar) P := hfi.sub (integrable_const _)
  rw [integral_sub herr (hdiff.const_mul m),integral_const_mul m,
    integral_sub hfi (integrable_const (μ := P) (f xstar)),integral_const] at hh
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
  have herr' : (∫ v, error v ∂P) = η*U*(B*(∫ v, X v ∂P)+∫ v, (Δ+X v)^(p.k+1) ∂P) := by
    unfold error
    rw [integral_const_mul,integral_add (hXi.const_mul B) hYi,integral_const_mul]
  rw [herr',show zstar-u = -((1-2*s) • (x.val-xstar.val)) by dsimp [zstar,u,η]; module,inner_neg_right] at hh
  change -⟪g,(1-2*s) • (x.val-xstar.val)⟫ ≤ η*U*(B*(∫ v, X v ∂P)+∫ v, (Δ+X v)^(p.k+1) ∂P) -
    m*(ZerothOrder.ballSmooth f s u-f xstar) at hh
  change m*(f u-f xstar) - η*U*(B*(∫ v, X v ∂P)+∫ v, (Δ+X v)^(p.k+1) ∂P) ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_left hJ hm]

end

end LongTails.Proofs.PreferenceLocalDescent
