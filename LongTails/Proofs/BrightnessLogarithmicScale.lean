import LongTails.Proofs.BrightnessFirstFitParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Asymptotics
open scoped Topology

namespace LongTails.Proofs.BrightnessLogarithmicScale

open LongTails.Setups.BrightnessScaledTwoTap
open BrightnessFirstFitParameters (tuning_at_scale)

def resize (p : Params) (r : ℝ) : Params := {p with R := r}

lemma const_log (v : ℝ) : (fun _ : ℝ => v) =O[atTop] Real.log := by
  apply IsBigO.of_bound ‖v‖
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with r hr
  exact le_mul_of_one_le_right (norm_nonneg v) (hr.trans (le_abs_self _))

lemma divided (f : ℝ → ℝ) (hf : f =O[atTop] Real.log) :
    Tendsto (fun r => f r/r) atTop (𝓝 0) :=
  (hf.trans_isLittleO Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero

lemma product_divided (f g : ℝ → ℝ) (hf : f =O[atTop] Real.log) (hg : g =O[atTop] Real.log) :
    Tendsto (fun r => f r*g r/r) atTop (𝓝 0) := by
  have h : (fun r => f r*g r) =O[atTop] (fun r => Real.log r ^ 2) := by
    simpa only [sq] using hf.mul hg
  exact (h.trans_isLittleO Real.isLittleO_pow_log_id_atTop).tendsto_div_nhds_zero

lemma growth (p : Params) (hμ : 0 < p.μ) (hγ : 0 < p.γ) (hD : 0 < p.D)
    (hJ : 0 < p.J) (hQ : p.Q ≠ 0) :
    let c := fun r => scales (resize p r)
    (fun r => ((c r).H : ℝ)) =O[atTop] Real.log ∧
      ∀ᶠ r in atTop, largeScale (resize p r) := by
  let c := scales (resize p 1)
  let M := fun r => (scales (resize p r)).M
  let H := fun r => ((scales (resize p r)).H : ℝ)
  let W := fun r => ‖p.readout‖+c.κ*c.U*H r
  have t := tuning_at_scale (resize p 1) hμ hγ hD hJ hQ le_rfl
  have hδ : 0 < c.δ := t.δpos
  have hκ : 0 < c.κ := t.κpos
  have hU : 0 < c.U := t.Upos
  have hf : 0 < c.f := t.fpos
  have hΓ : 0 < c.Γ := t.Γpos
  have hV : 0 < c.V := lt_of_lt_of_le (by norm_num : (0:ℝ)<6) t.Vge
  have hMbase : 0 < c.M := t.Mpos
  let slope := 2*c.κ*c.U/(c.κ*c.f)^2
  have hsl : 0 < slope := by dsimp [slope]; positivity
  have hMr (r : ℝ) (hr : 0 < r) : M r = c.M + slope * Real.log r := by
    let A := 4*(1+|p.P|)^2
    have hA : 0 < A := by dsimp [A]; positivity
    let base := 8*(1+‖p.readout‖+(1+c.U)/p.μ+(1+Real.log (2*p.n)+c.κ*c.U^2)/c.Γ)
    change base + c.κ*c.U*(1+(1+Real.log (A*r^2))/(c.κ*c.f)^2) =
      base + c.κ*c.U*(1+(1+Real.log (A*1^2))/(c.κ*c.f)^2) + slope*Real.log r
    rw [Real.log_mul hA.ne' (pow_ne_zero _ hr.ne'),Real.log_pow]
    simp only [one_pow,mul_one,Nat.cast_ofNat]
    dsimp [slope]
    ring
  have hMO : M =O[atTop] Real.log := by
    apply ((const_log c.M).add ((isBigO_refl Real.log atTop).const_mul_left slope)).congr'
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr using (hMr r hr).symm
    · rfl
  let scale := 32*p.n*c.V^2/(c.κ*c.Γ)
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hfrac (r : ℝ) : (scales (resize p r)).H = ⌈scale*M r⌉₊ := by
    change ⌈32*p.n*c.V^2*M r/(c.κ*c.Γ)⌉₊ = _
    congr 1
    ring
  have hb : ∀ᶠ r in atTop, c.M ≤ M r := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    rw [hMr r (zero_lt_one.trans_le hr)]
    exact le_add_of_nonneg_right (mul_nonneg hsl.le (Real.log_nonneg hr))
  have hHO : H =O[atTop] Real.log := by
    apply IsBigO.trans _ ((hMO.const_mul_left scale).add (const_log 1))
    apply IsBigO.of_bound'
    filter_upwards [hb] with r hr
    have hn := mul_nonneg hscale.le (hMbase.le.trans hr)
    change ‖((scales (resize p r)).H : ℝ)‖ ≤ ‖scale*M r+1‖
    rw [hfrac,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (Nat.ceil_lt_add_one hn).le
  have hWO : W =O[atTop] Real.log := (const_log _).add (hHO.const_mul_left (c.κ*c.U))
  have hHW := product_divided H W hHO hWO
  have hW := divided W hWO
  have hM := divided M hMO
  have hH := divided H hHO
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  let E := fun r => c.κ*p.J*W r/r^2
  let cost := fun r => 3*c.κ*(1+c.U*W r)/r^2+(4*(2+|p.P|)+1)*E r
  have h₂ : Tendsto (fun r => H r*E r*r) atTop (𝓝 0) := by
    convert hHW.const_mul (c.κ*p.J) using 1
    · ext r
      dsimp [E]
      by_cases h : r = 0
      · simp [h]
      · field_simp
    · simp
  have h₁ : Tendsto (fun r => H r*E r) atTop (𝓝 0) := by
    convert h₂.mul hi using 1
    · ext r
      by_cases h : r = 0
      · simp [h,E]
      · field_simp
    · simp
  have hcost : Tendsto (fun r => H r*cost r) atTop (𝓝 0) := by
    convert (((hH.add (hHW.const_mul c.U)).mul hi).const_mul (3*c.κ)).add
      (h₁.const_mul (4*(2+|p.P|)+1)) using 1
    · ext r
      dsimp [cost]
      ring
    · simp
  have h₃ : Tendsto (fun r => (‖p.readout‖/r^2)^2 + H r*cost r +
      2*(1+c.U*W r)/(p.μ*r^2) + (c.V*M r/r)^2) atTop (𝓝 0) := by
    have hc := (((hi.pow 2).const_mul ‖p.readout‖).pow 2).add hcost
    have hj := hc.add (((hi.add (hW.const_mul c.U)).mul hi).const_mul (2/p.μ))
    convert hj.add ((hM.const_mul c.V).pow 2) using 1
    · ext r
      simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
      ring
    · simp
  refine ⟨hHO,?_⟩
  have hsmall := h₁.eventually_le_const (show 0 < c.δ/4 by positivity)
  have hmid := h₂.eventually_le_const (show 0 < c.V*c.M/16 by positivity)
  have hlast := h₃.eventually_le_const (sq_pos_of_pos hδ)
  filter_upwards [hsmall,hmid,hlast,hb] with r hs hm hl hb'
  refine ⟨hs,?_,hl⟩
  change 16*H r*E r*r ≤ c.V*M r
  linarith only [hm,mul_le_mul_of_nonneg_left hb' hV.le]

end LongTails.Proofs.BrightnessLogarithmicScale
