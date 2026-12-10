import LongTails.Proofs.StrongGrowthSplitTuning

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex
open LongTails.Proofs.StrongGrowthSplitWeights

noncomputable def progress (p : Params) (A : ℝ) : ℝ :=
  32*scale p*Real.log A + 1536*Real.sqrt (confidence p*p.L0)*Real.sqrt A

noncomputable def charge (p : Params) : ℝ := 2^34 * confidence p * (scale p)^2 / p.R^2

lemma progress_step (p : Params) (hR : 0 < p.R) (h0 : 0 < p.L0)
    (hQ : 1 ≤ confidence p) {A : ℝ} (hA : 0 < A) (v G : Space p)
    (hp : ‖v-G‖ ≤ ‖G‖/8) :
    let a := increment p A v
    1 ≤ progress p (A+a) - progress p A + charge p * (32*confidence p*a^2*‖G‖^2) := by
  let a := increment p A v
  let Q := confidence p
  let J := scale p
  let r := ratio p A
  have hq : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hj : 0 < J := lt_of_lt_of_le zero_lt_one (scale_ge_one p hR)
  obtain ⟨ha, hcap, _, _, hd⟩ := increment_bounds p hR h0 hQ hA v
  obtain ⟨hr,hr1,_,_⟩ := ratio_bounds p hR h0 hQ hA
  change 0 < a at ha
  change a ≤ A*r at hcap
  have hinc : A ≤ A+a := le_add_of_nonneg_right ha.le
  have hm : progress p A ≤ progress p (A+a) := by
    unfold progress
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hA hinc) (by change 0 ≤ 32*J; positivity))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinc) (by positivity))
  change 1 ≤ progress p (A+a) - progress p A + charge p * (32*Q*a^2*‖G‖^2)
  rcases hd with hf|hs
  · have hid : r*(4*J+128*Real.sqrt (Q*p.L0)*Real.sqrt A) = 1 := by
      rw [mul_assoc (128:ℝ), ← Real.sqrt_mul (by positivity)]
      exact one_div_mul_cancel (by change 4*J+128*Real.sqrt (Q*p.L0*A) ≠ 0; positivity)
    have hh := incremental_progress hA ha (hcap.trans (by nlinarith only [mul_le_mul_of_nonneg_left hr1 hA.le]))
      hj.le (Real.sqrt_nonneg _) hid (by change A*r/4 ≤ a at hf; linarith)
    have hc : 0 ≤ charge p := by unfold charge; change 0 ≤ 2^34*Q*J^2/p.R^2; positivity
    unfold progress
    change 1 ≤ 32*J*Real.log (A+a)+1536*Real.sqrt (Q*p.L0)*Real.sqrt (A+a) -
      (32*J*Real.log A+1536*Real.sqrt (Q*p.L0)*Real.sqrt A) + _
    linarith only [hh, mul_nonneg hc (show 0 ≤ 32*Q*a^2*‖G‖^2 by positivity)]
  · have hv := norm_sub_norm_le v G
    have hvg : ‖v‖ ≤ 2*‖G‖ := by linarith [norm_nonneg G]
    have hbig : p.R ≤ 98304*Q*J*a*‖G‖ := by
      change p.R ≤ 49152*Q*J*a*‖v‖ at hs
      nlinarith only [hs, mul_le_mul_of_nonneg_left hvg (show 0 ≤ 49152*Q*J*a by positivity)]
    have hsq := pow_le_pow_left₀ hR.le hbig 2
    have hb : 1 ≤ charge p * (32*Q*a^2*‖G‖^2) := by
      unfold charge
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hR)]
      change 1*p.R^2 ≤ 2^34*Q*J^2*(32*Q*a^2*‖G‖^2)
      nlinarith only [hsq, sq_nonneg (Q*J*a*‖G‖)]
    linarith

lemma log_cost {T J : ℝ} (hT : 0 < T) (hJ : 0 ≤ J) :
    J*Real.log T ≤ 2*(J^2+Real.sqrt T) := by
  let b := Real.sqrt (Real.sqrt T)
  have hb : 0 < b := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hT)
  have hb2 : b^2 = Real.sqrt T := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h4 : b^4 = T := by rw [show b^4 = (b^2)^2 by ring, hb2, Real.sq_sqrt hT.le]
  have hl : Real.log T = 4*Real.log b := by rw [← h4, Real.log_pow]; norm_num
  rw [hl]
  nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb) hJ,
    sq_nonneg (J-b), hb2,hJ]

lemma terminal_cost (p : Params) (hR : 0 < p.R) (h0 : 0 < p.L0)
    (h1 : 0 ≤ p.L1) (hε : 0 < p.ε) (hQ : 1 ≤ confidence p) :
    progress p (16*p.R^2/p.ε) - progress p (initialWeight p) +
      charge p*(16*p.R^2) < horizon p := by
  let T := p.L0*p.R^2/p.ε
  let J := scale p
  let Q := confidence p
  let U := 16*p.R^2/p.ε
  let I := initialWeight p
  have hT : 0 < T := by dsimp [T]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hI : 0 < I := by dsimp [I,initialWeight]; positivity
  have hj : 1 ≤ J := scale_ge_one p hR
  have hj0 : 0 ≤ J := by linarith
  have hq : 0 < Q := by change 1 ≤ Q at hQ; linarith
  have hs := slope_pos p hR
  have hj2 : J^2 = 1+slope p*p.R := Real.sq_sqrt (by positivity)
  have hjs : J^2 ≤ 2+p.L1*p.R := by
    rw [hj2, slope, max_mul_of_nonneg _ _ hR.le, inv_mul_cancel₀ hR.ne']
    rcases le_total (p.L1*p.R) 1 with h|h
    · rw [max_eq_right h]; nlinarith only [mul_nonneg h1 hR.le]
    · rw [max_eq_left h]; linarith
  have hrat : U/I = 1024*T*Real.exp (16*J) := by dsimp [U,I,initialWeight,T,J]; rw [div_div_eq_mul_div]; ring
  have hl : Real.log U - Real.log I = Real.log 1024 + Real.log T + 16*J := by
    rw [← Real.log_div hU.ne' hI.ne', hrat, Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_mul (by norm_num) hT.ne']
  have hlog := log_cost hT hj0
  have hlogC := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1024)
  have hlg : 32*J*(Real.log U-Real.log I) ≤ 40000*J^2+64*Real.sqrt T := by
    rw [hl]
    nlinarith only [hlog, mul_le_mul_of_nonneg_left hlogC hj0,
      mul_nonneg hj0 (sub_nonneg.mpr hj)]
  have hrad : Real.sqrt (Q*p.L0)*Real.sqrt U = 4*Real.sqrt Q*Real.sqrt T := by
    rw [← Real.sqrt_mul (by positivity), show Q*p.L0*U = 16*Q*T by dsimp [U,T]; ring,
      Real.sqrt_mul (by positivity : 0 ≤ 16*Q), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
    norm_num
  have hqs : Real.sqrt Q ≤ Q := Real.sqrt_le_self_iff.mpr (Or.inr hQ)
  have hch : charge p*(16*p.R^2) = 2^38*Q*J^2 := by
    unfold charge
    field_simp [hR.ne']
    dsimp [J,Q]; ring
  have hK : 2^60*Q*(2+p.L1*p.R+Real.sqrt T) ≤ (horizon p : ℝ) := Nat.le_ceil _
  apply lt_of_lt_of_le _ hK
  rw [hch]
  change (32*J*Real.log U+1536*Real.sqrt (Q*p.L0)*Real.sqrt U) -
    (32*J*Real.log I+1536*Real.sqrt (Q*p.L0)*Real.sqrt I)+_ < _
  have h1' := mul_le_mul_of_nonneg_left hjs hq.le
  have h2' := mul_le_mul_of_nonneg_right hQ (sq_nonneg J)
  have h3' := mul_le_mul_of_nonneg_right hqs (Real.sqrt_nonneg T)
  have h4' := mul_le_mul_of_nonneg_right hQ (Real.sqrt_nonneg T)
  nlinarith only [hlg,hrad,h1',h2',h3',h4',mul_nonneg (Real.sqrt_nonneg (Q*p.L0)) (Real.sqrt_nonneg I),
    mul_nonneg hq.le (mul_nonneg h1 hR.le), mul_nonneg hq.le (Real.sqrt_nonneg T),hq]

end OracleTemplate.StrongGrowthSplit
