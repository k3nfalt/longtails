import LongTails.Proofs.SeparableLogisticRelay.RelayBalanced
namespace LogisticUniformRelay
open Real Set
lemma captured_dose {y y' β v q r:ℝ} (b:0≤β) (neg:y≤0) (v0:v∈Icc (0:ℝ) 4)
    (rate:q=1/(1+Real.exp y*v)) (rp:r∈Icc (0:ℝ) (1/100)) (step:y'=y+β*(q-4*r)):
    β-(y'-y)≤32*(Real.exp y'-Real.exp y)+4*β*r ∧ β/7≤y'-y ∧ y'-y≤β:=by
  let U:=Real.exp y
  have u:0<U:=Real.exp_pos _
  have cap:U≤1:=Real.exp_le_one_iff.mpr neg
  have uv:0≤U*v:=mul_nonneg u.le v0.1
  have pos:0<1+U*v:=by linarith only [uv]
  have qe:q*(1+U*v)=1:=by rw [rate];exact one_div_mul_cancel (ne_of_gt pos)
  have qb:q∈Icc (1/5:ℝ) 1:=by
    rw [rate];constructor
    · apply one_div_le_one_div_of_le pos
      nlinarith only [mul_le_mul cap v0.2 v0.1 zero_le_one]
    · rw [one_div];exact inv_le_one_of_one_le₀ (by linarith only [uv])
  have low:β/7≤y'-y:=by rw [step];nlinarith only [mul_le_mul_of_nonneg_left (show 1/7≤q-4*r by linarith only [qb.1,rp.2]) b]
  have hi:y'-y≤β:=by rw [step];nlinarith only [mul_le_mul_of_nonneg_left (show q-4*r≤1 by linarith only [qb.2,rp.1]) b]
  have deficit:1-q≤4*U:=by
    nlinarith only [qe,mul_le_mul_of_nonneg_right qb.2 uv,mul_le_mul_of_nonneg_left v0.2 u.le]
  have gain:U*(y'-y)≤Real.exp y'-U:=by
    have h:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y'-y)) u.le
    have eq:U*Real.exp (y'-y)=Real.exp y':=by dsimp only [U];rw [←Real.exp_add];ring_nf
    rw [eq] at h
    linarith only [h]
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left deficit b,mul_le_mul_of_nonneg_left low u.le,gain,step,mul_nonneg u.le b],low,hi⟩
end LogisticUniformRelay
