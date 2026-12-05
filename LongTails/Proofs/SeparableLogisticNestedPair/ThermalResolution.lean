import LongTails.Proofs.SeparableLogisticNestedPair.FeedbackScale

namespace LongTails.Proofs.SeparableLogisticNestedPair.ThermalResolution
open SeparableLogisticBoxInverse (odds)
noncomputable section

def heat (H : ℝ) := H*(16+8*Real.log H)

lemma above {H B:ℝ} (one:1≤H) (hot:heat H≤B) : H≤B := by
  dsimp only [heat] at hot
  nlinarith only [mul_nonneg (zero_le_one.trans one) (Real.log_nonneg one),hot,one]

lemma tail {H B T : ℝ} (one:1≤H) (hot:heat H≤B) (tu:T≤H^2) :
    T*5*Real.exp (-(B*(1/H)))≤1/(10*B) := by
  have hp:=zero_lt_one.trans_le one
  have bp:=hp.trans_le (above one hot)
  let x:=B/H
  have lo:16+8*Real.log H≤x:=(le_div_iff₀ hp).mpr (by simpa only [heat,mul_comm H] using hot)
  have lo':8+Real.log (H^3)≤x/2:=by rw [Real.log_pow];push_cast;linarith only [lo,Real.log_nonneg one]
  have e8 : 100≤Real.exp 8:=by
    have e:=Real.pow_div_factorial_le_exp 8 (by norm_num) 4
    norm_num [Nat.factorial] at e;linarith only [e]
  have e:=Real.exp_le_exp.mpr lo'
  rw [Real.exp_add,Real.exp_log (pow_pos hp _)] at e
  have h:100*H^3≤Real.exp (x/2):=(mul_le_mul_of_nonneg_right e8 (pow_nonneg hp.le _)).trans e
  have f:x/2≤Real.exp (x/2):=by linarith only [Real.add_one_le_exp (x/2)]
  have m:=mul_le_mul h f (by positivity : 0≤x/2) (Real.exp_pos _).le
  have xx:x*H=B:=div_mul_cancel₀ _ hp.ne'
  rw [←Real.exp_add,show x/2+x/2=x by ring] at m
  have burn : 50*T*B≤Real.exp x := by
    have a:=mul_le_mul_of_nonneg_right tu bp.le
    rw [←xx] at a ⊢
    nlinarith only [a,m]
  rw [mul_one_div,Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [burn]

lemma inverse {H B w D : ℝ} (large:4≤H) (hot:heat H≤B) (wl:1/H≤w) (wu:w≤3/4)
    (err:|D|≤1/(10*B)) :
    |odds w/B-D|≤1/H ∧ (w≤1/4 → 0≤odds w/B-D) := by
  have one:1≤H:=by linarith
  have hp:=zero_lt_one.trans_le one
  have bp:=hp.trans_le (above one hot)
  have wp:0<w:=(one_div_pos.mpr hp).trans_le wl
  have ratio:0<(1-w)/w:=div_pos (by linarith) wp
  have hl:1/H≤(1-w)/w:=by
    apply le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) large)
    rw [le_div_iff₀ wp];linarith only [wu]
  have hu:(1-w)/w≤H:=by rw [div_le_iff₀ wp];nlinarith only [(div_le_iff₀ hp).mp wl,wp]
  have a:=Real.log_le_log (one_div_pos.mpr hp) hl
  have b:=Real.log_le_log ratio hu
  rw [one_div,Real.log_inv] at a
  have absO:|odds w|≤Real.log H:=abs_le.mpr ⟨a,b⟩
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos bp]
    have v:=add_le_add (div_le_div_of_nonneg_right absO bp.le) err
    apply v.trans
    rw [show 1/(10*B)=(1/10)/B by ring,←add_div,div_le_div_iff₀ bp hp]
    dsimp only [heat] at hot
    nlinarith only [hot,mul_nonneg hp.le (Real.log_nonneg one),hp]
  · intro small
    have r:2≤(1-w)/w:=by rw [le_div_iff₀ wp];linarith
    have l:=Real.log_le_log (by norm_num : (0:ℝ)<2) r
    have d:=((abs_le.mp err).2.trans_eq (show 1/(10*B)=(1/10)/B by ring))
    change 0≤Real.log ((1-w)/w)/B-D
    exact sub_nonneg.mpr (d.trans (div_le_div_of_nonneg_right (by linarith only [l,Real.log_two_gt_d9]) bp.le))
end
end LongTails.Proofs.SeparableLogisticNestedPair.ThermalResolution
