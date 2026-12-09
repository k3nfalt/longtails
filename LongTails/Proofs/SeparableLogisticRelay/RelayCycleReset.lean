import LongTails.Proofs.SeparableLogisticRelay.RelayReturnChart
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmStripStep
namespace LogisticUniformCollision.Balanced
open Replay Real Set
lemma perform_reset {B A R:ℝ} {f:Frame} {w:State} (b:10^50≤B) (c:Coeff f) (pitch:f.k=4)
    (θ:f.θ∈Icc (74/100:ℝ) (3/4)) (delta:f.δ∈Icc (0:ℝ) (1/100000)) (scale:f.s∈Icc (0:ℝ) f.δ)
    (noise:Real.exp (-B/1000)≤Reset.ε₀) (ht:w.h∈Icc (1/8:ℝ) (3/10)) (raw:|u f w B|≤R)
    (small:R≤B/1000) (site:10^6≤U f w B) (cut:U f w B≤A) (top:A≤B)
    (big:2*(1+Real.log A)≤R) (selected:weights B f w 1∈Icc (18/100:ℝ) (32/100)):Reset.Returning B f w:=by
  have bp:0<B:=by linarith only [b]
  have h:|w.lam|≤1/1000:=by
    change |B*w.lam|≤R at raw;rw [abs_mul,abs_of_pos bp] at raw
    apply (mul_le_mul_iff_right₀ bp).mp;nlinarith only [raw,small]
  have en:0≤w.E:=by
    have e:1≤Real.exp (B*w.E):=(by norm_num:(1:ℝ)≤10^6).trans site
    exact nonneg_of_mul_nonneg_right (Real.one_le_exp_iff.mp e) bp
  have upper:Real.log B≤B/1000:=by
    have t:=Real.log_le_sub_one_of_pos (div_pos bp (by norm_num:(0:ℝ)<10^5))
    rw [Real.log_div bp.ne' (by norm_num),Real.log_pow] at t
    linarith only [t,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10),b]
  have e:w.E≤1/1000:=by
    have q:=Real.log_le_log (Real.exp_pos (B*w.E)) (cut.trans top)
    rw [Real.log_exp] at q
    apply (mul_le_mul_iff_right₀ bp).mp;nlinarith only [q,upper]
  have off:=normalized_cold c b ht.1 (abs_le.mp h).2 e
  have cold:weights B f w 2≤Reset.ε₀:=by
    apply (mul_le_mul_iff_right₀ bp).mp;dsimp only [Reset.ε₀];nlinarith only [off,b]
  have left:weights B f w 0≤Reset.ε₀:=(launch_pivot c.aa.1 site cut big).2.2 selected.1
  exact Reset.four c bp.le noise pitch θ delta scale ⟨by linarith only [en],e⟩ ht ⟨by linarith only [(abs_le.mp h).1],(abs_le.mp h).2⟩ ⟨left,selected,cold⟩
lemma reset_live {B T:ℝ} {f:Frame} {w:State} (big:100≤T) (F:Reset.Returning B f w)
    (start:18/100≤weights B f w 1) (i:ℕ) (il:i<4):∃a,1/(1+100*T)≤weights B f (orbit B f w i) a:=by
  have small:1/(1+100*T)≤18/100:=by rw [div_le_iff₀ (by linarith only [big]:0<1+100*T)];linarith only [big]
  interval_cases i
  · exact ⟨1,small.trans start⟩
  · exact ⟨0,small.trans ((by norm_num [Reset.ε₀]:(18/100:ℝ)≤1-Reset.ε₀).trans F.first₁.1)⟩
  · exact ⟨1,small.trans ((by norm_num [Reset.ε₀]:(18/100:ℝ)≤1-Reset.ε₀).trans F.middle.2.1)⟩
  · exact ⟨0,small.trans ((by norm_num [Reset.ε₀]:(18/100:ℝ)≤1-Reset.ε₀).trans F.first₃.1)⟩
end LogisticUniformCollision.Balanced
