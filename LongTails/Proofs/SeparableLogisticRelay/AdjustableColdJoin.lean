import LongTails.Proofs.SeparableLogisticRelay.RelayCoarseTemperature
import LongTails.Proofs.SeparableLogisticThermalAccuracy
namespace LogisticUniformCollision.Adjustable
open Real LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
set_option exponentiation.threshold 1024 in
lemma cold_data {p:Params} (n:(p.n:ℕ)=3) {c H B η:ℝ} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (hp:0<H) (cg:c=(p.R/p.γ)^2)
    (size:(2:ℝ)^640≤H) (hc:H≤c) (bc:10^28*B≤c) (bp:0<B) (rate:3*B=η*p.R^2) (scale:p.ε*H^2=1)
    (t:ℕ) (price:(t:ℝ)≤c*H/10^97):
    ∃ I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  let h:=H/10^26;let e:=1/h^2;let q:Params:={p with ε:=e}
  have hpos:0<h:=div_pos hp (by norm_num)
  have cp:=hp.trans_le hc
  have fine:(2:ℝ)^512≤h:=by change (2:ℝ)^512≤H/10^26;apply (le_div_iff₀ (by norm_num)).mpr;linarith only [size]
  have far:2≤h:=by linarith only [fine]
  have epos:0<e:=one_div_pos.mpr (sq_pos_of_pos hpos)
  have eweak:p.ε≤e:=by
    apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
    have hH:h≤H:=div_le_self hp.le (by norm_num)
    calc _≤p.ε*H^2:=mul_le_mul_of_nonneg_left (by simpa only [pow_two] using mul_self_le_mul_self hpos.le hH) ep.le
         _=1:=scale
  have eu:e<log 2:=by
    have le:e≤1/4:=one_div_le_one_div_of_le (by norm_num) (by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) far] : 4≤h^2)
    linarith only [le,log_two_gt_d9]
  have bound:10^25*max B h≤c:=by
    rw [mul_max_of_nonneg B h (by norm_num)]
    apply max_le
    · nlinarith only [bc,bp]
    · dsimp only [h];nlinarith only [hc,hp]
  have eq:e*h^2=1:=by dsimp only [e];field_simp
  obtain ⟨I,live⟩:=Param.Route.below (p:=q) n rp gp epos eu cg eq fine bp bound rate
  have pay:t≤⌊c*h/10^12⌋₊:=by apply Nat.le_floor;dsimp only [h];nlinarith only [price,mul_pos cp hp]
  exact SeparableLogisticThermalAccuracy.lower eweak t I (live t pay)
end LogisticUniformCollision.Adjustable
