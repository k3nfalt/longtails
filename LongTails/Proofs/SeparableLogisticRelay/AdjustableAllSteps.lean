import LongTails.Proofs.SeparableLogisticRelay.AdjustableHard
import LongTails.Proofs.SeparableLogisticRelay.AdjustableColdJoin
import LongTails.Proofs.SeparableLogisticRelay.AdjustableHotJoin
import LongTails.Proofs.SeparableLogisticRelay.ThermalInteriorHard
namespace LogisticUniformCollision.Adjustable
open Real LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs SeparableLogisticExecution
set_option exponentiation.threshold 1024 in
lemma all_steps {p:Params} (hn':(p.n:ℕ)=3) {c H η:ℝ} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (rate:0<η)
    (scale:p.ε*H^2=1) (hp:0<H) (cg:c=(p.R/p.γ)^2) (deep:10^10*exp (2*10^31)≤log H)
    (hc:H≤c) (high:c≤H^2/exp 100) (t:ℕ) (price:t≤⌊c*H/10^97⌋₊):
    ∃ I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  let B:=η*p.R^2/3
  let g:=p.γ/p.R
  have bp:0<B:=div_pos (mul_pos rate (sq_pos_of_pos rp)) (by norm_num)
  have step:3*B=η*p.R^2:=by dsimp only [B];ring
  have cp:0<c:=hp.trans_le hc
  have scaleg:c*g^2=1:=by rw [cg];dsimp only [g];field_simp
  have gg:0<g:=div_pos gp rp
  have rg:p.R*g=p.γ:=by dsimp only [g];field_simp
  have ec:1≤exp (100:ℝ):=one_le_exp_iff.mpr (by norm_num)
  have cap:c≤H^2:=high.trans (div_le_self (sq_nonneg H) ec)
  have large:10^12≤log H:=by linarith only [deep,add_one_le_exp (2*10^31:ℝ)]
  have HH:(2:ℝ)^640≤H:=by
    apply (log_le_log_iff (by norm_num) hp).mp
    rw [log_pow];norm_num only [Nat.cast_ofNat];linarith only [log_two_lt_d9,large]
  have hH:10^120≤H:=by linarith only [HH]
  have hn:((t:ℕ):ℝ)≤c*H/10^97:=(by exact_mod_cast price : (t:ℝ)≤(⌊c*H/10^97⌋₊:ℕ)).trans (Nat.floor_le (by positivity))
  by_cases cool:10^28*B≤c
  · exact cold_data hn' rp gp ep hp cg HH hc cool bp step scale t hn
  by_cases mid:10^34*B≤c*log H
  · have hsq:H^2≤H^4:=pow_le_pow_right₀ (by linarith only [hH]) (by norm_num)
    obtain ⟨I,fail⟩:=ShortSeed.hard hn' rp gp ep cg scale hH deep hc (cap.trans hsq) (le_of_not_ge cool) mid step
    exact ⟨I,fail t (Nat.le_floor (by nlinarith only [hn,mul_pos cp hp]))⟩
  have av:2000*log H≤B*(equipment/c):=by
    rw [←mul_div_assoc,le_div_iff₀ cp];dsimp only [equipment];nlinarith only [lt_of_not_ge mid,bp]
  by_cases seam:(200*(B*(equipment/c)))^2000≤H
  · obtain ⟨D,md,rd,live⟩:=hard hn' (by linarith only [large]) hp hc cap av seam scale.le rp gg rg scaleg step
    exact ⟨⟨D,md,rd⟩,live t price⟩
  have hot:exp 1000*c*log c≤B:=by
    by_contra! fail;exact seam (hot_threshold bp hp cp large cap fail.le)
  exact hot_data hn' (by linarith only [large,log_le_log hp hc]) hp hc scale high bp hot rp gg rg scaleg step t hn
end LogisticUniformCollision.Adjustable
