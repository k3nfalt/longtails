import LongTails.Proofs.SeparableLogisticIsotonic.CalendarCutRatio
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarComparison
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarAlternative
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarResult
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
noncomputable section
open CalendarNumbers CalendarSource LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma power {P:ℝ} (pp:0≤P):(pitch P)^2=P^(2/3:ℝ):=by
  unfold pitch
  rw [←Real.rpow_natCast,←Real.rpow_mul pp]
  norm_num

lemma priceForm {s H ε z:ℝ} (ep:0<ε) (hp:0<H) (zp:0<z) (d:ℕ):
    (s/(H*ε)/2^(3*d))/(2^24*z^4868)=s/((2:ℝ)^(3*d+24)*z^4868*H*ε):=by
  rw [pow_add]
  field_simp

lemma hard {p:Params} {z P:ℝ} (X:Window (p.n:ℝ) P p.ε z) (low:8589934592*z≤P)
    (cap:P≤z^2) (ex:P=(p.R/p.γ)^2) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    {η:ℝ} (step:0<η) {T:ℕ} :
    let k:=passes z P
    let u:=P-spare z P
    let Xc:=fun s:ℝ=>s/(scale (p.n:ℝ) s p.ε*p.ε)
    T≤⌊max (Xc P/2^(3*k)) (Xc u/8)/(2^24*z^4868)⌋₊ →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  intro k u Xc fund
  have zp:0<z:=by linarith only [X.large]
  have ep:=X.acc
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  obtain ⟨dp,_,uf,k1,kcap,kcash⟩:=prices X.large low
  have source:u≤P:=sub_le_self _ dp.le
  have half:4294967296*z≤P:=by linarith only [low,zp.le]
  have src:Window (p.n:ℝ) u p.ε z:={X with floor:=uf,top:=source.trans X.top}
  have hp(s:ℝ)(sv:2147483648*z≤s):0<scale (p.n:ℝ) s p.ε:=
    X.pop.trans_le (Balance.crossing n1 (by linarith only [sv,X.large]:1≤s) ep).1
  rcases le_total (Xc u/8) (Xc P/2^(3*k)) with old|shift
  · rw [max_eq_left old] at fund
    change T≤⌊(P/(scale (p.n:ℝ) P p.ε*p.ε)/2^(3*k))/(2^24*z^4868)⌋₊ at fund
    rw [priceForm ep (hp _ X.floor) zp k] at fund
    exact CalendarResult.realized X le_rfl X.top ex (priced X le_rfl half cap k1 kcap kcash) he rp yp step fund
  · rw [max_eq_right shift] at fund
    change T≤⌊u/(scale (p.n:ℝ) u p.ε*p.ε)/8/(2^24*z^4868)⌋₊ at fund
    rw [show (8:ℝ)=2^(3*1:ℕ) by norm_num,priceForm ep (hp _ uf) zp 1] at fund
    have ds:((1:ℕ):ℝ)≤z/100:=by push_cast;linarith only [X.large]
    have c':discounted z u 1+spare z P≤P:=by
      have lower:= (coin X.large uf (k:=1) le_rfl ds).2
      change discounted z u 1+32≤P-spare z P at lower
      linarith only [lower]
    exact CalendarResult.realized src source X.top ex (priced src source half cap (d:=1) le_rfl ds c') he rp yp step fund

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
