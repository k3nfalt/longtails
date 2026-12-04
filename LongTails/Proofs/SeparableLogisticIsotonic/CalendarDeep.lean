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

lemma priceForm {s H ε z:ℝ} (ep:0<ε) (hp:0<H) (zp:0<z) (d k:ℕ):
    (s/(H*ε)/2^(3*d))/(2^k*z^4868)=s/((2:ℝ)^(3*d+k)*z^4868*H*ε):=by
  rw [pow_add]
  field_simp

attribute [local instance] Bank.ng Bank.ip Bank.fd Bank.ft Bank.di

def Realizes (p:Params) (m z P η:ℝ) (T k:ℕ):Prop:=
  ∀ {v:ℝ} {d:ℕ}, Window m v p.ε z → v≤P →
    (let h:=scale m v p.ε
     let V:=(z^8)^3*(CalendarNumbers.root h z)^2
     ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤P ∧ CutTree.W (131072*h) v≤(2:ℝ)^(3*d+24)*z^4868*B.trace.length) →
    T≤⌊v/((2:ℝ)^(3*d+k)*z^4868*scale (p.n:ℝ) v p.ε*p.ε)⌋₊ →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0)

lemma shiftedAt {p:Params} {m z P F:ℝ} (X:Window m P p.ε z) (low:8589934592*z≤P)
    (cap:P≤z^2) (pay:spare z P≤F) (fee:F≤1024*z) {η:ℝ} {T K:ℕ} (exec:Realizes p m z P η T K)
    (fund:T≤⌊((P-F)/(scale (p.n:ℝ) (P-F) p.ε*p.ε)/8)/(2^K*z^4868)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  let u:=P-F
  have zp:0<z:=by linarith only [X.large]
  have dp:0≤F:=(prices X.large low).1.le.trans pay
  have uf:2147483648*z≤u:=by dsimp only [u];linarith only [low,fee,zp.le]
  have source:u≤P:=sub_le_self _ dp
  have half:4294967296*z≤P:=by linarith only [low,zp.le]
  have src:Window m u p.ε z:={X with floor:=uf,top:=source.trans X.top}
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have hp:=(zero_lt_one.trans_le n1).trans_le (Balance.crossing n1 (by linarith only [uf,X.large]:1≤u) X.acc).1
  change T≤⌊u/(scale (p.n:ℝ) u p.ε*p.ε)/8/(2^K*z^4868)⌋₊ at fund
  rw [show (8:ℝ)=2^(3*1:ℕ) by norm_num,priceForm X.acc hp zp 1 K] at fund
  have ds:((1:ℕ):ℝ)≤z/100:=by push_cast;linarith only [X.large]
  have c':discounted z u 1+spare z P≤P:=by
    have lower:= (coin X.large uf (k:=1) le_rfl ds).2
    change discounted z u 1+32≤P-F at lower
    linarith only [lower,pay]
  exact exec src source (priced src source half cap (d:=1) le_rfl ds c') fund

lemma hard {p:Params} {m z P:ℝ} (X:Window m P p.ε z) (low:8589934592*z≤P)
    (cap:P≤z^2) {η:ℝ} {T K:ℕ} (exec:Realizes p m z P η T K) :
    let k:=passes z P
    let u:=P-spare z P
    let v:=P-min (1024*z/RadixReserve.width z P) (4096*(pitch P)^2)
    let mv:=P-pilotSpare z P
    let Xc:=fun s:ℝ=>s/(scale (p.n:ℝ) s p.ε*p.ε)
    T≤⌊max (Xc P/2^(3*k)) (max (Xc u) (max (Xc mv) (Xc v))/8)/(2^K*z^4868)⌋₊ →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  intro k u v mv Xc fund
  have zp:0<z:=by linarith only [X.large]
  have ep:=X.acc
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  obtain ⟨dp,_,uf,k1,kcap,kcash⟩:=prices X.large low
  have half:4294967296*z≤P:=by linarith only [low,zp.le]
  have hp(s:ℝ)(sv:2147483648*z≤s):0<scale (p.n:ℝ) s p.ε:=
    (zero_lt_one.trans_le n1).trans_le (Balance.crossing n1 (by linarith only [sv,X.large]:1≤s) ep).1
  rcases le_total (max (Xc u) (max (Xc mv) (Xc v))/8) (Xc P/2^(3*k)) with old|shift
  · rw [max_eq_left old] at fund
    change T≤⌊(P/(scale (p.n:ℝ) P p.ε*p.ε)/2^(3*k))/(2^K*z^4868)⌋₊ at fund
    rw [priceForm ep (hp _ X.floor) zp k K] at fund
    exact exec X le_rfl (priced X le_rfl half cap k1 kcap kcash) fund
  · rw [max_eq_right shift] at fund
    have orig:=div_le_self (show 0≤1024*z by positivity) (RadixReserve.positive z P)
    have mid:spare z P≤pilotSpare z P:=by rw [spare_form];exact min_le_left ..
    have both:pilotSpare z P≤min (1024*z/RadixReserve.width z P) (4096*(pitch P)^2):=by
      unfold pilotSpare;rw [←min_assoc];exact min_le_left ..
    rcases le_total (max (Xc mv) (Xc v)) (Xc u) with near|far
    · rw [max_eq_left near] at fund
      exact shiftedAt X low cap le_rfl ((min_le_left _ _).trans orig) exec fund
    · rw [max_eq_right far] at fund
      rcases le_total (Xc v) (Xc mv) with middle|legacy
      · rw [max_eq_left middle] at fund
        exact shiftedAt X low cap mid ((min_le_left _ _).trans orig) exec fund
      · rw [max_eq_right legacy] at fund
        exact shiftedAt X low cap (mid.trans both) ((min_le_left _ _).trans orig) exec fund

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
