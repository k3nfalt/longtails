import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.EmpiricalExecution
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.EmpiricalLeaf
import LongTails.Proofs.SeparableLogisticIsotonic.CutBudgetComparison

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutCalendarTransfer
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep CutTree
lemma discountedScale {n z Z C ε D:ℝ} {d:ℕ} (X:CalendarDepth.Window n C ε z Z d)
    (low:17179869184*((2:ℝ)^d)^2*Z≤C) (dmin:16≤D) (dmax:256*D≤C):
    scale n (C-D) ε≤(2:ℝ)^25*(C+4)^5*Real.exp (2^26*(D/Real.sqrt C)*(Z*Real.sqrt Z)/C)*scale n C ε:=by
  obtain ⟨nn,cover,room,_⟩:=deepInputs X low
  have virtual:=(CalendarDepth.basic X).2.2.2.2.2.2.2
  have cp:0<C:=by linarith only [dmin,dmax]
  exact physical virtual nn cover room dmin dmax (by rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr cp).ne'])

lemma octic {A P Z D:ℝ} (big:1≤A) (price:A^894≤P) (width:Z≤2*A^600) (_zp:0≤Z)
    (delta:D≤(2:ℝ)^100*A^440) (dn:0≤D):
    (2:ℝ)^26*(D/Real.sqrt P)*(Z*Real.sqrt Z)/P≤2^128/A:=by
  have ap:=zero_lt_one.trans_le big
  have pp:0<P:=(pow_pos ap _).trans_le price
  have rootP : A^447≤Real.sqrt P:=by
    apply (Real.le_sqrt (pow_nonneg ap.le _) pp.le).mpr
    convert price using 1;ring
  have rootZ:Real.sqrt Z≤2*A^300:=by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [width, pow_nonneg ap.le 600,show (A^300)^2=A^600 by ring]
  rw [div_le_div_iff₀ pp ap]
  have root_pos:=Real.sqrt_pos.mpr pp
  rw [show 2^26*(D/Real.sqrt P)*(Z*Real.sqrt Z)*A=2^26*(D*(Z*Real.sqrt Z)*A)/Real.sqrt P by ring,
      div_le_iff₀ root_pos]
  have upper:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul width rootZ (Real.sqrt_nonneg _) (by positivity)) dn) ap.le
  have lower:=mul_le_mul price rootP (pow_nonneg ap.le _) pp.le
  have cap:=mul_le_mul_of_nonneg_right delta (show 0≤(2*A^600*(2*A^300))*A by positivity)
  nlinarith only [upper,cap,lower]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CutCalendarTransfer

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
open CalendarDepth
set_option exponentiation.threshold 2000
set_option maxRecDepth 8192
lemma octicShape {s P:ℝ} (big:(2:ℝ)^110≤s) (bottom:s^894≤P) (top:P≤2^89*s^894):
    let A:=2*s
    let Z:=2*s^600
    let F:ℝ:=2^95*A^440
    2^110≤A ∧ A^550≤Z ∧ Z≤4*A^600 ∧ P≤2^82*A^894 ∧
    128≤F ∧ F≤128*Z ∧ 17179869184*((2:ℝ)^6)^2*Z≤P ∧
    16≤64*F ∧ 256*(64*F)≤P ∧
    (2:ℝ)^26*(64*F/Real.sqrt P)*(Z*Real.sqrt Z)/P≤2^569/s:=by
  dsimp only
  have s1:1≤s:=by linarith only [big]
  have sp:=zero_lt_one.trans_le s1
  have pw (i j:ℕ)(h:i≤j):s^i≤s^j:=pow_le_pow_right₀ s1 h
  have hg:(2:ℝ)^550≤s^50:=by
    have high:=pow_le_pow_left₀ (by norm_num) big 5
    exact (by convert high using 1;norm_num [←pow_mul] : (2:ℝ)^550≤s^5) |>.trans (pw 5 50 (by decide))
  have prod (i j:ℕ): s^(i+j)=s^i*s^j:=pow_add s i j
  have up:s^550*2^550≤s^600:=by simpa only [←prod] using mul_le_mul_of_nonneg_left hg (pow_nonneg sp.le 550)
  have up2:s^440*2^550≤s^600:=by
    exact (mul_le_mul_of_nonneg_right (pw 440 550 (by decide)) (by positivity)).trans up
  have dp:(2:ℝ)^110*s^600≤s^894:=by
    have more:(2:ℝ)^110≤s^294:=big.trans (by simpa only [pow_one] using pw 1 294 (by decide))
    simpa only [←prod] using mul_le_mul_of_nonneg_right more (pow_nonneg sp.le 600)
  have sharp:=CutCalendarTransfer.octic (P:=P) (Z:=2*s^600) (D:=64*(2^95*(2*s)^440)/2^441)
    s1 bottom le_rfl (by positivity) (by rw [mul_pow];ring_nf;rfl) (by positivity)
  have spin:0<Real.sqrt P:=Real.sqrt_pos.mpr ((pow_pos sp 894).trans_le bottom)
  refine ⟨by linarith only [big],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_pow];nlinarith only [up,pow_nonneg sp.le 600]
  · rw [mul_pow];nlinarith only [pow_nonneg sp.le 600]
  · rw [mul_pow];nlinarith only [top,pow_nonneg sp.le 894]
  · rw [mul_pow];nlinarith only [one_le_pow₀ (n:=440) s1]
  · rw [mul_pow];nlinarith only [up2,pow_nonneg sp.le 440]
  · nlinarith only [dp,bottom,pow_nonneg sp.le 600]
  · rw [mul_pow];nlinarith only [one_le_pow₀ (n:=440) s1]
  · rw [mul_pow];nlinarith only [up2,dp,bottom,pow_nonneg sp.le 440]
  · convert mul_le_mul_of_nonneg_left sharp (show (0:ℝ)≤2^441 by positivity) using 1 <;> ring

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
open CalendarDepth
lemma relativeToFloor {p:Params} {P z Z Q g E:ℝ} {d:ℕ} {T:ℕ} (Y:Window (p.n:ℝ) P p.ε z Z d)
    (ex:P=(p.R/p.γ)^2) (qp:0<Q) (gp:0<g) (epos:0<E)
    (physical:g≤2^25*(P+4)^5*E*scale (p.n:ℝ) P p.ε) (bill:1/(Q*g*p.ε)≤(T:ℝ)+1):
    ((OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)):ℝ)≤
      (2:ℝ)^63*P*(P+4)^5*Q*E*((T:ℝ)+1):=by
  let h:=scale (p.n:ℝ) P p.ε
  let X:=P/(h*p.ε)
  have cp:0<P:=by linarith only [(basic Y).1,(basic Y).2.2.2.2.2.1]
  have hp:0<h:=mul_pos (pow_pos (by norm_num) _) Y.pop
  have ep:=Y.acc
  have result:=CalendarDepth.comparison Y
  change 1≤X ∧ 1+(p.n:ℝ)*P+X≤4*X ∧ _ at result
  have ceil:=((Nat.cast_le (α:=ℝ)).mpr (CutBudgetComparison.upper (p:=p) P ex)).trans (Nat.ceil_lt_add_one (by positivity)).le
  change ((OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)):ℝ)≤2^35*(1+(p.n:ℝ)*P+X)+1 at ceil
  have tag:((OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)):ℝ)≤2^38*X:=by linarith only [result.1,result.2.1,ceil]
  have ratio:X≤2^25*P*(P+4)^5*Q*E*(1/(Q*g*p.ε)):=by
    dsimp only [X];rw [mul_one_div,div_le_div_iff₀ (mul_pos hp ep) (mul_pos (mul_pos qp gp) ep)]
    nlinarith only [mul_le_mul_of_nonneg_right physical (mul_nonneg (mul_pos cp qp).le ep.le)]
  have lifted:=mul_le_mul_of_nonneg_left bill (by positivity:0≤2^25*P*(P+4)^5*Q*E)
  have endp:=tag.trans (mul_le_mul_of_nonneg_left (ratio.trans lifted) (by positivity))
  convert endp using 1;ring
lemma conditionalOctic {p:Params} {s P z:ℝ} (run:SingleCompiler (2*s))
    (big:(2:ℝ)^110≤s) (bottom:s^894≤P) (top:P≤2^89*s^894)
    (Y:Window (p.n:ℝ) P p.ε z (2*s^600) 6) (ex:P=(p.R/p.γ)^2) (he:p.ε<Real.log 2)
    (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η):
    let Z:=2*s^600
    let F:ℝ:=2^95*(2*s)^440
    let Q:ℝ:=2^(2^6+20:ℕ)*Z^(200*10^6+8*(2^6-1):ℕ)
    let T:=⌊1/(Q*scale (p.n:ℝ) (P-(2:ℝ)^6*F) p.ε*p.ε)⌋₊
    (∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0)) ∧
    ((OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)):ℝ)≤
      (2:ℝ)^63*P*(P+4)^5*Q*Real.exp (2^569/s)*((T:ℝ)+1):=by
  intro Z F Q T
  rcases octicShape big bottom top with ⟨ab,zw,zu,pu,fl,fu,large,dlo,dhi,e⟩
  have eq:(2:ℝ)^6=64:=by norm_num
  have hp:0<scale (p.n:ℝ) P p.ε:=mul_pos (pow_pos (by norm_num) _) Y.pop
  have epos:= Real.exp_pos (2^569/s)
  have zp:0<Z:=by dsimp only [Z];positivity
  have qp:0<Q:=mul_pos (pow_pos (by norm_num) _) (pow_pos zp _)
  have pp:0<P:=(pow_pos (by linarith only [big]:0<s) _).trans_le bottom
  exact ⟨suppliedHard Y large fl fu (fun _ _ x y v a=>leafFromCompiler run ab zw zu pu x y v a) ex he rp yp step (T:=T) le_rfl,
    relativeToFloor Y ex qp (mul_pos (pow_pos (by norm_num) _) Y.pop) epos
      (by rw [eq];apply (CutCalendarTransfer.discountedScale Y large dlo dhi).trans
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) (by positivity)) hp.le)
      (Nat.lt_floor_add_one _).le⟩
end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
lemma atOctic {n ε s P:ℝ} (big:(2:ℝ)^110≤s) (bottom:s^894≤P) (top:P≤2^89*s^894)
    (np:0<n) (logn:s^600=Real.log n) (precision:ε=1/n^8):
    CalendarDepth.Window n P ε (s^600) (2*s^600) 6:=by
  have s1:1≤s:=by linarith only [big]
  have pos:=zero_lt_one.trans_le s1
  have S:s≤s^600:=by simpa only [pow_one] using pow_le_pow_right₀ s1 (by decide:1≤600)
  have h:=octicShape big bottom top
  have price:=h.2.2.2.2.2.2.1
  have gas:(2:ℝ)^110*s≤s^600:=by
    have u:(2:ℝ)^110≤s^599:=big.trans (by simpa only [pow_one] using pow_le_pow_right₀ s1 (by decide:1≤599))
    simpa only [←pow_succ] using mul_le_mul_of_nonneg_right u pos.le
  have head:(2:ℝ)^89*s^894≤(s^600)^4:=by
    have u:(2:ℝ)^89≤s^1506:=by linarith only [big,show s≤s^1506 by simpa only [pow_one] using pow_le_pow_right₀ s1 (by decide:1≤1506)]
    rw [←pow_mul];convert mul_le_mul_of_nonneg_right u (pow_nonneg pos.le 894) using 1;ring
  refine ⟨by linarith only [big,S],np,logn,by rw [precision];positivity,?_,?_,?_,?_,?_,?_⟩
  · rw [precision,one_div,Real.log_inv,Real.log_pow,←logn];norm_num;ring
  · nlinarith only [pow_nonneg pos.le 600]
  · norm_num; linarith
  · rw [Real.log_mul (by norm_num) (pow_ne_zero _ pos.ne'),Real.log_pow];push_cast
    linarith only [Real.log_le_sub_one_of_pos pos,Real.log_two_lt_d9,gas,big]
  · nlinarith only [price,pow_nonneg pos.le 600]
  · exact (top.trans head).trans (by nlinarith only [pow_nonneg (pow_nonneg pos.le 600) 4])
end
end LogisticRenewal.PilotLedger.Snapshot
