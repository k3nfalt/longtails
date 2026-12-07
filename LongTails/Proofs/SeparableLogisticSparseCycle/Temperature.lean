import LongTails.Proofs.SeparableLogisticSparseCycle.Replay
import LongTails.Proofs.SeparableLogisticAlternatingStart.Temperature

open LongTails.Proofs.SeparableLogisticSeededStart (grid labelMap)
open LongTails.Proofs.SeparableLogisticObtuse
open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticSimplexWitness
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticPairedClock.Steps
namespace LongTails.Proofs.SeparableLogisticSparseCycle

set_option maxHeartbeats 1200000 in
lemma allSteps {p:Params} {r m:ℕ} (ml:0 < m)(rr:2 ≤ r)(N:(p.n:ℕ)=r+3*m)
    (rp:0 < p.R)(gp:0 < p.γ) {s a c σ Q:ℝ}(price:(p.R/p.γ)^2=c)
    (G:Matrix (Fin r) (Fin r) ℝ)(net:Network G a s)(ha:0 < a)(au:a ≤ 1)(sl:9/10 ≤ s)(su:s ≤ 1)
    (se:σ=c-(r:ℝ)/s)(sp:256 ≤ σ)(room:1024*(r:ℝ) ≤ m*σ)
    (qp:1024 ≤ Q)(aff:4 ≤ a*Q)(nq:1024*(p.n:ℝ) ≤ Q)(sq:64*σ ≤ Q)
    (ep:0 < p.ε)(eu:p.ε < Real.log 2)(risk:(p.n:ℝ)*p.ε*Q^12 ≤ 1)
    (cal:List (Fin r))(tq:(cal.length:ℝ)+4 ≤ Q)(u:Fin r→ℝ)(un:∀i,0 ≤ u i)
    (us:(∑i,u i) ≤ 1/131072)(ready:pivots G (2*(1/Q^2)) cal u)(B:ℝ)(bp:0 < B):
    ∃I:Instance p,∀j ≤ cal.length,p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  let g:=p.γ/p.R
  have hg:0 < g:=div_pos gp rp
  have scale:p.R*g=p.γ:=by dsimp [g];field_simp
  have cg:c*g^2=1:=by rw [←price];dsimp [g];field_simp
  have spos:0 < s:=by linarith only [sl]
  have sig:0 < σ:=by linarith only [sp]
  have nn:(p.n:ℝ)=(r:ℝ)+3*(m:ℝ):=by exact_mod_cast N
  have r0:(2:ℝ) ≤ r:=by exact_mod_cast rr
  have m1:(1:ℝ) ≤ m:=by exact_mod_cast ml
  have gg:g^2 ≤ 1/64:=by
    have c64:64 ≤ c:=by linarith only [sp,se,show 0 ≤ (r:ℝ)/s by positivity]
    nlinarith only [cg,mul_le_mul_of_nonneg_right c64 (sq_nonneg g)]
  apply allStepsOfHot (k:=(p.n:ℕ)-1) (by omega) (by omega) hg gg rp scale ep eu qp (by linarith only [tq]) risk _ B bp
  intro B hot
  let δ:=1/Q^2
  let V:=(a/4)*δ/4
  let d:=Real.exp (-(B*V))
  let q:=⌊σ/32⌋₊
  let T:=2*q
  let M:=(m:ℝ)*(2*(q:ℝ)+1)
  have eq:M=(m:ℝ)*((T:ℝ)+1):=by dsimp [M,T];push_cast;ring
  obtain ⟨low,high,Mp,rM,M8⟩:=grid sp m1 room
  change (m:ℝ)*σ/32 ≤ M at low
  have M10:10 ≤ M:=by
    have q8:8 ≤ q:=Nat.le_floor (by linarith only [sp])
    have q8':(8:ℝ) ≤ q:=by exact_mod_cast q8
    dsimp only [M];nlinarith only [q8',mul_le_mul_of_nonneg_right m1 (show 0 ≤ 2*(q:ℝ)+1 by positivity)]
  have reserve:1/2048 ≤ M*(1/(64*σ)):=by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    nlinarith only [low,mul_le_mul_of_nonneg_right m1 sig.le]
  have q0:0 < Q:=by linarith only [qp]
  have q1:1 ≤ Q:=by linarith only [qp]
  have b1:1 ≤ B:=(one_le_pow₀ q1).trans hot
  have b0:0 < B:=by linarith only [b1]
  have nq':(p.n:ℝ) ≤ Q:=by linarith only [nq,nn,r0,m1]
  have rq:(r:ℝ)+2 ≤ Q:=by linarith only [nq,nn,r0,m1]
  have Tq:(T:ℝ) ≤ Q:=by
    have z:=Nat.floor_le (by positivity:0 ≤ σ/32)
    dsimp only [T,q];push_cast;linarith only [z,sq,sp]
  have qsq:Q ≤ Q^2:=by nlinarith only [mul_le_mul_of_nonneg_right q1 q0.le]
  have dp:0 < δ:=by dsimp [δ];positivity
  have dmini:δ ≤ 1/1048576:=by
    have qs:=pow_le_pow_left₀ (by norm_num:0 ≤ (1024:ℝ)) qp 2
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [qs])
  have dv:2*V ≤ δ:=by dsimp only [V];nlinarith only [mul_le_mul_of_nonneg_right au dp.le,dp]
  have gap:δ ≤ 1/(64*σ):=one_div_le_one_div_of_le (by positivity) (sq.trans qsq)
  have warm:1/(64*σ) ≤ 1/(16*σ):=one_div_le_one_div_of_le (by positivity) (by linarith only [sp])
  obtain ⟨temp,d0,cost,scl,err,start,es,eg⟩:=LongTails.Proofs.SeparableLogisticAlternatingStart.heat qp aff au hot cal.length r tq rq
  have small:1/2+(cal.length:ℝ)*(Real.log (2/δ)/B/δ) ≤ 1:=by
    apply (mul_le_mul_iff_left₀ dp).mp
    rw [show (1/2+(cal.length:ℝ)*(Real.log (2/δ)/B/δ))*δ=δ/2+(cal.length:ℝ)*(2*Real.log (2/δ)/B)/2 by field_simp]
    have cs:=(le_min_iff.mp (le_min_iff.mp (le_min_iff.mp cost).2).2).1
    change (cal.length:ℝ)*(2*Real.log (2/δ)/B) ≤ δ at cs
    linarith only [cs]
  obtain ⟨z,zn,zs,tr⟩:=inverse net.unit net.floor (fun i=>net.row i ▸ net.slack) net.bounded b0 dp net.angle
    (show δ ≤ 1 by linarith only [dmini]) (by norm_num:(1/131072:ℝ) ≤ 1/2) scl cal u u ready un un us 1
      (by simp) le_rfl small
  have zsum:(∑i,z i) ≤ 1/64:=by linarith only [zs]
  have off(i j:Fin r)(ne:j≠i):G i j ≤ 0:=(net.floor i j ne).trans (neg_nonpos.mpr net.angle)
  have ps:=laplacian net.symmetric off net.row net.slack
  obtain ⟨x,E,F,h,gram,ee,ff,ef,hh,eh,fh,hx,ex,fx⟩:=frameThree (by omega:r+3 ≤ (p.n:ℕ)) G ps
  let : Nonempty (Fin r):=⟨⟨0,by omega⟩⟩
  obtain ⟨K⟩:=LongTails.Proofs.SeparableLogisticSeededStart.hardwareOfGram x E F h z m1 (by simpa using (show (1:ℝ) ≤ r by linarith only [r0])) sl su
    (fun i j ne=>(gram i j).le.trans (off i j ne)) (fun i=>by simpa only [gram] using net.row i)
    ee ff hh ef eh fh ex fx hx zn zsum σ (by simpa using se) sp low high (by simpa using rM) M8
  have kprice:‖K.V‖=p.R/p.γ:=by nlinarith only [K.price,price,norm_nonneg K.V,div_pos rp gp,sq_nonneg (‖K.V‖-p.R/p.γ)]
  have sz(i):‖x i‖=1:=by
    have g:=gram i i
    rw [net.unit,real_inner_self_eq_norm_sq] at g
    nlinarith only [g,norm_nonneg (x i),sq_nonneg (‖x i‖-1)]
  obtain ⟨v⟩:=labelMap N
  have heat0:=temp ((T:ℝ)*(p.n:ℝ)) (1/(16*σ)) (by positivity) (by simpa [pow_two] using mul_le_mul Tq nq' (by positivity) q0.le) ((dv.trans gap).trans warm)
  have kq:3*(m:ℝ) ≤ Q:=by linarith only [nq',nn,r0]
  have cold:=temp (3*(m:ℝ)) (1/(64*σ)) (by positivity) (kq.trans qsq) (dv.trans gap)
  have most:=temp ((3*(m:ℝ))*cal.length) (1/(64*σ)) (by positivity) (by simpa [pow_two] using mul_le_mul kq (show (cal.length:ℝ) ≤ Q by linarith only [tq]) (by positivity) q0.le) (dv.trans gap)
  have dδ:d ≤ δ:=d0.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith only [sq_nonneg Q]))
  have dr:d ≤ 1/(32768*(r:ℝ)):=d0.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith only [qsq,nq,nn,m1]))
  have large10:(5:ℝ) ≤ Q^10:=(show (5:ℝ) ≤ 1024^10 by norm_num).trans (pow_le_pow_left₀ (by norm_num) qp 10)
  have acc:(p.n:ℝ)*p.ε < δ/4:=by
    rw [show (12:ℕ)=2+10 by rfl,pow_add] at risk
    have ne:0 < (p.n:ℝ)*p.ε:=by positivity
    have g:=mul_le_mul_of_nonneg_left large10 (mul_nonneg ne.le (sq_nonneg Q))
    dsimp only [δ];field_simp;nlinarith only [risk,g,mul_pos ne (sq_pos_of_pos q0)]
  apply stoppedTrace K v rp gp kprice sz ml net b0.le sl su sp eq high M10 reserve gram zn tr un us heat0 ((dδ.trans gap).trans warm)
    err start _ _ (most.trans (le_min (dδ.trans gap) dr)) (by linarith only [acc,dmini]) _
  · intro t ht;have h:=es t;simp only [Fintype.card_fin]
    change d+(1+(r:ℝ)*B)*err t+(r:ℝ)*Real.exp (-(B*a*δ/4)) ≤ err (t+1) at h
    have thermal:=Real.exp_le_exp.mpr (show -(B*(a*δ/2)) ≤ -(B*a*δ/4) by nlinarith only [mul_nonneg (mul_nonneg b0.le ha.le) dp.le])
    nlinarith only [h,cold,mul_le_mul_of_nonneg_left thermal (Nat.cast_nonneg r)]
  · intro t ht
    have rb:(r:ℝ) ≤ B:=by
      have hh:=pow_le_pow_right₀ q1 (show 1 ≤ 8 by decide);rw [pow_one] at hh;linarith only [hot,hh,rq]
    have erb:(r:ℝ)*err t ≤ δ/8:=by
      by_cases p:0 ≤ err t
      · exact (mul_le_mul_of_nonneg_right rb p).trans (eg t ht).1
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge p)).trans (by positivity)
    linarith only [dmini,erb]
  · intro t ht;linarith only [acc,(eg t ht.le).1,dp]
end LongTails.Proofs.SeparableLogisticSparseCycle
