import LongTails.Proofs.SeparableLogisticRelay.VariableThermalFromZero
import LongTails.Proofs.SeparableLogisticRelay.AdjustableHard
namespace LogisticUniformCollision.Adjustable
open Real Set Param Replay _root_.LogisticUniformCollision.Balanced LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticMixedData LongTails.Proofs.SeparableLogisticExecution

lemma variable_hard {p:Params} (hn:(p.n:ℕ)=3) {c F B g η:ℝ} (cp:0<c) (bp:0<B) (ep:0<p.ε) (fp:0<F)
    (deep:10^10*exp (2*10^31)≤log c) (burn:2000*log c≤B*(equipment/c)) (poly:(200*(B*(equipment/c)))^2000≤c)
    (risk:p.ε*c^2≤1) (slow:F≤log c) (delay:16384≤log F)
    (rp:0<p.R) (gp:0<g) (rg:p.R*g=p.γ) (cg:c*g^2=1) (step:3*B=η*p.R^2):
    ∃d:Instance p,∀ z ≤ ⌊c^2*log F/10^52⌋₊, p.ε<loss d.val ((stoppedStep d.val η)^[z] 0):=by
  let v:=B*(equipment/c);let κ:=thermostat c v;let j:=depth c;let M:=total (periods c equipment)
  let k:=pitch M κ v;let f:=fun x=>axes c k (width c equipment x)
  let D:=log c/10000;let δ:=2*equipment/c
  have lp:10^6≤log c:=by linarith only [deep,add_one_le_exp (2*(10:ℝ)^31)]
  have cp1:1≤c:=by linarith only [lp,log_le_sub_one_of_pos cp]
  have S:Numerics c c B equipment κ j (rounds c):=budget lp cp le_rfl (by nlinarith only [mul_le_mul_of_nonneg_left cp1 cp.le]) burn poly
  have vp:1≤v:=by change 2000*log c≤v at burn;linarith only [lp,burn]
  have big:10^160≤c:=by have p:10^160*v^30≤c:=(power_budget vp poly).1;nlinarith only [p,one_le_pow₀ (n:=30) vp]
  have pos:0<δ:=by dsimp only [δ,equipment];positivity
  have slope:c*δ=2*10^40:=by dsimp only [δ,equipment];field_simp
  have id:v*c=B*10^40:=by dsimp only [v,equipment];field_simp
  have du:δ≤1/100:=by dsimp only [δ,equipment];apply (div_le_iff₀ cp).mpr;linarith only [big]
  obtain ⟨_,_,temp,_,_,_,_,_,_,_,bill⟩:=Wide.Variable.supplies cp bp vp id slope pos deep burn poly
  have dpos:0<D:=by dsimp only [D];linarith only [lp]
  have logf:log F≤2*log D:=by
    have ba:=log_le_log fp slow
    have logD:log D=log (log c)-log 10000:=log_div (by linarith only [lp]) (by norm_num)
    linarith only [logD,ba,delay,show log (10000:ℝ)≤36 by rw [show (10000:ℝ)=10^4 by norm_num,log_pow,Nat.cast_ofNat];linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]]
  have klo:log D/(2000*δ)≤(Wide.duration D δ:ℝ):=(Wide.duration_bound pos du (by linarith only [logf,delay]) dpos (div_mul_cancel₀ D pos.ne')).2.2.1
  have k:c*log F/10^45≤(Wide.duration D δ:ℝ):=by
    apply le_trans _ klo;apply (le_div_iff₀ (by positivity)).mpr;nlinarith only [logf,congrArg (fun x:ℝ=>x*log F) slope,delay]
  have m:c/(2*10^5)≤(rounds c:ℝ):=by have g:=Nat.lt_floor_add_one (c/10^5);change c/10^5<(rounds c:ℝ)+1 at g;linarith only [g,big]
  have cost:⌊c^2*log F/10^52⌋₊≤rounds c*Wide.duration D δ:=by
    apply Nat.floor_le_of_le;rw [Nat.cast_mul]
    have z:=mul_le_mul m k (by positivity [show 0≤log F by linarith only [delay]]) (Nat.cast_nonneg (rounds c))
    nlinarith only [z,mul_nonneg (sq_nonneg c) (show 0≤log F by linarith only [delay])]
  have den:0<1+100*B*exp (D/100+1):=by positivity
  have miss:3*p.ε<1/(1+100*B*exp (D/100+1)):=by
    rw [lt_div_iff₀ den];nlinarith only [mul_lt_mul_of_pos_left bill ep,risk]
  have ms:100≤M:=(phase_size S.large S.room).1
  have kr:(pitch M κ v)∈Icc (5/4:ℝ) (13/10):=(size ms S.stiff S.phase vp S.e).1
  obtain ⟨x,path⟩:=variable_run cp bp deep burn poly
  obtain ⟨dp,du,cd,_,_⟩:=interval S.large S.room x
  obtain ⟨hm,hs,_,mg,rad⟩:=data hn cd dp du kr rp gp rg cg
  refine ⟨⟨observations hn (lift (f x)),mg,rad⟩,?_⟩
  apply Physical.pulse_misses hn (f x) B η rp step hm hs.le
  intro z bound
  obtain ⟨i,active⟩:=path z (bound.trans cost)
  exact ⟨i,miss.trans_le active⟩

end LogisticUniformCollision.Adjustable
