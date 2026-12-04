import LongTails.Proofs.SeparableLogisticRelay.AdjustableScale
import LongTails.Proofs.SeparableLogisticRelay.RelayContactLoss
namespace LogisticUniformCollision.Adjustable
open Real Set Param Replay LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticMixedData LongTails.Proofs.SeparableLogisticExecution
lemma hard {p:Params} (hn:(p.n:ℕ)=3) {H c B η g:ℝ} (ln:10^6≤log H) (hh:0<H) (hc:H≤c) (cu:c≤H^2)
    (av:2000*log H≤B*(equipment/c)) (hv:(200*(B*(equipment/c)))^2000≤H)
    (risk:p.ε*H^2≤1) (rp:0<p.R) (gp:0<g) (rg:p.R*g=p.γ) (cg:c*g^2=1) (step:3*B=η*p.R^2):
    ∃d:Data p,margin d=p.γ ∧ radius d=p.R ∧ ∀z≤⌊c*H/10^97⌋₊,p.ε<loss d ((stoppedStep d η)^[z] 0):=by
  let v:=B*(equipment/c);let κ:=thermostat H v;let j:=depth H;let loops:=rounds c
  let M:=total (periods c equipment);let k:=pitch M κ v;let m:=offset M κ v
  let f:=fun x=>axes c k (width c equipment x);let T:ℝ:=2^j
  have S:Numerics H c B equipment κ j loops:=budget ln hh hc cu av hv
  have vbig:2000≤v:=by change 2000*log H≤v at av;linarith only [av,ln]
  have vp:1≤v:=by linarith only [vbig]
  obtain ⟨pow,_⟩:=power_budget vp hv
  have big:10^160≤H:=by nlinarith only [pow,one_le_pow₀ (n:=30) vp]
  obtain ⟨_,_,tmax,_,duration⟩:=dice big hc
  change T≤H/10^90 at tmax
  have tp:0<T:=by dsimp only [T];positivity
  have bound':v≤H:=by nlinarith only [pow,pow_le_pow_right₀ vp (by norm_num : (1:ℕ)≤30),show 0≤v^30 by positivity]
  have risk':3*p.ε<1/(1+100*((2*v)*T)):=by
    have den:0<1+100*((2*v)*T):=by positivity [show 0<v by linarith only [vp]]
    have ht:(1+100*((2*v)*T))*3<H^2:=by
      nlinarith only [mul_le_mul bound' tmax tp.le hh.le,one_le_pow₀ (n:=2) (show 1≤H by linarith only [big]),big,sq_nonneg (H-10)]
    by_cases ep:0≤p.ε
    · apply (lt_div_iff₀ den).mpr
      by_cases ppos:0<p.ε
      · nlinarith only [mul_lt_mul_of_pos_right ht ppos,risk]
      · have eq:p.ε=0:=le_antisymm (le_of_not_gt ppos) ep;rw [eq];norm_num
    · exact (show 3*p.ε≤0 by linarith only [le_of_not_ge ep]).trans_lt (one_div_pos.mpr den)
  have ms:100≤M:=(phase_size S.large S.room).1
  have kr:k∈Icc (5/4:ℝ) (13/10):=(size ms S.stiff S.phase vp S.e).1
  obtain ⟨x,path⟩:=from_zero S
  obtain ⟨dp,du,cd,_,_⟩:=interval S.large S.room x
  obtain ⟨hm,hs,_,mg,rad⟩:=data hn cd dp du kr rp gp rg cg
  refine ⟨observations hn (lift (f x)),mg,rad,?_⟩
  apply Physical.pulse_misses hn (f x) B η rp step hm hs.le
  intro z bound
  have end':z<loops*(2^j+j+4):=bound.trans_lt duration
  obtain ⟨i,active⟩:=path z (end'.trans_le (Nat.le_add_left _ _))
  exact ⟨i,risk'.trans_le active⟩
end LogisticUniformCollision.Adjustable
