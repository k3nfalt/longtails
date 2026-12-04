import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxRun
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm LongTails.Proofs.SeparableLogisticBoxInverse
lemma exit_faces {B ν h Z v:ℝ} {f:Frame} (A:Env B ν f) (mem:v∈Icc (0:ℝ) 1)
    (val:Z∈Icc (-(103/100)*f.δ) (-(85/100)*f.δ)) (hp:0≤h):
    let o:=evolve true B f Z h v
    (v=0 → f.δ/10≤o.first) ∧ (v=1 → o.first≤ -(f.δ/10)):=by
  intro o
  let d:=f.δ;let q:=knob true d v;let z:=odds q/B;let p:=entry B f Z h q
  obtain ⟨q0,rd,_,qrel⟩:=bounds A true mem
  have D:=A.delta;have op:0≤ν:=(exp_pos _).le.trans A.ghost
  have cold:exp (-(B*(d/4)))≤ν:=(exp_le_exp.mpr (by change -(B*(f.δ/4))≤_;nlinarith only [mul_nonneg A.positive.le D.1.le])).trans A.ghost
  have neg:Z∈Icc (-(21/10)*f.δ) (-(8/10)*f.δ):=⟨by linarith only [val.1,D.1],by linarith only [val.2,D.1]⟩
  obtain ⟨hot,quiet,_,_⟩:=dark A.band A.theta ⟨D.1.le,D.2⟩ A.positive.le cold neg (rd.trans (by linarith only [D.1])) hp
  change 1-ν≤weights B f p 0 at hot;change weights B f p 2≤ν at quiet
  have amt:weights B f p 1=q:=engagement f Z h A.positive q0
  obtain ⟨a,b,_,_⟩:=factors A.band A.theta ⟨D.1.le,D.2⟩
  have a0:0≤f.a:=by linarith only [a.1]
  have low: -(206/100)*d≤(1+f.a)*Z:=by nlinarith only [mul_le_mul_of_nonneg_right a.2 (neg_nonneg.mpr (val.2.trans (by nlinarith only [D.1]))),val.1]
  have top:(1+f.a)*Z≤ -(169/100)*d:=by nlinarith only [mul_le_mul_of_nonneg_right a.1 (neg_nonneg.mpr (val.2.trans (by nlinarith only [D.1]))),val.2,D.1]
  have az:|f.a*z|≤d/1000:=by rw [abs_mul,abs_of_nonneg a0];simpa using mul_le_mul a.2 rd (abs_nonneg _) zero_le_one
  have b0:0≤f.b:=by linarith only [b.1]
  have q3:0≤weights B f p 2:=(Reset.probabilities ..).1
  have bz:f.b*weights B f p 2≤ν:=by simpa using mul_le_mul b.2 quiet q3 zero_le_one
  have init:p.first=(1+f.a)*Z-f.a*z:=by
    change Z-z+(f.a*Z+f.δ*z)=_;dsimp only [Frame.a];ring
  have st:o.first=p.first+weights B f p 0-f.a*q-f.b*weights B f p 2:=by
    change (realStep B f p).first=_;rw [first_step,amt]
  have da:f.a=1-d:=rfl
  have rel:q=1-d*(3/2-v):=qrel rfl
  constructor
  · intro ed;rw [ed] at rel
    nlinarith only [st,init,low,(abs_le.mp az).2,bz,hot,A.small,congrArg (fun u:ℝ=>(1-d)*u) rel,
      show f.a*q=(1-d)*q by rw [da],mul_le_mul_of_nonneg_right D.2 D.1.le,D.1]
  · intro ed;rw [ed] at rel
    nlinarith only [st,init,top,(abs_le.mp az).1,mul_nonneg b0 q3,(Reset.probabilities B f p 0).2,
      congrArg (fun u:ℝ=>(1-d)*u) rel,show f.a*q=(1-d)*q by rw [da],sq_nonneg d,D.1]
lemma terminal {B ν M:ℝ} {f:Frame} {start:State} {v:ℕ→ℝ} (j:ℕ) (env:Env B ν f) (sup:Supply B ν M f start (26*j))
    (controls:∀t≤26*j,v t∈Icc (0:ℝ) 1):
    let n:=26*j;let p:=driftPath B f start v n;let out:=evolve true B f (tilt f p) p.h (v n)
    |tilt f out-f.δ*(6/100-(M+1/6+25*(j:ℝ))*(f.k-129/100))|≤f.δ/100 ∧
    (v n=0 → f.δ/10≤out.first) ∧ (v n=1 → out.first≤ -(f.δ/10)) ∧
    (25*(j:ℝ)/2)*f.s≤out.h-start.h ∧ out.h-start.h≤3*((n:ℝ)+1)*f.s:=by
  intro n p out
  have old:=run env sup (fun t lt=>controls t lt.le) n le_rfl
  have lev:=limits env sup old le_rfl
  let A:=(M+1/6+25*(j:ℝ))*(f.k-129/100)
  have num:fires n=25*j:=by dsimp only [n,fires];omega
  have eq:level M f.k n= -(94/100)-A:=by
    have ec:centre n= -(94/100):=by dsimp only [centre,n];rw [show (26*j)%26=0 by omega];norm_num
    dsimp only [level,A];rw [ec,num];push_cast;ring
  have slow:=old.shift;rw [eq] at slow
  have tight:1/1000+12*(n:ℝ)*ν≤3/1000:=by nlinarith only [sup.reserve]
  have ap:|A|≤8/100:=by
    dsimp only [A];rw [abs_mul,abs_of_nonneg (by linarith only [sup.positive,Nat.cast_nonneg j (α:=ℝ)]:0≤M+1/6+25*(j:ℝ))]
    have pay:=sup.pitch;change (M+1/6+(fires n:ℝ))*_≤_ at pay;rw [num,Nat.cast_mul] at pay;norm_num only [Nat.cast_ofNat] at pay;convert pay using 1; norm_num
  have ζ:=mul_le_mul_of_nonneg_left tight env.delta.1.le
  have val:tilt f p∈Icc (-(103/100)*f.δ) (-(85/100)*f.δ):=by constructor <;> nlinarith only [(abs_le.mp slow).1,(abs_le.mp slow).2,ζ,mul_le_mul_of_nonneg_left (abs_le.mp ap).1 env.delta.1.le,mul_le_mul_of_nonneg_left (abs_le.mp ap).2 env.delta.1.le]
  have go:=cycle env true (controls n le_rfl) lev.1 lev.2
  obtain ⟨a,b⟩:=exit_faces env (controls n le_rfl) val lev.2.1
  have q:=go.slow;change |tilt f out-tilt f p-f.δ|≤_ at q
  refine ⟨?_,a,b,?_,?_⟩
  · change |tilt f out-f.δ*(6/100-A)|≤_
    have id:tilt f out-f.δ*(6/100-A)=(tilt f out-tilt f p-f.δ)+(tilt f p-f.δ*(-(94/100)-A)):=by ring
    have small:ν≤1/100000:=by linarith only [env.small,env.delta.2]
    rw [id];exact (abs_add_le ..).trans (by nlinarith only [q,slow,ζ,mul_le_mul_of_nonneg_right small env.delta.1.le,env.delta.1])
  · have lower:=old.low;rw [num,Nat.cast_mul] at lower;norm_num only [Nat.cast_ofNat] at lower
    have fin:0≤out.h-p.h:=go.height.1;nlinarith only [lower,fin]
  · have fin:out.h-p.h≤3*f.s:=go.height.2;nlinarith only [old.high,fin]
end LogisticUniformCollision.HighBox
