import LongTails.Proofs.SeparableLogisticRelay.VariableThermalRepeat
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalEntrance
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalScale
import LongTails.Proofs.SeparableLogisticRelay.AdjustableScale

namespace LogisticUniformCollision.Adjustable
open Replay Param Real Set _root_.LogisticUniformCollision.Balanced LongTails.Proofs.SeparableLogisticPlanarShooting

lemma variable_run {c B:ℝ} (cp:0<c) (bp:0<B) (deep:10^10*exp (2*10^31)≤log c)
    (burn:2000*log c≤B*(equipment/c)) (poly:(200*(B*(equipment/c)))^2000≤c):
    let v:=B*(equipment/c);let M:=total (periods c equipment);let k:=pitch M (thermostat c v) v
    let f:=fun x=>axes c k (width c equipment x)
    let D:=log c/10000;let δ:=2*equipment/c
    ∃x,∀z≤rounds c*Wide.duration D δ,∃i,1/(1+100*B*exp (D/100+1))≤weights B (f x) (orbit B (f x) Physical.zero z) i:=by
  intro v M k f D δ
  let A:=equipment;let κ:=thermostat c v;let j:=depth c;let T:ℝ:=2^j;let ν:=κ/128
  let m:=offset M κ v;let N:=length c A m
  let w:=fun x=>orbit B (f x) Physical.zero N
  have lp:10^6≤log c:=by linarith only [deep,add_one_le_exp (2*(10:ℝ)^31)]
  have c1:1≤c:=by linarith only [lp,log_le_sub_one_of_pos cp]
  have sq:c≤c^2:=by nlinarith only [mul_le_mul_of_nonneg_left c1 cp.le]
  have S:Numerics c c B A κ j (rounds c):=budget lp cp le_rfl sq burn poly
  have vp:1000≤v:=by change 2000*log c≤v at burn;linarith only [lp,burn]
  have vpos:0<v:=by linarith only [vp]
  have pos:0<δ:=by dsimp only [δ,equipment];positivity
  have slope:c*δ=2*10^40:=by dsimp only [δ,equipment];field_simp
  have id:v*c=B*10^40:=by dsimp only [v,equipment];field_simp
  have large:10^160≤c:=by
    have p:10^160*v^30≤c:=(power_budget (by linarith only [vp]) poly).1
    nlinarith only [p,one_le_pow₀ (n:=30) (show 1≤v by linarith only [vp])]
  have du:δ≤1/100:=by dsimp only [δ,equipment];apply (div_le_iff₀ cp).mpr;linarith only [large]
  obtain ⟨cB,lB,temp,band,sz,pay,guard,price,av,seed,_⟩:=Wide.Variable.supplies cp bp (by linarith only [vp]) id slope pos deep burn poly
  change 10000≤log D at temp;change 1000*D≤log B at band;change 1≤ν*exp (log B-100) at av
  have eq:v*κ=log c/100:=by dsimp only [κ,thermostat];field_simp
  have Dp:0<D:=by dsimp only [D];linarith only [lp]
  have heat:1000≤D:=by linarith only [log_le_sub_one_of_pos Dp,temp]
  obtain ⟨_,Tmin,Tmax,_,_⟩:=dice (c:=c) large le_rfl
  change c/(3*10^90)≤T at Tmin;change T≤c/10^90 at Tmax
  have tp:0<T:=by dsimp only [T];positivity
  have lg:90*log B≤T:=by
    have z:=log_le_sub_one_of_pos (div_pos cp (by norm_num : (0:ℝ)<10^95))
    rw [log_div cp.ne' (by norm_num),log_pow,Nat.cast_ofNat] at z
    have ten:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
    linarith only [z,ten,large,lB,Tmin]
  let O:=fun x=>Entered B c A κ T N (f x)
  have start:span (fun x=>(u (f x) (w x) B+1)/2) O:=entered S
  have prof (x) (o:O x):Wide.Variable.Cycle B D δ ν (f x):=by
    let G:=o.core
    have fd:(f x).δ≤δ:=o.high
    have fl:δ/4≤(f x).δ:=by have l:=o.low;change equipment/(2*c)≤(f x).δ at l;dsimp only [δ];convert l using 1; ring
    have θ:(f x).θ∈Icc (0:ℝ) 1:=by rw [o.angle];norm_num
    have kd:(f x).k∈Icc (0:ℝ) 4:=⟨by linarith only [G.k.1],by linarith only [G.k.2]⟩
    have tguard:(B*(f x).δ)*exp 16≤exp (log B-exp 16):=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fd bp.le) (exp_pos _).le).trans guard
    refine ⟨⟨G.c,θ,kd,fl,fd,G.s.1,tguard⟩,o.angle,G.k,G.δ.2,G.s.2,?_,o.tune,?_,?_,?_⟩
    · have l:v/2≤B*(f x).δ:=o.interval.1
      change 2000*log c≤v at burn;linarith only [l,burn,lp]
    · have l:v*κ/4≤B*(f x).δ*((f x).k-5/4):=o.pitch.1
      dsimp only [D];linarith only [l,eq,lp]
    · have hi:B*(f x).δ*((f x).k-5/4)≤4*(v*κ):=o.pitch.2
      linarith only [hi,eq,log_le_log cp cB,lp]
    · have hi:B*(f x).δ≤2*v:=o.interval.2;linarith only [hi,seed]
  have cf':ContinuousFrame f:=cf S.large S.room
  have cw:ContinuousState w:=iter f cf' B _ ⟨continuous_const,continuous_const,continuous_const⟩ N
  obtain ⟨x,o,tail⟩:=Wide.Variable.repeat_epochs S.temp Dp pos du price temp band sz pay S.tiny
    (by dsimp only [ν,Reset.ε₀];linarith only [S.phase.2]) av (rounds c) f w cf' cw O start prof
    (fun x o=>⟨o.odds.1,by have u:U (f x) (w x) B≤14*T:=o.odds.2;linarith only [Tmax,cB,u,cp]⟩)
    (fun x o=>⟨by have h:T+10*log B≤B*(w x).h:=o.height.1;linarith only [lg,h],o.height.2⟩)
    (fun x o=>(mul_le_mul_of_nonneg_left o.cost (Nat.cast_nonneg (rounds c))).trans S.height)
  refine ⟨x,?_⟩
  intro z lz
  by_cases pre:z<N
  · obtain ⟨a,live⟩:=o.live z pre
    have den:2≤1+100*B*exp (D/100+1):=by
      have e:1≤exp (D/100+1):=one_le_exp (by linarith only [heat])
      nlinarith only [mul_le_mul_of_nonneg_left e bp.le,S.temp]
    exact ⟨a,(one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) den).trans live⟩
  · have np:0<N:=by dsimp only [N,length];omega
    have cost:rounds c*Wide.duration D δ≤rounds c*(1+Wide.duration D δ+Wide.rampTime B+4):=Nat.mul_le_mul_left _ (by omega)
    rw [show z=N+(z-N) by omega,orbit_add]
    exact tail _ (by omega)

end LogisticUniformCollision.Adjustable
