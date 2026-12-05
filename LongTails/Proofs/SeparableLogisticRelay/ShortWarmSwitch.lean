import LongTails.Proofs.SeparableLogisticRelay.ShortWarmWord
import LongTails.Proofs.SeparableLogisticRelay.RelaySeedSlow
import LongTails.Proofs.SeparableLogisticRelay.RelayBalanced

namespace LogisticUniformCollision.ShortSeed

open Param Replay Warm Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

lemma change_chart {B:ℝ} (big:10^8≤B) (lg:1000*log B≤B) (logp:220≤log B)
    (noise:exp (-B/1000)≤1/1000000) (f:ℝ→Frame) (w:ℝ→State)
    (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (ready:∀x,O x→LowReady B (f x) (w x)) (thermal:∀x,O x→1000*(B*(f x).δ)≤log B)
    (energy:∀x,O x→B*(w x).E∈Icc (-(72/100)*log B) (-(68/100)*log B))
    (H:∀x,O x→(w x).h∈Icc (14/100:ℝ) (21/100))
    (enter:span (fun x=>((w x).X (f x) B+8)/16) O) :
    let v:=fun x=>orbit B (f x) (w x) 3
    span (fun x=>(Balanced.u (f x) (v x) B+1)/2) (fun x=>O x ∧
      B*(v x).E∈Icc (-(8/10)*log B) (-(6/10)*log B) ∧ (v x).h∈Icc (1/8:ℝ) (22/100) ∧
      ∀t<3,(orbit B (f x) (w x) t).E≤45*(f x).δ) :=by
  intro v
  let X:=fun x=>(w x).X (f x) B;let Y:=fun x=>8*Balanced.u (f x) (v x) B
  have cx:Continuous X:=by
    rcases CW with ⟨l,e,h⟩;rcases CF with ⟨d,t,k,s⟩;dsimp only [X,State.X,State.second,Frame.a];fun_prop
  have cy:Continuous Y:=by
    have h:=iter f CF B w CW 3
    exact continuous_const.mul (continuous_const.mul h.l)
  have bp:0<B:=by linarith only [big]
  have en (x:ℝ) (o:O x):B*(v x).E∈Icc (-(8/10)*log B) (-(6/10)*log B):=by
    have q:=ready x o;have d:=energy_drift B (f x) (w x) q.geom.pitch q.delta.1 3
    change |(v x).E-(w x).E|≤(3:ℝ)*(4*(f x).δ) at d
    have e:=energy x o;have t:=thermal x o
    constructor <;> nlinarith only [e.1,e.2,mul_le_mul_of_nonneg_left (abs_le.mp d).1 bp.le,
      mul_le_mul_of_nonneg_left (abs_le.mp d).2 bp.le,t,logp]
  have shot:span (fun x=>(Y x+8)/16)
      (fun x=>(O x ∧ |X x|≤8) ∧ sigmoid (X x)∈Icc (14/100:ℝ) (37/100)) :=by
    apply LogisticUniformRelay.branch cx cy enter (by norm_num) (by norm_num) (by norm_num)
    right;intro x o raw
    have q:=ready x o
    have cal: (f x).a*(Balanced.u (f x) (v x) B)=(v x).X (f x) B+B*(v x).E:=by
      dsimp only [Balanced.u,State.X,State.second];ring
    have b0:0<(f x).a:=by linarith only [q.geom.axial.1]
    have tmp:=en x o
    have edges (t:sigmoid (X x)∈Icc (14/100:ℝ) (37/100)):
      (sigmoid (X x)=14/100 → 8/100≤(v x).X (f x) B/B) ∧ (sigmoid (X x)=37/100 → (v x).X (f x) B/B≤ -8/100) :=by
      have h:=low_near big noise q.coeff q.geom.pitch q.phase q.delta q.geom.scale.1 q.height q.energy raw q.depth
        (show r B (f x) (w x) 0 1∈Icc (1/8:ℝ) (7/8) by change sigmoid (X x)∈_;constructor <;> linarith only [t.1,t.2])
      have p:=low_step big (by norm_num) noise q.geom h raw q.center t
      exact ⟨p.1,p.2.1⟩
    constructor
    · intro lo
      have e:=(le_div_iff₀ bp).mp ((edges (by rw [lo];constructor <;> norm_num)).1 lo)
      have tip:1≤Balanced.u (f x) (v x) B:=by apply (mul_le_mul_iff_right₀ b0).mp;linarith only [cal,e,tmp.1,lg,big,q.geom.axial.2]
      change 8≤8*Balanced.u (f x) (v x) B;linarith only [tip]
    · intro up
      have e:=(div_le_iff₀ bp).mp ((edges (by rw [up];constructor <;> norm_num)).2 up)
      have tip:Balanced.u (f x) (v x) B≤ -1:=by apply (mul_le_mul_iff_right₀ b0).mp;linarith only [cal,e,tmp.2,logp,big,q.geom.axial.2]
      change 8*Balanced.u (f x) (v x) B≤ -8;linarith only [tip]
  obtain ⟨l,r,lr,ends,q⟩:=shot
  have scale (x:ℝ):(Y x+8)/16=(Balanced.u (f x) (v x) B+1)/2:=by dsimp only [Y];ring
  refine ⟨l,r,lr,by simpa only [scale] using ends,?_⟩
  intro x hx;obtain ⟨⟨⟨o,_⟩,_⟩,raw⟩:=q x hx
  have R:=ready x o
  have h:=height (f x) B (w x) 3 R.geom.scale.1
  change _≤(v x).h ∧ (v x).h≤(w x).h+3*(f x).s at h
  refine ⟨⟨o,en x o,⟨by linarith only [h.1,(H x o).1],by linarith only [h.2,(H x o).2,R.geom.scale.2,R.delta.2]⟩,?_⟩,
    by simpa only [scale] using raw⟩
  intro t lt
  have drift:=energy_drift B (f x) (w x) R.geom.pitch R.delta.1 t
  have et:(w x).E≤0:=nonpos_of_mul_nonpos_right (by linarith only [R.depth]) bp
  have up:(t:ℝ)≤3:=by exact_mod_cast lt.le
  nlinarith only [(abs_le.mp drift).2,mul_le_mul_of_nonneg_right up R.delta.1,et,R.delta.1]

end LogisticUniformCollision.ShortSeed
