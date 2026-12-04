import LongTails.Proofs.SeparableLogisticRelay.ShortWarmAccuracy

namespace LogisticUniformCollision.ShortSeed

open Replay Warm Param Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

lemma word {B:ℝ} (big:10^8≤B) (lg:220≤log B) (noise:exp (-B/1000)≤1/1000000) (hi:Bool)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (ready:∀x,O x→LowReady B (f x) (w x)) (temp:∀x,O x→B*(w x).E≤ -(3/5)*log B)
    (high:hi=true→∀x,O x→W (w x) (f x)∈Icc (187/1000:ℝ) (188/1000))
    (enter:span (fun x=>((w x).X (f x) B+8)/16) O) :
    let v:=fun x=>orbit B (f x) (w x) 3
    span (fun x=>((v x).X (f x) B+8)/16) (fun x=>(O x ∧ |(w x).X (f x) B|≤8) ∧
      r B (f x) (w x) 0 1∈Icc (if hi then 55/100 else 14/100:ℝ) (if hi then 86/100 else 37/100)) :=by
  intro v
  have bp:0<B:=by linarith only [big]
  cases hi with
  | true =>
    apply choose f w CF CW O _ enter true
    intro x o
    have p:=ready x o
    have en:(w x).E≤0:=nonpos_of_mul_nonpos_right (by linarith only [p.depth]) bp
    exact ⟨big,lg,temp x o,noise,p.geom.axial,p.geom.cross,p.geom.coupling,p.geom.norm,p.coeff,p.geom.pitch,
      p.phase,p.delta,p.geom.scale.1,p.height,⟨by linarith only [p.energy],en⟩,high rfl x o⟩
  | false =>
    let X:=fun x=>(w x).X (f x) B;let Y:=fun x=>(v x).X (f x) B
    have cX (s:ℝ→State) (r:ContinuousState s):Continuous (fun x=>(s x).X (f x) B):=by
      rcases r with ⟨la,e,h⟩;rcases CF with ⟨d,t,k,s⟩;dsimp only [State.X,State.second,Frame.a];fun_prop
    have cx:Continuous X:=cX w CW
    have cy:Continuous Y:=cX v (iter f CF B w CW 3)
    change span (fun x=>(Y x+8)/16) (fun x=>(O x ∧ |X x|≤8) ∧ sigmoid (X x)∈Icc (14/100:ℝ) (37/100))
    apply LogisticUniformRelay.branch cx cy enter (by norm_num) (by norm_num) (by norm_num)
    right;intro x o R
    have q:=ready x o
    have edge (t:sigmoid (X x)∈Icc (14/100:ℝ) (37/100)) :
        (sigmoid (X x)=14/100→8/100≤Y x/B) ∧ (sigmoid (X x)=37/100→Y x/B≤ -8/100):=by
      have h:=low_near big noise q.coeff q.geom.pitch q.phase q.delta q.geom.scale.1 q.height q.energy R q.depth
        (show r B (f x) (w x) 0 1∈Icc (1/8:ℝ) (7/8) by change sigmoid (X x)∈_; constructor <;> linarith only [t.1,t.2])
      have p:=low_step big (by norm_num) noise q.geom h R q.center t
      exact ⟨p.1,p.2.1⟩
    constructor
    · intro lo
      have z:8/100≤Y x/B:=(edge (by rw [lo];constructor <;> norm_num)).1 lo
      nlinarith only [(le_div_iff₀ bp).mp z,big]
    · intro up
      have z:Y x/B≤ -8/100:=(edge (by rw [up];constructor <;> norm_num)).2 up
      nlinarith only [(div_le_iff₀ bp).mp z,big]

end LogisticUniformCollision.ShortSeed
