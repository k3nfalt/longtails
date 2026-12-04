import LongTails.Proofs.SeparableLogisticRelay.ShortWarmLow
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmSigns
import LongTails.Proofs.SeparableLogisticRelay.RelayChoose

namespace LogisticUniformCollision.ShortSeed

open Replay Param Warm Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

structure LowReady (B:ℝ) (f:Frame) (w:State) : Prop where
  geom : LowGeometry f
  coeff : Coeff f
  phase : f.θ∈Icc (74/100:ℝ) (3/4)
  delta : f.δ∈Icc (0:ℝ) (1/1000000)
  height : 0≤w.h
  energy : -(3/100:ℝ)≤w.E
  depth : B*w.E≤ -100
  center : W w f≤19/100

lemma low_select {B:ℝ} (big:10^8≤B) (noise:exp (-B/1000)≤1/1000000)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (ready:∀x,O x→LowReady B (f x) (w x)) (enter:span (fun x=>((w x).X (f x) B+8)/16) O) :
    let v:=fun x=>orbit B (f x) (w x) 3
    span (fun x=>((v x).X (f x) B+8)/16) (fun x=>O x ∧
      (v x).E-(w x).E∈Icc (-(2752/1000)*(f x).δ) (-(2748/1000)*(f x).δ) ∧
      W (v x) (f x)-W (w x) (f x)∈Icc (2610/100*(f x).δ) (2615/100*(f x).δ)) :=by
  intro v
  let X:=fun x=>(w x).X (f x) B
  let Y:=fun x=>(v x).X (f x) B
  have cX (s:ℝ→State) (r:ContinuousState s):Continuous (fun x=>(s x).X (f x) B):=by
    rcases r with ⟨la,e,h⟩;rcases CF with ⟨d,t,k,s⟩;dsimp only [State.X,State.second,Frame.a];fun_prop
  have cx:Continuous X:=cX w CW
  have cy:Continuous Y:=cX v (iter f CF B w CW 3)
  have bp:0<B:=by linarith only [big]
  have step (x:ℝ) (o:O x) (R:|X x|≤8) (t:sigmoid (X x)∈Icc (14/100:ℝ) (37/100)) :
      (sigmoid (X x)=14/100→8/100≤Y x/B) ∧ (sigmoid (X x)=37/100→Y x/B≤ -8/100) ∧
      (|Y x|≤8 → ((v x).E-(w x).E)∈Icc (-(2752/1000)*(f x).δ) (-(2748/1000)*(f x).δ) ∧
        (W (v x) (f x)-W (w x) (f x))∈Icc (2610/100*(f x).δ) (2615/100*(f x).δ)) :=by
    have q:=ready x o
    have sm:=low_near big noise q.coeff q.geom.pitch q.phase q.delta q.geom.scale.1 q.height q.energy R q.depth
      (show r B (f x) (w x) 0 1∈Icc (1/8:ℝ) (7/8) by
        change sigmoid (X x)∈_;constructor <;> linarith only [t.1,t.2])
    exact low_step big (by norm_num) noise q.geom sm R q.center t
  have shoot : span (fun x=>(Y x+8)/16)
      (fun x=>(O x ∧ |X x|≤8) ∧ sigmoid (X x)∈Icc (14/100:ℝ) (37/100)) :=by
    apply LogisticUniformRelay.branch cx cy enter (by norm_num) (by norm_num) (by norm_num)
    right;intro x o raw
    constructor
    · intro lo
      have z:8/100≤Y x/B:=(step x o raw (by rw [lo];constructor <;> norm_num)).1 lo
      nlinarith only [(le_div_iff₀ bp).mp z,big]
    · intro hi
      have z:Y x/B≤ -8/100:=(step x o raw (by rw [hi];constructor <;> norm_num)).2.1 hi
      nlinarith only [(div_le_iff₀ bp).mp z,big]
  obtain ⟨a,b,ab,ends,h⟩:=shoot
  refine ⟨a,b,ab,ends,?_⟩
  intro x hx
  obtain ⟨⟨⟨o,r⟩,t⟩,out⟩:=h x hx
  have yn:|Y x|≤8:=abs_le.mpr ⟨by linarith only [out.1],by linarith only [out.2]⟩
  exact ⟨⟨o,(step x o r t).2.2 yn⟩,out⟩

end LogisticUniformCollision.ShortSeed
