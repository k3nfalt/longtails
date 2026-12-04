import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmAngles
namespace LogisticUniformCollision.HighWarm
open Real Replay Set
lemma ends {B θ:ℝ} (b:0≤B) (z:exp (-(B*θ))≤θ) :
    sigmoid (-(B*θ))≤θ ∧ 1-θ≤sigmoid (-(B*(-θ))):=by
  have a:=Replay.binary (y:=(0:ℝ)) (m:=θ) (t:=θ) b (Or.inl ⟨rfl,le_rfl⟩)
  have c:=Replay.binary (y:=(1:ℝ)) (m:=θ) (t:=-θ) b (Or.inr ⟨rfl,le_rfl⟩)
  exact ⟨by linarith only [(abs_le.mp (a.trans z)).2],by linarith only [(abs_le.mp (c.trans z)).1]⟩
lemma heat_edges {B ν r:ℝ} {f:Frame} {w:State} (k:f.k=129/100) (θ:f.θ=3/4)
    (d:f.δ∈Icc (0:ℝ) (1/10^6)) (rp:0<r) (tiny:100*r≤f.δ) (noise:ν≤r)
    (b:0≤B) (small:exp (-(B*r))≤r)
    (a:1-ν≤weights B f w 0) (off:weights B f w 2≤ν):
    (w.second f= -r → r≤(realStep B f w).second f) ∧
    (w.second f=r → (realStep B f w).second f≤ -r):=by
  have aa:f.a∈Icc (0:ℝ) 1:=by dsimp only [Frame.a];constructor <;> linarith only [d.2,d.1]
  have G:|f.a*f.θ-f.δ*f.k|≤1:=by rw [k,θ,abs_le];constructor <;> linarith only [aa.1,aa.2,d.1,d.2]
  have he:=abs_le.mp (heat_score aa G a off)
  have edge:=ends b small
  have da:f.a=1-f.δ:=rfl
  constructor
  · intro wmin
    have v:1-r≤weights B f w 1:=by change 1-r≤sigmoid (-(B*w.second f));rw [wmin];exact edge.2
    linarith only [he.1,wmin,v,da,tiny,noise,rp]
  · intro wmax
    have v:weights B f w 1≤r:=by change sigmoid (-(B*w.second f))≤r;rw [wmax];exact edge.1
    linarith only [he.2,wmax,v,da,tiny,noise,d.2,rp]
lemma burst_edges {B ν r:ℝ} {f:Frame} {w:State} (d:f.δ∈Icc (0:ℝ) (1/10^6)) (rp:0<r) (cap:100*r≤f.δ)
    (noise:ν≤r) (src:|w.second f|≤r) (_neg:tilt f w∈Icc (-(21/10)*f.δ) (-(8/10)*f.δ))
    (go:Burst B ν f w):
    (weights B f w 1=18/100 → (orbit B f w 3).second f≤ -r) ∧
    (weights B f w 1=32/100 → r≤(orbit B f w 3).second f):=by
  let p:=orbit B f w 3
  have x:=abs_le.mp go.axis;have y:=abs_le.mp go.slow
  have id:=axis f w;have read:=axis f p
  have start:=abs_le.mp src
  have spend:12*ν*f.δ≤r:=by
    have nn:=mul_le_mul_of_nonneg_right noise d.1
    nlinarith only [nn,mul_le_mul_of_nonneg_left d.2 rp.le,rp]
  change -(8*ν)≤p.lam-(w.lam+1/4-weights B f w 1) ∧ p.lam-(w.lam+1/4-weights B f w 1)≤8*ν at x
  change -(12*ν*f.δ)≤tilt f p-tilt f w+f.δ/25 ∧ tilt f p-tilt f w+f.δ/25≤12*ν*f.δ at y
  constructor
  · intro e;change p.second f≤ -r
    linarith only [read,id,x.1,y.2,e,cap,d.1,d.2,noise,start.2,spend]
  · intro e;change r≤p.second f
    linarith only [read,id,x.2,y.1,e,cap,d.1,d.2,noise,start.1,spend]
end LogisticUniformCollision.HighWarm
