import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmChart
namespace LogisticUniformCollision.HighWarm
open Real Set Param Replay LongTails.Proofs.SeparableLogisticPlanarShooting
lemma first_step (f:Frame) (w:State) (B:ℝ):
    (realStep B f w).first=w.first+weights B f w 0-f.a*weights B f w 1-f.b*weights B f w 2:=by
  let q:=weights B f w
  change (w.add f (q 0) (q 1) (q 2)).first=w.first+q 0-f.a*q 1-f.b*q 2
  dsimp only [State.add,State.first,Frame.a,Frame.b];ring
lemma first_of_level {B ν r:ℝ} {f:Frame} {w:State} (k:f.k=129/100) (θ:f.θ=3/4)
    (d:f.δ∈Icc (0:ℝ) (1/10^6)) (rp:0<r) (tiny:100*r≤f.δ) (noise:ν≤r)
    (b:0≤B) (small:exp (-(B*r))≤r)
    (level:tilt f w∈Icc (-(97/100)*f.δ) (-(91/100)*f.δ))
    (a:1-ν≤weights B f w 0) (off:weights B f w 2≤ν):
    (w.second f= -r → (realStep B f w).first≤ -r) ∧
    (w.second f=r → r≤(realStep B f w).first):=by
  let q:=weights B f w
  have aa:f.a∈Icc (99/100:ℝ) 1:=by dsimp only [Frame.a];constructor <;> linarith only [d.2,d.1]
  have bb:f.b∈Icc (0:ℝ) 1:=by dsimp only [Frame.b];rw [k,θ];constructor <;> linarith only [d.2,d.1]
  have first:w.first=(1+f.a)*tilt f w-f.a*w.second f:=by dsimp only [State.first,State.second,tilt,Frame.a];ring
  have da:f.a=1-f.δ:=rfl
  have z:=ends b small;have v (j:Fin 3):q j∈Icc 0 1:=Reset.probabilities B f w j
  change 1-ν≤q 0 at a;change q 2≤ν at off
  have fneg:=mul_le_mul_of_nonneg_right aa.1 (neg_nonneg.mpr (level.2.trans (by nlinarith only [d.1])))
  have flow:=mul_le_mul_of_nonneg_right aa.2 (neg_nonneg.mpr (level.2.trans (by nlinarith only [d.1])))
  rw [first_step]
  constructor
  · intro rd
    have q1:1-r≤q 1:=by change 1-r≤sigmoid (-(B*w.second f));rw [rd];exact z.2
    have p:=mul_le_mul_of_nonneg_left q1 (by linarith only [aa.1] : 0≤f.a)
    rw [first,rd]
    change _+q 0-f.a*q 1-f.b*q 2≤_
    nlinarith only [p,fneg,mul_le_mul_of_nonneg_right aa.2 rp.le,da,level.2,tiny,d.1,(v 0).2,mul_nonneg bb.1 (v 2).1]
  · intro rd
    have q1:q 1≤r:=by change sigmoid (-(B*w.second f))≤r;rw [rd];exact z.1
    rw [first,rd]
    change _≤_+q 0-f.a*q 1-f.b*q 2
    nlinarith only [flow,level.1,mul_le_mul_of_nonneg_right aa.2 rp.le,mul_le_mul aa.2 q1 (v 1).1 zero_le_one,
      mul_le_mul bb.2 off (v 2).1 zero_le_one,tiny,d.2,noise,a]
lemma select_first {B r ν:ℝ} {f:ℝ→Frame} {w:ℝ→State} (CF:ContinuousFrame f) (CW:ContinuousState w)
    (ok:ℝ→Prop) (S:span (fun x=>field r (f x) (w x)) ok) (rp:0<r) (b:0≤B)
    (heat:exp (-(B*r))≤r) (noise:ν≤r)
    (params:∀x,ok x→(f x).k=129/100 ∧ (f x).θ=3/4 ∧ (f x).δ∈Icc (0:ℝ) (1/10^6) ∧
      100*r≤(f x).δ ∧ tilt (f x) (w x)∈Icc (-(97/100)*(f x).δ) (-(91/100)*(f x).δ))
    (guard:∀x,ok x→|(w x).second (f x)|≤r→1-ν≤weights B (f x) (w x) 0 ∧ weights B (f x) (w x) 2≤ν):
    span (fun x=>((realStep B (f x) (w x)).first+r)/(2*r)) (fun x=>ok x ∧ |(w x).second (f x)|≤r):=by
  let p:=fun x=>realStep B (f x) (w x)
  have cp:ContinuousState p:=iter f CF B w CW 1
  have cont:Continuous fun x=>((p x).first+r)/(2*r):=((cp.l.add cp.e).add continuous_const).div_const _
  apply transfer S cont
  · intro x o rd;exact ⟨o,(decode rp ..).mp rd⟩
  · left;intro x o
    obtain ⟨k,θ,d,cap,level⟩:=params x o
    have m:=marks rp (f x) (w x)
    constructor
    · intro eq;have rd:=m.1.mp eq
      have g:=guard x o (by rw [rd,abs_neg,abs_of_pos rp])
      have e:=(first_of_level k θ d rp cap noise b heat level g.1 g.2).1 rd
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [e])
    · intro eq;have rd:=m.2.1.mp eq
      have g:=guard x o (by rw [rd,abs_of_pos rp])
      have e:=(first_of_level k θ d rp cap noise b heat level g.1 g.2).2 rd
      exact (le_div_iff₀ (by positivity)).mpr (by linarith only [e])
end LogisticUniformCollision.HighWarm
