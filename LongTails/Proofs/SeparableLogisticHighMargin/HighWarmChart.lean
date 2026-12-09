import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmEdge
import LongTails.Proofs.SeparableLogisticRelay.CollisionContinuous
import LongTails.Proofs.SeparableLogisticPlanarShooting
namespace LogisticUniformCollision.HighWarm
open Param Replay Set Real LongTails.Proofs.SeparableLogisticPlanarShooting
noncomputable def field (r:ℝ) (f:Frame) (p:State):=(p.second f+r)/(2*r)
lemma decode {r:ℝ} (rp:0<r) (f:Frame) (p:State):field r f p∈Icc (0:ℝ) 1 ↔ |p.second f|≤r:=by
  dsimp only [field];rw [mem_Icc,abs_le]
  have z:0<2*r:=by positivity
  rw [le_div_iff₀ z,div_le_iff₀ z];constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
lemma marks {r:ℝ} (rp:0<r) (f:Frame) (p:State):
    (field r f p=0 ↔ p.second f= -r) ∧ (field r f p=1 ↔ p.second f=r) ∧
    (field r f p≤0 ↔ p.second f≤ -r) ∧ (1≤field r f p ↔ r≤p.second f):=by
  dsimp only [field];have z:0<2*r:=by positivity
  rw [div_eq_iff z.ne',div_eq_iff z.ne',div_le_iff₀ z,le_div_iff₀ z]
  constructor <;> try constructor <;> try constructor
  all_goals first | constructor <;> intro h <;> linarith only [h] | intro h;linarith only [h]
lemma continuous_field {f:ℝ→Frame} {p:ℝ→State} (CF:ContinuousFrame f) (CP:ContinuousState p) (r:ℝ):
    Continuous fun x=>field r (f x) (p x):=by
  obtain ⟨cd,ct,ck,cs⟩:=CF;obtain ⟨cl,ce,ch⟩:=CP
  dsimp only [field,State.second,Frame.a];fun_prop
lemma heat_span {B ν r:ℝ} (b:0≤B) (rp:0<r) (small:exp (-(B*r))≤r) (noise:ν≤r)
    {f:ℝ→Frame} {p:ℝ→State} (CF:ContinuousFrame f) (CP:ContinuousState p) {ok:ℝ→Prop}
    (S:span (fun x=>field r (f x) (p x)) ok)
    (A:∀x,ok x→(f x).k=129/100 ∧ (f x).θ=3/4 ∧ (f x).δ∈Icc (0:ℝ) (1/10^6) ∧ 100*r≤(f x).δ)
    (guard:∀x,ok x→|(p x).second (f x)|≤r→1-ν≤weights B (f x) (p x) 0 ∧ weights B (f x) (p x) 2≤ν):
    span (fun x=>field r (f x) (realStep B (f x) (p x))) (fun x=>ok x ∧ |(p x).second (f x)|≤r):=by
  have c:=continuous_field CF (iter f CF B p CP 1) r
  apply transfer S (by exact c)
  · intro x o v;exact ⟨o,(decode rp ..).mp v⟩
  · right;intro x o
    obtain ⟨k,θ,d,div⟩:=A x o
    have eq:=marks rp (f x) (p x)
    have next:=marks rp (f x) (realStep B (f x) (p x))
    constructor
    · intro h;have p0:=eq.1.mp h
      have g:=guard x o (by rw [p0,abs_neg,abs_of_pos rp])
      exact next.2.2.2.mpr ((heat_edges k θ d rp div noise b small g.1 g.2).1 p0)
    · intro h;have p0:=eq.2.1.mp h
      have g:=guard x o (by rw [p0,abs_of_pos rp])
      exact next.2.2.1.mpr ((heat_edges k θ d rp div noise b small g.1 g.2).2 p0)
lemma burst_span {B ν r:ℝ} (b:0≤B) (rp:0<r) (small:exp (-(B*r))≤r) (noise:ν≤r)
    {f:ℝ→Frame} {p:ℝ→State} (CF:ContinuousFrame f) (CP:ContinuousState p) {ok:ℝ→Prop}
    (S:span (fun x=>field r (f x) (p x)) ok)
    (A:∀x,ok x→(f x).δ∈Icc (0:ℝ) (1/10^6) ∧ 100*r≤(f x).δ ∧
      tilt (f x) (p x)∈Icc (-(21/10)*(f x).δ) (-(8/10)*(f x).δ))
    (go:∀x,ok x→|(p x).second (f x)|≤r→ weights B (f x) (p x) 1∈Icc (18/100:ℝ) (32/100)→Burst B ν (f x) (p x)):
    span (fun x=>field r (f x) (orbit B (f x) (p x) 3))
      (fun x=>(ok x ∧ |(p x).second (f x)|≤r) ∧ Burst B ν (f x) (p x)):=by
  let q (x:ℝ):=weights B (f x) (p x) 1
  let gate (x:ℝ):=(q x-18/100)/(14/100)
  have cont:Continuous gate:=by
    change Continuous (fun x=>(sigmoid (-(B*(-(f x).a*(p x).lam+(p x).E)))-18/100)/(14/100))
    obtain ⟨cd,ct,ck,cs⟩:=CF;obtain ⟨cl,ce,ch⟩:=CP;dsimp only [Frame.a];fun_prop
  have first:span gate (fun x=>ok x ∧ |(p x).second (f x)|≤r):=by
    apply transfer S cont
    · intro x o v;exact ⟨o,(decode rp ..).mp v⟩
    · right;intro x o
      obtain ⟨d',tiny,_⟩:=A x o
      have E:=ends b small;have eq:=marks rp (f x) (p x)
      constructor
      · intro h;have z:=eq.1.mp h;have lo:1-r≤q x:=by change 1-r≤sigmoid (-(B*(p x).second (f x)));rw [z];exact E.2
        dsimp only [gate];linarith only [tiny,d'.2,lo]
      · intro h;have z:=eq.2.1.mp h;have lo:q x≤r:=by change sigmoid (-(B*(p x).second (f x)))≤r;rw [z];exact E.1
        dsimp only [gate];linarith only [tiny,d'.2,lo]
  have cut (x) (h:gate x∈Icc (0:ℝ) 1):q x∈Icc (18/100:ℝ) (32/100):=by
    dsimp only [gate] at h;constructor <;> linarith only [h.1,h.2]
  apply transfer first (continuous_field CF (iter f CF B p CP 3) r)
  · intro x o v;exact ⟨o,go x o.1 o.2 (cut x v)⟩
  · left;intro x o
    obtain ⟨d,cap,neg⟩:=A x o.1
    have eq:=marks rp (f x) (orbit B (f x) (p x) 3)
    constructor
    · intro v;have z:q x=18/100:=by dsimp only [gate] at v;linarith only [v]
      have BB:=go x o.1 o.2 (by change q x∈Icc _ _;rw [z];norm_num)
      exact eq.2.2.1.mpr ((burst_edges d rp cap noise o.2 neg BB).1 z)
    · intro v;have z:q x=32/100:=by dsimp only [gate] at v;linarith only [v]
      have BB:=go x o.1 o.2 (by change q x∈Icc _ _;rw [z];norm_num)
      exact eq.2.2.2.mpr ((burst_edges d rp cap noise o.2 neg BB).2 z)
end LogisticUniformCollision.HighWarm
