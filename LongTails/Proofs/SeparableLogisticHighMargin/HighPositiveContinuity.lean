import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveRegular
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxFamily
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighPulse HighWarm LongTails.Proofs.SeparableLogisticBoxInverse
variable {X:Type*} [TopologicalSpace X]
lemma chart_cont {f:X→Frame} {z h ξ:X→ℝ} (F:Shape f) (A:∀x,(f x).a≠0) (side:Bool)
    (Z:Continuous z) (H:Continuous h) (p:Continuous ξ):Flow fun x=>chart side (f x) (z x) (h x) (ξ x):=by
  have d:=F.d;have a:Continuous fun x=>(f x).a:=continuous_const.sub d
  have l:= (p.sub Z).div a A
  cases side
  · constructor <;> dsimp only [chart,Bool.false_eq_true,ite_false,firstChart] <;> fun_prop
  · constructor <;> dsimp only [chart,ite_true,clampSecond] <;> fun_prop
lemma q_cont {z v:X→ℝ} (b:Bool) (Z:Continuous z) (V:Continuous v):Continuous fun x=>nextQ b (z x) (v x):=by
  cases b
  · change Continuous fun x=>(19/10+v x/5)*z x;fun_prop
  · change Continuous fun x=>18/100+(14/100)*v x;fun_prop
lemma first_continuous {B ν:ℝ} {f:X→Frame} {z h v:X→ℝ} (F:Shape f) (A:∀x,Env B ν (f x)) (cold:∀x,exp (-(B*((f x).δ/10000)))≤ν)
    (Z:Continuous z) (H:Continuous h) (V:Continuous v) (Q:∀x,v x∈Icc (0:ℝ) 1)
    (r:∀x,z x∈Icc ((f x).δ/100) (f x).δ):
    Continuous (fun x=>odds (pureQ (z x) (v x))/B) ∧ Flow (fun x=>firstNode B (f x) (z x) (h x) (v x)) ∧
    Flow (fun x=>firstOut B (f x) (z x) (h x) (v x)):=by
  have q:=odds_cont B (q_cont false Z V) (fun x=>(pure_band (A x) (cold x) (r x) (Q x)).2.1)
  have az x:(f x).a≠0:=by change 1-(f x).δ≠0;linarith only [(A x).delta.2]
  have node:=chart_cont F az false Z H q
  exact ⟨q,node,advance f F B _ node⟩
lemma second_continuous {B ν:ℝ} {f:X→Frame} {p:X→State} {v:X→ℝ} (F:Shape f) (A:∀x,Env B ν (f x))
    (cold:∀x,exp (-(B*((f x).δ/10000)))≤ν) (b:Bool) (P:Flow p)
    (V:Continuous v) (Q:∀x,v x∈Icc (0:ℝ) 1)
    (range:∀x,tilt (f x) (p x)∈Icc ((f x).δ/100) (f x).δ):
    Continuous (fun x=>odds (nextQ b (tilt (f x) (p x)) (v x))/B) ∧
    Flow (fun x=>secondNode b B (f x) (p x) (v x)) ∧ Flow (fun x=>secondOut b B (f x) (p x) (v x)):=by
  have qr x:nextQ b (tilt (f x) (p x)) (v x)∈Ioo (0:ℝ) 1:=by
    cases b
    · exact (pure_band (A x) (cold x) (range x) (Q x)).2.1
    · exact (bounds (A x) false (Q x)).1
  have q:=odds_cont B (q_cont b (tilt_cont F P) V) qr
  have az x:(f x).a≠0:=by change 1-(f x).δ≠0;linarith only [(A x).delta.2]
  have node:=chart_cont F az true (tilt_cont F P) P.h q
  exact ⟨q,node,iter f F B _ node _⟩
end LogisticUniformCollision.HighBox
