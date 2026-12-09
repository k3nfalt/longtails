import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxSeed
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxMacro
namespace LogisticUniformCollision.HighBox
open Replay HighWarm Adjustable Real Set LongTails.Proofs.SeparableLogisticBoxInverse
variable {X:Type*} [TopologicalSpace X]
structure Flow (p:X→State):Prop where
  l:Continuous fun x=>(p x).lam
  e:Continuous fun x=>(p x).E
  h:Continuous fun x=>(p x).h
structure Shape (f:X→Frame):Prop where
  d:Continuous fun x=>(f x).δ
  t:Continuous fun x=>(f x).θ
  k:Continuous fun x=>(f x).k
  s:Continuous fun x=>(f x).s
lemma cin (f:X→Frame) (F:Shape f) (B:ℝ) (p:X→State) (P:Flow p) :
    let u₀:=fun x=>Real.sigmoid (-(B*(p x).first))
    let Y:=fun x=>Real.sigmoid (-(B*(p x).second (f x)))
    let Z:=fun x=>Real.sigmoid (-(B*(p x).third (f x)))
    Continuous u₀ ∧ Continuous Y ∧ Continuous Z := by
  rcases F with ⟨d,t,k,s⟩;rcases P with ⟨l,e,h⟩
  dsimp only [State.first,State.second,State.third,Frame.a,Frame.b,Frame.K]
  refine ⟨?_,?_,?_⟩ <;> fun_prop
lemma advance (f:X→Frame) (F:Shape f) (B:ℝ) (p:X→State) (P:Flow p):
    Flow (fun x=>realStep B (f x) (p x)) :=by
  obtain ⟨ux,Y,Z⟩:=cin f F B p P
  rcases F with ⟨d,t,k,s⟩;rcases P with ⟨l,e,h⟩
  let a:=fun x=>Real.sigmoid (-(B*(p x).first))
  let b:=fun x=>Real.sigmoid (-(B*(p x).second (f x)))
  let c:=fun x=>Real.sigmoid (-(B*(p x).third (f x)))
  change Continuous a at ux;change Continuous b at Y;change Continuous c at Z
  constructor
  · change Continuous fun x=>(p x).lam+a x-b x-(f x).θ*c x;fun_prop
  · change Continuous fun x=>(p x).E+(f x).δ*(b x-(f x).k*c x);fun_prop
  · change Continuous fun x=>(p x).h+(f x).s*c x;fun_prop
lemma iter (f:X→Frame) (F:Shape f) (B:ℝ) (p:X→State) (P:Flow p) (j:ℕ) :
    Flow (fun x=>orbit B (f x) (p x) j) :=by
  induction j with
  | zero=>simpa [orbit] using P
  | succ j ih=>
    have eq (x:X): orbit B (f x) (p x) (j+1)=realStep B (f x) (orbit B (f x) (p x) j):=Function.iterate_succ_apply' ..
    simp only [eq]
    exact advance f F B _ ih

lemma shape {c:ℝ} {d k:X→ℝ} (hd:Continuous d) (hk:Continuous k) (dp:∀x,0<d x) (pos:∀x,0<c-2/d x):
    Shape (fun x=>axes c (k x) (d x)):=by
  refine ⟨hd,continuous_const,hk,?_⟩
  change Continuous (fun x=>(1+3/4+2*k x)^2/(c-2/d x))
  apply Continuous.div (by fun_prop) (continuous_const.sub (continuous_const.div hd (fun x=>(dp x).ne'))) (fun x=>(pos x).ne')
lemma enter {B:ℝ} {f:X→Frame} {z h q:X→ℝ} (F:Shape f) (cz:Continuous z) (ch:Continuous h) (cq:Continuous q) (pos:∀x,q x∈Ioo (0:ℝ) 1):
    Flow (fun x=>entry B (f x) (z x) (h x) (q x)):=by
  have qp (x):q x≠0:=(pos x).1.ne'
  have rp (x):0<1-q x:=sub_pos.mpr (pos x).2
  have rat:Continuous fun x=>(1-q x)/q x:=(continuous_const.sub cq).div cq qp
  have sc:Continuous fun x=>odds (q x)/B := ((rat.log (fun x=>(div_pos (rp x) (pos x).1).ne'))).div_const B
  obtain ⟨cd,_,_,_⟩:=F
  constructor <;> dsimp only [entry,clampSecond,Frame.a] <;> fun_prop
lemma warm_evolve {B ν:ℝ} {f:X→Frame} {z h m:X→ℝ} (hot:Bool) (F:Shape f) (A:∀x,Env B ν (f x))
    (cz:Continuous z) (ch:Continuous h) (cm:Continuous m) (u:∀x,m x∈Icc (0:ℝ) 1):
    Flow (fun x=>evolve hot B (f x) (z x) (h x) (m x)):=by
  have kq:Continuous fun x=>knob hot (f x).δ (m x):=by
    have d:=F.d;cases hot <;> simp only [knob,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  exact iter f F B _ (enter F cz ch kq (fun x=>(bounds (A x) hot (u x)).1)) _
lemma tilt_cont {f:X→Frame} {p:X→State} (F:Shape f) (P:Flow p):Continuous fun x=>tilt (f x) (p x):=by
  have e:=P.e;have l:=P.l;have d:=F.d;dsimp only [tilt];fun_prop
lemma first_cont {p:X→State} (P:Flow p):Continuous fun x=>(p x).first:=by
  have l:=P.l;have e:=P.e;dsimp only [State.first];fun_prop
lemma second_cont {f:X→Frame} {p:X→State} (F:Shape f) (P:Flow p):Continuous fun x=>(p x).second (f x):=by
  have l:=P.l;have e:=P.e;have d:=F.d;dsimp only [State.second,Frame.a];fun_prop
lemma cont_seed {B:ℝ} {f:X→Frame} {t:X→ℝ} (F:Shape f) (ct:Continuous t) (J m:ℕ):
    Flow (fun x=>seed (f x) B (t x) J m):=by
  have p0:Flow fun x=>State.start (f x):=by
    obtain ⟨d,θ,k,s⟩:=F;constructor <;> dsimp only [State.start] <;> fun_prop
  let p (x:X):=burnEnd (f x) B J
  have P:Flow p:=iter f F B _ p0 _
  obtain ⟨u,v,_⟩:=cin f F B p P
  have tap:Flow fun x=>tapped B (t x) (f x) (p x):=by
    obtain ⟨d,θ,k,s⟩:=F;obtain ⟨l,e,h⟩:=P
    constructor
    · change Continuous fun x=>(p x).lam+sigmoid (-(B*(p x).first))-sigmoid (-(B*(p x).second (f x)))-(f x).θ*t x;fun_prop
    · change Continuous fun x=>(p x).E+(f x).δ*(sigmoid (-(B*(p x).second (f x)))-(f x).k*t x);fun_prop
    · change Continuous fun x=>(p x).h+(f x).s*t x;fun_prop
  exact iter f F B _ (advance f F B _ tap) _
end LogisticUniformCollision.HighBox
