import LongTails.Proofs.SeparableLogisticRelay.CollisionReady
namespace LogisticUniformCollision
namespace Param
open Replay
noncomputable def clip (x:ℝ):ℝ:=max (-μ) (min μ x)
lemma clamp (x:ℝ):|clip x|≤μ := by
  dsimp only [clip];rw [abs_le];exact ⟨le_max_left ..,max_le (by norm_num [μ]) (min_le_left ..)⟩
lemma clipped {x:ℝ} (h:x∈Set.Icc (-μ) μ):clip x=x :=by dsimp only [clip];rw [min_eq_right h.2,max_eq_right h.1]
structure ContinuousState (p:ℝ→State):Prop where
  l:Continuous fun x=>(p x).lam
  e:Continuous fun x=>(p x).E
  h:Continuous fun x=>(p x).h
structure ContinuousFrame (f:ℝ→Frame):Prop where
  d:Continuous fun x=>(f x).δ
  t:Continuous fun x=>(f x).θ
  k:Continuous fun x=>(f x).k
  s:Continuous fun x=>(f x).s
lemma cf {N c:ℝ} (n:10^27≤N) (cp:10^24*N≤c) : ContinuousFrame (fun x=>frame N c (clip x)) := by
  let d:=fun x=>(1/152+clip x)/N
  let θ:=3/4-(2/19)/N
  have cont:Continuous clip:=continuous_const.max (continuous_const.min continuous_id)
  have dc:Continuous d:=by dsimp only [d];fun_prop
  have nd (x:ℝ):d x≠0 := (main n cp (clamp x)).1.ne'
  have un (x:ℝ):c-2/(d x)≠0 :=by
    have h:1/200≤N*d x:=(main n cp (clamp x)).2.2.1
    have p:0<d x:=(main n cp (clamp x)).1
    have q:2/(d x)≤400*N:=(div_le_iff₀ p).mpr (by nlinarith only [h])
    have s:0<c-2/d x:=by nlinarith only [n,cp,q]
    exact s.ne'
  refine ⟨dc,continuous_const,continuous_const,?_⟩
  exact continuous_const.div (continuous_const.sub (continuous_const.div dc nd)) un
lemma cin (f:ℝ→Frame) (F:ContinuousFrame f) (B:ℝ) (p:ℝ→State) (P:ContinuousState p) :
    let X:=fun x=>Real.sigmoid (-(B*(p x).first))
    let Y:=fun x=>Real.sigmoid (-(B*(p x).second (f x)))
    let Z:=fun x=>Real.sigmoid (-(B*(p x).third (f x)))
    Continuous X ∧ Continuous Y ∧ Continuous Z := by
  rcases F with ⟨d,t,k,s⟩;rcases P with ⟨l,e,h⟩
  dsimp only [State.first,State.second,State.third,Frame.a,Frame.b,Frame.K]
  refine ⟨?_,?_,?_⟩ <;> fun_prop
lemma advance (f:ℝ→Frame) (F:ContinuousFrame f) (B:ℝ) (p:ℝ→State) (P:ContinuousState p):
    ContinuousState (fun x=>realStep B (f x) (p x)) :=by
  obtain ⟨X,Y,Z⟩:=cin f F B p P
  rcases F with ⟨d,t,k,s⟩;rcases P with ⟨l,e,h⟩
  let a:=fun x=>Real.sigmoid (-(B*(p x).first))
  let b:=fun x=>Real.sigmoid (-(B*(p x).second (f x)))
  let c:=fun x=>Real.sigmoid (-(B*(p x).third (f x)))
  change Continuous a at X;change Continuous b at Y;change Continuous c at Z
  constructor
  · change Continuous fun x=>(p x).lam+a x-b x-(f x).θ*c x;fun_prop
  · change Continuous fun x=>(p x).E+(f x).δ*(b x-(f x).k*c x);fun_prop
  · change Continuous fun x=>(p x).h+(f x).s*c x;fun_prop
lemma iter (f:ℝ→Frame) (F:ContinuousFrame f) (B:ℝ) (p:ℝ→State) (P:ContinuousState p) (j:ℕ) :
    ContinuousState (fun x=>orbit B (f x) (p x) j) :=by
  induction j with
  | zero=>simpa [orbit] using P
  | succ j ih=>
    have eq (x:ℝ): orbit B (f x) (p x) (j+1)=realStep B (f x) (orbit B (f x) (p x) j):=Function.iterate_succ_apply' ..
    simp only [eq]
    exact advance f F B _ ih
lemma allContinuous (f:ℝ→Frame) (F:ContinuousFrame f) (B:ℝ) (j:ℕ) :
    Continuous (fun x=>danger B (f x) j) ∧ Continuous (fun x=>(run B (f x) j).X (f x) B) :=by
  have base:ContinuousState (fun x=>State.start (f x)):=by
    rcases F with ⟨d,t,k,s⟩;constructor <;> dsimp only [State.start] <;> fun_prop
  have w:ContinuousState (fun x=>run B (f x) j):=iter f F B _ base _
  have q:=cin f F B _ w
  have v:ContinuousState (fun x=>orbit B (f x) (run B (f x) j) 3):=iter f F B _ w 3
  have z:=cin f F B _ v
  have y:Continuous (fun x=>atX B (f x) j):=q.2.1
  have zz:Continuous (fun x=>1-atD B (f x) j):=by
    simp only [atD,sub_sub_cancel];exact z.2.2
  have z1:Continuous (fun x=>atD B (f x) j):=by
    have q:Continuous (fun x=>(1:ℝ)-(1-atD B (f x) j)):=continuous_const.sub zz;simpa only [sub_sub_cancel] using q
  refine ⟨y.max z1,?_⟩
  rcases F with ⟨d,t,k,s⟩;rcases w with ⟨l,e,h⟩
  dsimp only [State.X,State.second,Frame.a];fun_prop
end Param
end LogisticUniformCollision
