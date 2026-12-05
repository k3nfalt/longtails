import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveClock
import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveReset
import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveContinuity
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxFaces
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxExact
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm HighPulse Adjustable LongTails.Proofs.SeparableLogisticBlockShooting LongTails.Proofs.SeparableLogisticBoxInverse
structure Scene where
  B:ℝ
  c:ℝ
  ν:ℝ
  d:ℝ
  J:ℕ
  m:ℕ
  j:ℕ
  K:ℕ
  N:ℕ
  init:Schedule B c ν J m j d
  low:exp (-(B*(d/200000)))≤ν
  spacing:∀δ∈Icc (99*d/100) (101*d/100), (K:ℝ)*δ∈Icc (6/25:ℝ) (13/50)
  height:∀i≤N,∀{s:ℝ},s∈Icc (0:ℝ) (50/c) → rent K i s ν≤1/100
namespace Scene
abbrev Index (S:Scene):=CycleIndex (Ports S.j) Unit S.N
abbrev Domain (S:Scene):=Box S.Index
def embed (S:Scene):Ports S.j→S.Index:=Sum.inl
noncomputable def f (S:Scene):S.Domain→Frame:=bodyAt S.embed S.c S.d S.J
noncomputable def pre (S:Scene):S.Domain→State:=handoff S.embed S.B S.c S.d S.J S.m
noncomputable def val (S:Scene) (ind:Fin S.N→S.Index) (i:ℕ) (x:S.Domain):ℝ:=if lt:i<S.N then x.val (ind ⟨i,lt⟩) else 1/2
lemma val_eq (S:Scene) (ind:Fin S.N→S.Index) (i:Fin S.N) (x:S.Domain):S.val ind i x=x.val (ind i):=by simp [val,i.isLt]
lemma val_cont (S:Scene) (ind:Fin S.N→S.Index) (i:ℕ):Continuous (S.val ind i):=by
  by_cases lt:i<S.N
  · have eq:S.val ind i=(fun x:S.Domain=>x.val (ind ⟨i,lt⟩)):=by funext x;simp [val,lt]
    rw [eq];exact (continuous_apply _).comp continuous_subtype_val
  · have eq:S.val ind i=(fun _:S.Domain=>(1:ℝ)/2):=by funext x;simp [val,lt]
    rw [eq];exact continuous_const
lemma val_mem (S:Scene) (ind:Fin S.N→S.Index) (i:ℕ) (x:S.Domain):S.val ind i x∈Icc (0:ℝ) 1:=by
  dsimp only [val];split <;> first | exact ⟨x.2.1 _,x.2.2 _⟩ | norm_num
noncomputable def Z (S:Scene) (i:ℕ) (x:S.Domain):=rail (S.f x).δ (slot S.K i) (S.val slow i x)
noncomputable def H (S:Scene) (i:ℕ) (x:S.Domain):ℝ:=match i with
  | 0=>(S.pre x).h
  | t+1=>let h:=(S.pre x).h;LongTails.Proofs.SeparableLogisticBlockShooting.mix h (h+rent S.K (t+1) (S.f x).s S.ν) (S.val (fun k=>forward k ()) t x)
noncomputable def kn (S:Scene) (i:ℕ) (p:Fin 2):=S.val (fun k=>fast k p) i
def burstAt (S:Scene) (i:ℕ):Bool:=decide (slot S.K i=S.K)
noncomputable def x₀ (S:Scene) (i:ℕ) (x:S.Domain):=odds (pureQ (S.Z i x) (S.kn i 0 x))/S.B
noncomputable def w₀ (S:Scene) (i:ℕ) (x:S.Domain):=firstNode S.B (S.f x) (S.Z i x) (S.H i x) (S.kn i 0 x)
noncomputable def p (S:Scene) (i:ℕ) (x:S.Domain):=firstOut S.B (S.f x) (S.Z i x) (S.H i x) (S.kn i 0 x)
noncomputable def x₁ (S:Scene) (i:ℕ) (x:S.Domain):=odds (nextQ (S.burstAt i) (tilt (S.f x) (S.p i x)) (S.kn i 1 x))/S.B
noncomputable def w₁ (S:Scene) (i:ℕ) (x:S.Domain):=secondNode (S.burstAt i) S.B (S.f x) (S.p i x) (S.kn i 1 x)
noncomputable def out (S:Scene) (i:ℕ) (x:S.Domain):=secondOut (S.burstAt i) S.B (S.f x) (S.p i x) (S.kn i 1 x)
noncomputable def external (S:Scene):S.Domain→Ports S.j→ℝ:=fun x e=>aux S.embed S.B S.c S.d S.J S.m (S.Z 0) (S.x₀ 0) e x
lemma env (S:Scene) (x:S.Domain):Env S.B S.ν (S.f x):=(prepared S.embed S.init x).env
lemma factor (S:Scene) (x:S.Domain):(S.f x).k∈Icc (1289/1000:ℝ) (1291/1000):=by
  have q:=(tilt_scale S.j (by linarith only [S.init.M] : 100≤total S.J) S.init.length (pick_mem S.embed (.inl 1) x)).2.1
  change total S.J*|(S.f x).k-129/100|≤1/1000 at q
  have t:=mul_le_mul_of_nonneg_right S.init.M (abs_nonneg ((S.f x).k-129/100))
  constructor <;> linarith only [q,t,(abs_le.mp (show |(S.f x).k-129/100|≤1/1000 by linarith only [t,q])).1,(abs_le.mp (show |(S.f x).k-129/100|≤1/1000 by linarith only [t,q])).2]
lemma cold (S:Scene) (x:S.Domain):exp (-(S.B*((S.f x).δ/10000)))≤S.ν:=by
  have r:(S.f x).δ∈Icc (99*S.d/100) (101*S.d/100):=(prepared S.embed S.init x).angle
  apply (exp_le_exp.mpr ?_).trans S.low;nlinarith only [mul_le_mul_of_nonneg_left r.1 (S.env x).positive.le,mul_nonneg (S.env x).positive.le S.init.positive.le]
lemma space (S:Scene) (x:S.Domain):(S.K:ℝ)*(S.f x).δ∈Icc (6/25:ℝ) (13/50):=S.spacing _ (prepared S.embed S.init x).angle
lemma zRange (S:Scene) (i:ℕ) (x:S.Domain):S.Z i x∈Icc (loRail (S.f x).δ (slot S.K i)) (hiRail (S.f x).δ (slot S.K i)) ∧ S.Z i x∈Icc ((S.f x).δ/50) (3*(S.f x).δ/10):=
  rail_mem (S.env x).delta.1 (S.space x) (slot_bound ..) (S.val_mem ..)
lemma zWide (S:Scene) (i:ℕ) (x:S.Domain):S.Z i x∈Icc ((S.f x).δ/100) (S.f x).δ:=by
  obtain ⟨a,b⟩:=(S.zRange i x).2;constructor <;> linarith only [a,b,(S.env x).delta.1]
lemma sr (S:Scene) (x:S.Domain):(S.f x).s∈Icc (0:ℝ) (50/S.c):=⟨(S.env x).leak.1,
  (Adjustable.body (S.env x).band (S.env x).delta.1 (by linarith only [(S.env x).delta.2]) (prepared S.embed S.init x).room).2.2.1⟩
lemma np (S:Scene) (x:S.Domain):0≤S.ν:=(exp_pos _).le.trans (S.env x).ghost
lemma hRange (S:Scene) (i:ℕ) (x:S.Domain):S.H i x∈Icc (S.pre x).h ((S.pre x).h+rent S.K i (S.f x).s S.ν):=by
  cases i with
  | zero=>simp [H,rent]
  | succ i=>apply mix_range (by linarith only [rent_nonneg S.K (i+1) (S.sr x).1 (S.np x)]) (S.val_mem ..)
lemma hSafe (S:Scene) (i:ℕ) (x:S.Domain):10*(S.f x).δ≤S.H i x ∧ (i≤S.N→S.H i x≤1/5):=by
  have q: (S.pre x).h∈Icc (100*(S.f x).δ) (13/100):=height_out S.embed S.init x
  refine ⟨by linarith only [(S.hRange i x).1,q.1,(S.env x).delta.1],fun ht=>?_⟩
  linarith only [q.2,(S.hRange i x).2,S.height i ht (S.sr x)]
end Scene
end LogisticUniformCollision.HighBox
