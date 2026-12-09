import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveScene
namespace LogisticUniformCollision.HighBox.Scene
open Real Set Replay HighWarm HighPulse LongTails.Proofs.SeparableLogisticBlockShooting LongTails.Proofs.SeparableLogisticBoxInverse
lemma shape (S:Scene):Shape S.f:=(inputs S.embed S.init).1
lemma preflow (S:Scene):Flow S.pre:=(transit S.embed S.init).2.1
lemma zCont (S:Scene) (i:ℕ):Continuous (S.Z i):=by
  have d:=S.shape.d;have v:=S.val_cont slow i
  change Continuous fun x=>rail (S.f x).δ (slot S.K i) (S.val slow i x)
  dsimp only [rail,loRail,hiRail,LongTails.Proofs.SeparableLogisticBlockShooting.mix];fun_prop
lemma hCont (S:Scene) (i:ℕ):Continuous (S.H i):=by
  cases i with
  | zero=>exact S.preflow.h
  | succ i=>
    have h:=S.preflow.h;have s:=S.shape.s;have v:=S.val_cont (fun k=>forward k ()) i
    change Continuous fun x=>LongTails.Proofs.SeparableLogisticBlockShooting.mix (S.pre x).h ((S.pre x).h+rent S.K (i+1) (S.f x).s S.ν) (S.val (fun k=>forward k ()) i x)
    dsimp only [rent,LongTails.Proofs.SeparableLogisticBlockShooting.mix];fun_prop
lemma wCont (S:Scene) (i:ℕ):Continuous (S.x₀ i) ∧ Flow (S.w₀ i) ∧ Flow (S.p i):=
  first_continuous S.shape S.env S.cold (S.zCont i) (S.hCont i) (S.val_cont _ _) (S.val_mem _ _) (S.zWide i)
lemma pRange (S:Scene) (i:ℕ) (x:S.Domain):tilt (S.f x) (S.p i x)∈Icc ((S.f x).δ/100) (S.f x).δ:=
  (opening (S.env x) (S.cold x) (S.val_mem _ _ x) (S.zRange i x).2 (S.hSafe i x).1).1
lemma outCont (S:Scene) (i:ℕ):Continuous (S.x₁ i) ∧ Flow (S.w₁ i) ∧ Flow (S.out i):=
  second_continuous S.shape S.env S.cold (S.burstAt i) (S.wCont i).2.2 (S.val_cont _ _) (S.val_mem _ _) (S.pRange i)
lemma xBounds (S:Scene) (i:ℕ) (x:S.Domain):|S.x₀ i x|≤(S.f x).δ/10000 ∧ |S.x₁ i x|≤(S.f x).δ/10000:=by
  let f:=S.f x;let p:=S.p i x
  have A:=S.env x;have z:=S.pRange i x
  refine ⟨(pure_band A (S.cold x) (S.zWide i x) (S.val_mem _ _ x)).2.2,?_⟩
  unfold x₁;cases b:S.burstAt i
  · exact (pure_band A (S.cold x) z (S.val_mem _ _ x)).2.2
  · let u:=S.kn i 1 x
    have q:knob false 0 u∈Icc (18/100:ℝ) (32/100):=(bounds A false (S.val_mem _ _ x)).2.2.1 rfl
    apply odds_width A.positive (by linarith only [A.delta.1]) (show knob false 0 u∈Icc (1/10:ℝ) (1-1/10) from ⟨by linarith only [q.1],by linarith only [q.2]⟩)
    exact (S.cold x).trans_lt (by linarith only [A.small,A.delta.2])
lemma signed {S:Scene} (i:Fin S.N) (x:S.Domain):
    (x.val (fast i 0)=0 → (S.f x).δ/10000≤(S.p i x).second (S.f x)) ∧
    (x.val (fast i 0)=1 → (S.p i x).second (S.f x)≤ -((S.f x).δ/10000)) ∧
    (x.val (fast i 1)=0 → (S.f x).δ/10000≤(S.out i x).first) ∧
    (x.val (fast i 1)=1 → (S.out i x).first≤ -((S.f x).δ/10000)):=by
  have be (a:Fin 2):S.kn i a x=x.val (fast i a):=S.val_eq _ _ _
  have pg:=opening (S.env x) (S.cold x) (S.val_mem (fun k=>fast k 0) i x) (S.zRange i x).2 (S.hSafe i x).1
  refine ⟨fun h=>pg.2.2.2.2.1 ((be 0).trans h),fun h=>pg.2.2.2.2.2.1 ((be 0).trans h),?_⟩
  unfold out;cases S.burstAt i
  · have q:=regular (S.env x) (S.cold x) (S.val_mem (fun k=>fast k 0) i x) (S.val_mem (fun k=>fast k 1) i x) (S.zRange i x).2 (S.hSafe i x).1
    exact ⟨fun h=>q.2.2.2.1 ((be 1).trans h),fun h=>q.2.2.2.2.1 ((be 1).trans h)⟩
  · have q:=reset (S.env x) (S.cold x) (S.factor x) (S.val_mem (fun k=>fast k 0) i x) (S.val_mem (fun k=>fast k 1) i x) (S.zRange i x).2 (S.hSafe i x).1 ((S.hSafe i x).2 i.isLt.le)
    exact ⟨fun h=>q.2.2.2.1 ((be 1).trans h),fun h=>q.2.2.2.2.1 ((be 1).trans h)⟩
lemma charge {S:Scene} (i:Fin S.N) (x:S.Domain):
    (S.out i x).h∈Icc (S.pre x).h ((S.pre x).h+rent S.K (i.val+1) (S.f x).s S.ν):=by
  let f:=S.f x;let a:=S.H i x;let θ:=S.ν
  obtain ⟨l,h⟩:=S.hRange i x;change _≤a at l;change a≤_ at h
  rw [rent_step];unfold out;by_cases clock:slot S.K i=S.K
  · simp only [burstAt,clock,decide_true,ite_true]
    have q:=(reset (S.env x) (S.cold x) (S.factor x) (S.val_mem (fun k=>fast k 0) i x) (S.val_mem (fun k=>fast k 1) i x) (S.zRange i x).2 (S.hSafe i x).1 ((S.hSafe i x).2 i.isLt.le)).2.2.1
    change (secondOut true S.B (S.f x) (S.p i x) (S.kn i 1 x)).h-a∈Icc 0 (3*(S.f x).s) at q
    constructor <;> linarith only [q.1,q.2,l,h,mul_nonneg (S.sr x).1 (S.np x)]
  · simp only [burstAt,clock,decide_false,ite_false,add_zero]
    have q:=(regular (S.env x) (S.cold x) (S.val_mem (fun k=>fast k 0) i x) (S.val_mem (fun k=>fast k 1) i x) (S.zRange i x).2 (S.hSafe i x).1).2.2.1
    change (secondOut false S.B (S.f x) (S.p i x) (S.kn i 1 x)).h-a∈Icc 0 (2*(S.f x).s*S.ν) at q
    constructor <;> linarith only [q.1,q.2,l,h]
end LogisticUniformCollision.HighBox.Scene
