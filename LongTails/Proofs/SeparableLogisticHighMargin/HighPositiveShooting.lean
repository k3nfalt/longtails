import LongTails.Proofs.SeparableLogisticHighMargin.HighPositivePhysical
namespace LogisticUniformCollision.HighBox.Scene
open Real Set Replay HighWarm HighPulse LongTails.Proofs.SeparableLogisticBlockShooting LongTails.Proofs.SeparableLogisticBoxInverse
lemma admit_cycle (S:Scene):Admissible S.scheme:=by
  constructor
  · apply faces_aux S.embed S.init (S.zCont 0) (S.wCont 0).1
    · intro x;have tr:slot S.K 0=0:=by simp [slot]
      have h:=(S.zRange 0 x).1;rw [tr] at h;change S.Z 0 x∈Icc ((S.f x).δ/50) (3*(S.f x).δ/25);simpa [loRail,hiRail] using h
    · intro x;change |S.x₀ 0 x|≤(S.f x).δ/100;exact (S.xBounds 0 x).1.trans (by linarith only [(S.env x).delta.1])
  · exact fun x=>⟨(S.env x).delta.1,S.space x⟩
  · exact fun i=>⟨tilt_cont S.shape (S.outCont i).2.2,S.zCont (i.val+1)⟩
  · intro i p;fin_cases p
    · exact ⟨second_cont S.shape (S.wCont i).2.2,(S.outCont i).1⟩
    · exact ⟨first_cont (S.outCont i).2.2,(S.wCont (i.val+1)).1⟩
  · exact fun i _=>⟨(S.outCont i).2.2.h,S.hCont (i.val+1)⟩
  · exact fun i x=>(S.zRange (i.val+1) x).1
  · intro i slot x
    have off:S.burstAt i=false:=by simp [burstAt,slot.ne]
    have z:S.scheme.zStart i x=S.Z i x:=by change rail _ _ (x.val (slow i))=rail _ _ (S.val slow i x);rw [S.val_eq];rfl
    rw [z];change (1+7*(S.f x).δ/4)*S.Z i x≤tilt (S.f x) (secondOut (S.burstAt i) S.B (S.f x) (S.p i x) (S.kn i 1 x)) ∧ tilt (S.f x) (secondOut (S.burstAt i) S.B (S.f x) (S.p i x) (S.kn i 1 x))≤(1+9*(S.f x).δ/4)*S.Z i x
    have q:=regular (S.env x) (S.cold x) (S.val_mem (fun k=>fast k 0) i x) (S.val_mem (fun k=>fast k 1) i x) (S.zRange i x).2 (S.hSafe i x).1
    rw [off];exact ⟨q.1,q.2.1⟩
  · intro i slot x
    have on:S.burstAt i=true:=by simp [burstAt,slot]
    have z:S.scheme.zStart i x=S.Z i x:=by change rail _ _ (x.val (slow i))=rail _ _ (S.val slow i x);rw [S.val_eq];rfl
    rw [z];change S.Z i x-(S.f x).δ/20≤tilt (S.f x) (secondOut (S.burstAt i) S.B (S.f x) (S.p i x) (S.kn i 1 x)) ∧ tilt (S.f x) (secondOut (S.burstAt i) S.B (S.f x) (S.p i x) (S.kn i 1 x))≤S.Z i x-3*(S.f x).δ/100
    have q:=reset (S.env x) (S.cold x) (S.factor x) (S.val_mem (fun k=>fast k 0) i x) (S.val_mem (fun k=>fast k 1) i x) (S.zRange i x).2 (S.hSafe i x).1 ((S.hSafe i x).2 i.isLt.le)
    rw [on];exact ⟨q.1,q.2.1⟩
  · intro i p x;fin_cases p
    · exact (S.xBounds i x).2
    · exact (S.xBounds (i.val+1) x).1
  · intro i p x;fin_cases p
    · exact (signed i x).1
    · exact (signed i x).2.2.1
  · intro i p x;fin_cases p
    · exact (signed i x).2.1
    · exact (signed i x).2.2.2
  · exact fun i _ x=>charge i x
  · intro i a x;cases a
    change LongTails.Proofs.SeparableLogisticBlockShooting.mix _ _ (S.val (fun k=>forward k ()) i x)=_
    rw [S.val_eq];rfl
  · intro x _ i z m h;exact S.local_physical i x z (m 0) (m 1) (h ())
lemma full_run (S:Scene):
    ∃x:S.Domain,∀t<offset S.J S.m+travel S.j+elapsed (length S.K) S.N,
      S.good x (orbit S.B (S.f x) Physical.zero t):=by
  obtain ⟨x,ext,_,live⟩:=sustain S.scheme (admit_cycle S)
  have early:=exact_warm S.embed S.init (S.Z 0) (S.x₀ 0) x ext
  let d:=offset S.J S.m+travel S.j
  let f:=S.f x;let w:=S.pre x
  have joint:orbit S.B f Physical.zero d=w:=early.1
  have match':S.w₀ 0 x=w:=by
    have a:w.first=S.x₀ 0 x:=early.2.2.1;have z:tilt f w=S.Z 0 x:=early.2.1
    have non:f.a≠0:=by change 1-f.δ≠0;linarith only [(S.env x).delta.2]
    change chart false f (S.Z 0 x) (S.H 0 x) (S.x₀ 0 x)=w
    rw [←a,←z];exact chart_back non false _
  refine ⟨x,?_⟩;intro t lt
  by_cases prelim:t<d
  · obtain ⟨i,b⟩:=early.2.2.2 t prelim;refine ⟨i,?_⟩
    change f.δ/100≤weights S.B f (orbit S.B f Physical.zero t) i at ⊢
    change 1/2≤weights S.B f (orbit S.B f Physical.zero t) i at b
    have r:f.δ≤1/10^6:=(S.env x).delta.2;linarith only [r,b]
  · let i:=t-d
    have eq:t=d+i:=by dsimp only [i];omega
    have il:i<elapsed (length S.K) S.N:=by change t<d+elapsed (length S.K) S.N at lt;omega
    rw [eq];change S.good x (orbit S.B f Physical.zero (d+i));rw [orbit_add,joint,←match']
    exact live i il
end LogisticUniformCollision.HighBox.Scene
