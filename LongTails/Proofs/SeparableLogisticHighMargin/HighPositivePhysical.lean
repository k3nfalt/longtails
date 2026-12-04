import LongTails.Proofs.SeparableLogisticHighMargin.HighPositiveVector
namespace LogisticUniformCollision.HighBox.Scene
open Real Set Replay HighWarm HighPulse LongTails.Proofs.SeparableLogisticBlockShooting LongTails.Proofs.SeparableLogisticBoxInverse
noncomputable def good (S:Scene) (x:S.Domain) (w:State):=∃i,(S.f x).δ/100≤weights S.B (S.f x) w i
lemma entry_coordinates (S:Scene) (i:ℕ) (x:S.Domain):
    let f:=S.f x;let w:=S.w₀ i x
    w.first=S.x₀ i x ∧ tilt f w=S.Z i x ∧ w.h=S.H i x:=by
  intro f w
  have az:f.a≠0:=by change 1-f.δ≠0;linarith only [(S.env x).delta.2]
  exact chart_coords az false _ _ _
lemma entry_height (S:Scene) (x:S.Domain):S.H 0 x=(S.pre x).h:=rfl
lemma local_physical (S:Scene) (i:Fin S.N) (x:S.Domain)
    (z:tilt (S.f x) (S.out i x)=S.Z (i.val+1) x)
    (a:(S.p i x).second (S.f x)=S.x₁ i x) (b:(S.out i x).first=S.x₀ (i.val+1) x)
    (h:(S.out i x).h=S.H (i.val+1) x):
    (realStep S.B (S.f x))^[length S.K i] (S.w₀ i x)=S.w₀ (i.val+1) x ∧
    ∀j<length S.K i,S.good x ((realStep S.B (S.f x))^[j] (S.w₀ i x)):=by
  let f:=S.f x;let k:=if S.burstAt i then 4 else 1
  have az:f.a≠0:=by change 1-f.δ≠0;linarith only [(S.env x).delta.2]
  have eq:(S.w₁ i x)=S.p i x:=by
    change chart true f (tilt f (S.p i x)) (S.p i x).h (S.x₁ i x)=_;rw [←a];exact chart_back az true _
  have jq:(S.w₀ (i.val+1) x)=S.out i x:=by
    change chart false f (S.Z (i.val+1) x) (S.H (i.val+1) x) (S.x₀ (i.val+1) x)=_;rw [←z,←h,←b];exact chart_back az false _
  have clk:length S.K i=1+k:=by by_cases g:slot S.K i=S.K <;> simp [k,length,burstAt,g]
  have first:S.good x (S.w₀ i x):=⟨0,(opening (S.env x) (S.cold x) (S.val_mem (fun k=>fast k 0) i x) (S.zRange i x).2 (S.hSafe i x).1).2.2.2.2.2.2⟩
  have live (j:ℕ) (lt:j<k):S.good x (orbit S.B f (S.w₁ i x) j):=by
    cases g:S.burstAt i
    · have sz:j=0:=by dsimp only [k] at lt;rw [g] at lt;change j<1 at lt;omega
      rw [sz];change S.good x (secondNode (S.burstAt i) S.B (S.f x) (S.p i x) (S.kn i 1 x));rw [g]
      exact ⟨1,(regular (S.env x) (S.cold x) (S.val_mem (fun k=>fast k 0) i x) (S.val_mem (fun k=>fast k 1) i x) (S.zRange i x).2 (S.hSafe i x).1).2.2.2.2.2⟩
    · have sz:j<4:=by dsimp only [k] at lt;rw [g] at lt;exact lt
      change ∃a,f.δ/100≤weights S.B f (orbit S.B f (secondNode (S.burstAt i) S.B f (S.p i x) (S.kn i 1 x)) j) a;rw [g]
      exact (reset (S.env x) (S.cold x) (S.factor x) (S.val_mem (fun k=>fast k 0) i x) (S.val_mem (fun k=>fast k 1) i x) (S.zRange i x).2 (S.hSafe i x).1 ((S.hSafe i x).2 i.isLt.le)).2.2.2.2.2 j sz
  rw [clk]
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_one];change orbit S.B f (S.p i x) k=_
    rw [←eq,jq];rfl
  · intro t ht;cases t with
    | zero=>exact first
    | succ j=>
      rw [Function.iterate_succ_apply];change S.good x (orbit S.B f (S.p i x) j)
      rw [←eq];exact live j (by omega)
noncomputable def scheme (S:Scene):@Cycle (Ports S.j) Unit State S.N S.K where
  angle x:=(S.f x).δ
  aux:=S.external
  zEnd i x:=tilt (S.f x) (S.out i x)
  zNext i:=S.Z (i.val+1)
  pEnd i p x:=if p=0 then (S.p i x).second (S.f x) else (S.out i x).first
  pNext i p:=if p=0 then S.x₁ i else S.x₀ (i.val+1)
  pRad _ _ x:=(S.f x).δ/10000
  fEnd i _ x:=(S.out i x).h
  fNext i _:=S.H (i.val+1)
  fMin _ _ x:=(S.pre x).h
  fMax i _ x:=(S.pre x).h+rent S.K (i.val+1) (S.f x).s S.ν
  step x:=realStep S.B (S.f x)
  node x i:=S.w₀ i x
  good:=S.good
end LogisticUniformCollision.HighBox.Scene
