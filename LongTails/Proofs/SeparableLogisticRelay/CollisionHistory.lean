import LongTails.Proofs.SeparableLogisticRelay.CollisionTail
namespace LogisticUniformCollision
namespace Replay
lemma free_succ (f:Frame) (B:ℝ) (j:ℕ) :
    (State.nominal f (j+1)).S f B=(State.nominal f j).S f B + State.C f B+f.d*State.A f B := by
  have d:=State.axial (State.nominal f j) f B 0 0
  simpa only [nominal_succ,State.oldReturn,add_zero,sub_zero,mul_zero] using d
lemma history {f:Frame} {B η err:ℝ} (C:Control B η f) {s t:ℕ} (st:s≤t)
    (beginRegion:Region (run B f s)) (beginS: -(B*η)≤(run B f s).S f B)
    (beginErr : (State.nominal f s).S f B-err≤(run B f s).S f B)
    (hgt:∀ j,s≤j→j<t→(run B f j).h+11*f.s≤1/1000000)
    (old:∀ j,s≤j→j<t→danger B f j≤1/1000) :
    Region (run B f t) ∧ -(B*η)≤(run B f t).S f B ∧
    (State.nominal f t).S f B-err-((t:ℝ)-(s:ℝ))*(B*f.δ/10)≤(run B f t).S f B := by
  induction t,st using Nat.le_induction with
  | base =>exact ⟨beginRegion,beginS,by simpa only [sub_self,zero_mul,sub_zero] using beginErr⟩
  | succ t h ih =>
    have prev:=ih (fun j a b=>hgt j a (by omega)) (fun j a b=>old j a (by omega))
    obtain ⟨U,g,charge,_,_⟩:=stateStep C (old t h (by omega)) prev.1 (hgt t h (by omega)) prev.2.1
    rw [free_succ,Nat.cast_add_one]
    refine ⟨U,prev.2.1.trans g,?_⟩
    nlinarith only [charge,prev.2.2]
end Replay
end LogisticUniformCollision
