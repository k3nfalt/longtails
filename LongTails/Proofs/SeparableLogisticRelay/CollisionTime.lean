import LongTails.Proofs.SeparableLogisticRelay.CollisionLive
import LongTails.Proofs.SeparableLogisticRelay.CollisionExecution
namespace LogisticUniformCollision
namespace Param
open Replay
lemma seedLive {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) (j:ℕ) (jt:j<3):
    let f:=frame (V (rounds B)) c e
    ∃ i,Replay.margin (orbit B f (State.start f) j) f i≤0 :=by
  intro f
  obtain ⟨C,E,_,_,_,_⟩:=setup large cp ep
  have t:=abs_le.mp C.fine
  have th:|f.θ-3/4|≤1/1000:=by linarith only [C.fine]
  have δ:f.δ∈Set.Icc (0:ℝ) (1/100000):=⟨C.delta.1,by linarith only [C.delta.2]⟩
  have s:f.s∈Set.Icc (0:ℝ) (1/100000):=⟨C.scale.1,by linarith only [C.scale.2,C.delta.2]⟩
  have aa:|f.θ|≤1:=abs_le.mpr ⟨by linarith only [t.1],by linarith only [t.2]⟩
  have δa:|f.δ|≤1/2:=by rw [abs_of_nonneg δ.1];linarith only [δ.2]
  have sa:|f.s|≤1:=by rw [abs_of_nonneg s.1];linarith only [s.2]
  have small:=E 0 (by omega)
  change 11*(3*(3:ℝ)*Real.exp (-(B*m)))≤μ/10000 at small
  have sm:33*(3:ℝ)*Real.exp (-(B*m))≤m:=by dsimp only [m,μ] at small ⊢;linarith only [small]
  have margins:=seedMargins C.coef C.order th δ s
  have tracked:=shadow C.coef C.bp.le (show 0≤m by norm_num [m,μ]) (seed f) light aa δa C.order sa 3 (by simpa using sm)
    (by intro j hj i;obtain ⟨a,b⟩|⟨a,b⟩:=margins j hj i
        · exact Or.inl ⟨a,by dsimp [m,μ];linarith only [b]⟩
        · exact Or.inr ⟨a,by dsimp [m,μ];linarith only [b]⟩)
    (seedStep f) j jt.le
  have on:∃ i,light j i=1:=by interval_cases j <;> first |exact ⟨0,rfl⟩|exact ⟨1,rfl⟩
  obtain ⟨i,hi⟩:=on
  have score:Replay.margin (seed f j) f i≤ -(1/10:ℝ):=by
    rcases margins j jt i with a|a
    · linarith only [hi,a.1]
    · exact a.2
  have m1:=allMove tracked C.coef (by positivity) i
  have d:(j:ℝ)≤3:=by exact_mod_cast jt.le
  have q:=mul_le_mul_of_nonneg_right d (Real.exp_pos (-(B*m))).le
  refine ⟨i,?_⟩
  change |Replay.margin (orbit B f (State.start f) j) f i - Replay.margin (seed f j) f i|≤_ at m1
  dsimp only [m,μ] at sm q m1
  nlinarith only [(abs_le.mp m1).2,q,sm,score]
lemma physicalLive {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ):
    let J:=rounds B;let f:=frame (V J) c e
    (∀ j≤J,danger B f j≤1/1000) → ∀ t≤1+time (J+1), ∃ i,Replay.margin (orbit B f Physical.zero t) f i≤0 :=by
  intro J f safe t le
  cases t with
  | zero=>exact ⟨0,by change (0:ℝ)+0≤0;norm_num⟩
  | succ t=>
    have one:orbit B f Physical.zero 1=State.start f:=by simpa [orbit] using Physical.first B f
    rw [show t+1=1+t by omega,orbit_add,one]
    by_cases early:t<3
    · exact seedLive large cp ep t early
    let j:=(t-3)/11;let i:=(t-3)%11
    have ri:i<11:=Nat.mod_lt _ (by decide)
    have cal:t=time j+i:=by dsimp [j,i,time];omega
    rw [cal,orbit_add]
    change ∃ l,Replay.margin (orbit B f (run B f j) i) f l≤0
    have jl:j≤J+1:=by dsimp [time,j] at *;omega
    by_cases h:j≤J
    · exact sweepLive large cp ep h (fun z zz=>safe z (zz.trans h)) ⟨i,ri⟩
    · have je:j=J+1:=by omega
      have iz:i=0:=by dsimp only [time] at cal le;omega
      rw [je,iz];change ∃i,Replay.margin (run B f (J+1)) f i≤0
      obtain ⟨_,_,_,_,_,sj,_,_,_⟩:=counts large
      obtain ⟨C,_,H,_,_,_⟩:=setup large cp ep
      have P:=prior large cp ep (t:=J) le_rfl sj (fun j jj=>safe j jj.le)
      exact sign_live (initialSigns C.coef (stateStep C (safe J le_rfl) P.1 (H J (by omega)) P.2.1).1)
end Param
end LogisticUniformCollision
