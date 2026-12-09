import LongTails.Proofs.SeparableLogisticRelay.RelayRouteSetup
import LongTails.Proofs.SeparableLogisticRelay.CollisionStartPath
namespace LogisticUniformCollision.Param.Route
open Replay Warm Set
lemma near_live {B:ℝ} {f:Frame} {w:State} (C:Corridor B f w) (raw:|w.X f B|≤8) (high:Bool)
    (q:Warm.r B f w 0 1∈Icc (if high then 55/100 else 14/100:ℝ) (if high then 86/100 else 37/100))
    (j:ℕ) (lt:j<3):∃i,Replay.margin (orbit B f w j) f i≤0:=by
  have t:Warm.r B f w 0 1∈Icc (1/8:ℝ) (7/8):=by cases high <;> norm_num at q ⊢ <;> exact ⟨by linarith only [q.1],by linarith only [q.2]⟩
  have R:=corridor_near C raw t
  have live:∃i,1/2<Warm.r B f w j i:=by
    interval_cases j
    · exact ⟨0,by linarith only [R.first]⟩
    · exact ⟨1,by linarith only [R.middleSecond]⟩
    · exact ⟨0,by linarith only [R.lastFirst]⟩
  obtain ⟨i,m⟩:=live
  have eq:Warm.r B f w j i=Real.sigmoid (-(B*Replay.margin (orbit B f w j) f i)):=by fin_cases i <;> rfl
  refine ⟨i,?_⟩
  by_contra! bad
  have neg:-(B*Replay.margin (orbit B f w j) f i)≤0:=neg_nonpos.mpr (mul_nonneg (by linarith only [C.large]) bad.le)
  have sm:=Real.sigmoid_monotone neg
  rw [Real.sigmoid_zero,←eq] at sm;linarith only [sm,m]
lemma state_at {B c e:ℝ} (j:ℕ):
    orbit B (F B c e) Physical.zero (1+time (rounds B+1)+3*j)=P B c e j:=by
  rw [orbit_add,orbit_add]
  have one:orbit B (F B c e) Physical.zero 1=State.start (F B c e):=by simpa [orbit] using Physical.first B (F B c e)
  rw [one];rfl
lemma past_live {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) {j:ℕ} {adr:ℕ→Bool} (hist:past B c j adr e)
    (t:ℕ) (le:t<1+time (rounds B+1)+3*j):
    ∃i,Replay.margin (orbit B (F B c e) Physical.zero t) (F B c e) i≤0:=by
  let t0:=1+time (rounds B+1)
  by_cases early:t≤t0
  · exact physicalLive large cp (clamp e) hist.2.1 t early
  let k:=(t-t0)/3;let i:=(t-t0)%3
  have fin:i<3:=Nat.mod_lt _ (by decide)
  have klt:k<j:=by change t<t0+3*j at le;dsimp only [k];omega
  have cal:t=t0+3*k+i:=by dsimp only [k,i];omega
  rw [cal,orbit_add,state_at]
  obtain ⟨cor,raw,sym⟩:=hist.2.2 k klt
  exact near_live cor raw (adr k) sym i fin
end LogisticUniformCollision.Param.Route
