import LongTails.Proofs.SeparableLogisticNestedPair.FiveTiming

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting

open SeparableLogisticMixedBurn (State Good terminal)
open SeparableLogisticThreeSampleTime (epochs pairs noise)
open ExpandedClock (horizon)
open Startup (integerState)
noncomputable section

structure CalendarSize (c v : ℝ) where
  N : ℤ
  δ : ℝ
  r : ℝ
  burn : ℕ
  odd : Odd N
  integer : 100000≤N
  scale : Scales δ r (N:ℝ) c (noise δ 16384) (resolution c v) (pairs δ 16384) (epochs δ)
  term : terminal N (integerState N burn)
  live : ∀i<burn,Good N (integerState N i) ∧ ¬terminal N (integerState N i)
  low : c*v^2/10^22<(horizon burn (epochs δ) (pairs δ 16384) (sweepLength c):ℝ)
  high : (horizon burn (epochs δ) (pairs δ 16384) (sweepLength c):ℝ)≤c^4

lemma chooseCalendarAt {c v : ℝ} (large : (10:ℝ)^100≤v) (phys:v≤c) :
    ∃D : CalendarSize c v, (D.burn:ℝ)≤24*(D.N:ℝ)+10 ∧ (D.N:ℝ)≤v ∧ v≤10^9*(D.N:ℝ) := by
  let orig:=v/10^6
  have big : 10^9≤orig := by dsimp [orig];linarith only [large]
  obtain ⟨u,pos,lo,hi⟩:=SeparableLogisticShiftedScale.select_size big
  let N : ℤ:=2*(u:ℤ)+1
  have cast : (N:ℝ)=2*(u:ℝ)+1 := by dsimp [N];push_cast;ring
  rw [←cast] at pos lo hi
  let δ:=1/(107*(N:ℝ)+1)
  let r:=1/(orig-2/δ)
  have scale : SeparableLogisticShiftedShape.Scale δ r ((N:ℝ)/2) := SeparableLogisticShiftedShape.scale pos lo hi
  have dn : 0<107*(N:ℝ)+1 := by linarith only [pos]
  have eq : δ*(107*(N:ℝ)+1)=1 := by dsimp [δ];field_simp
  have cl : 4520/1000≤orig*δ := by simpa only [δ,one_div,div_eq_mul_inv,one_mul] using lo
  have cu : orig*δ≤4524/1000 := by simpa only [δ,one_div,div_eq_mul_inv,one_mul] using hi
  have pitch : (10:ℝ)^6≤v*δ ∧ v*δ≤10^7 := by dsimp only [orig] at cl cu;constructor <;> linarith only [cl,cu]
  have nlow := (le_div_iff₀ dn).mp lo
  have nhigh := (div_le_iff₀ dn).mp hi
  dsimp only [orig] at nlow nhigh
  have ni : (100000:ℤ)≤N := by exact_mod_cast pos
  have good : Good N ⟨-1,1,1⟩ := by
    refine ⟨by decide,le_rfl,by change 1≤N;omega,le_rfl,?_,⟨u,?_⟩,⟨0,by decide⟩,by intro h;contradiction⟩
    · change 1-1≤6*N;omega
    · change 1=N-2*(u:ℤ);dsimp only [N];ring
  obtain ⟨b,bcap,term,live⟩:=SeparableLogisticPivotActions.choice (show 2≤N by omega) _ good
  have bu : (b:ℤ)≤24*N+10 := by dsimp only [SeparableLogisticMixedBurn.rank] at bcap;omega
  have D:=actualHorizon large phys scale.pos scale.tiny pos eq pitch b (by exact_mod_cast bu : (b:ℝ)≤24*(N:ℝ)+10)
  exact ⟨⟨N,δ,r,b,⟨u,rfl⟩,ni,resource_scales scale large phys pos (by linarith only [nlow,pos])
    (by linarith only [nhigh,pos]) pitch.1,term,live,D.1,D.2⟩,by exact_mod_cast bu,by linarith only [nlow,pos],by linarith only [nhigh,pos]⟩

lemma chooseCalendar {c v : ℝ} (large : (10:ℝ)^100≤v) (phys : v≤c) : Nonempty (CalendarSize c v) :=
  let ⟨D,_⟩:=chooseCalendarAt large phys
  ⟨D⟩

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
