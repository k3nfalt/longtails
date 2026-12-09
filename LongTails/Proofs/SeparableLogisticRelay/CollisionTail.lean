import LongTails.Proofs.SeparableLogisticRelay.CollisionContinue
import LongTails.Proofs.SeparableLogisticRelay.CollisionCharge
import LongTails.Proofs.SeparableLogisticRelay.CollisionWarm
namespace LogisticUniformCollision
namespace Replay
noncomputable def atX (B:ℝ) (f:Frame) (t:ℕ) := weights B f (run B f t) 1
noncomputable def atD (B:ℝ) (f:Frame) (t:ℕ) := 1-weights B f (orbit B f (run B f t) 3) 2
noncomputable def danger (B:ℝ) (f:Frame) (t:ℕ) := max (atX B f t) (atD B f t)
lemma edges (B:ℝ) (f:Frame) (t:ℕ) : 0≤atX B f t ∧ 0≤atD B f t ∧
    weights B f (run B f t) 1=atX B f t ∧ weights B f (orbit B f (run B f t) 3) 2=1-atD B f t ∧
    Real.sigmoid ((run B f t).X f B)=atX B f t ∧ Real.sigmoid (B*(orbit B f (run B f t) 3).third f)=atD B f t := by
  have lt: weights B f (orbit B f (run B f t) 3) 2≤1:=(Real.sigmoid_lt_one _).le
  refine ⟨(Real.sigmoid_pos _).le,sub_nonneg.mpr lt,rfl,by unfold atD;ring,rfl,?_⟩
  change Real.sigmoid (B*(orbit B f (run B f t) 3).third f)=1-Real.sigmoid (-(B*(orbit B f (run B f t) 3).third f))
  rw [Real.sigmoid_neg];ring
structure Control (B η:ℝ) (f:Frame) where
  coef:Coeff f
  bp:0<B
  delta:f.δ∈Set.Icc (0:ℝ) (1/1000000)
  scale:f.s∈Set.Icc (0:ℝ) f.δ
  phase:f.θ∈Set.Icc (74/100:ℝ) (3/4)
  fine:|f.θ-3/4|≤1/1000000
  order:f.k=4
  small:0≤η ∧ η≤1/1000000
  ghost:440*Real.exp (-B/1000)≤f.δ/1000
  reserve:100*Real.exp (-B/1000)≤η
  drift:0≤State.A f B
lemma stateStep {B η:ℝ} {f:Frame} (C:Control B η f) {j:ℕ}
    (low:danger B f j≤1/1000) (U:Region (run B f j)) (h:(run B f j).h+11*f.s≤1/1000000)
    (south:-(B*η)≤(run B f j).S f B) :
    let V:=(run B f j).S f B
    let V':=(run B f (j+1)).S f B
    Region (run B f (j+1)) ∧ V≤V' ∧ V+State.C f B+f.d*State.A f B-B*f.δ/10 ≤ V' ∧
    (danger B f j=1/1000 → B/3000≤(run B f (j+1)).X f B) ∧ (run B f j).S f B≤B*η := by
  intro V V'
  let q:=run B f j; let x:=atX B f j;let z:=atD B f j
  have E:=edges B f j
  obtain ⟨xp,zp,X,Z,sx,sz⟩:=E
  have xg:x∈Set.Icc (0:ℝ) (1/1000):=⟨xp,(le_max_left ..).trans low⟩
  have zg:z∈Set.Icc (0:ℝ) (1/1000):=⟨zp,(le_max_right ..).trans low⟩
  have δ:=C.delta;have s:=C.scale;have t:=C.fine
  have s2:f.s≤1/1000000:=s.2.trans δ.2
  have ne:0<Real.exp (-B/1000):=Real.exp_pos _
  have small:33*Real.exp (-B/1000)≤1/1000000 := by linarith only [C.ghost,δ.2,ne]
  have sp : Sweep B f q x z := sweep U C.coef C.bp.le (by linarith only [t]) ⟨δ.1,by linarith only [δ.2]⟩ C.order
    ⟨s.1,by linarith only [s2]⟩ xg zg X Z (by linarith only [small])
  obtain ⟨_,_,dl,du,_⟩:=stiffness C.order ⟨δ.1,by linarith only [δ.2]⟩ s C.phase
  have sign1:Real.sigmoid (q.X f B)≤1/2:=sx ▸ (by linarith only [xg.2] : atX B f j≤1/2)
  have sign3:Real.sigmoid (B*(orbit B f q 3).third f)≤1/2:=sz ▸ (by linarith only [zg.2] : atD B f j≤1/2)
  have ⟨u1,u2,v1,v2⟩:=localize U C.coef sp C.bp dl du C.small.2 C.reserve sign1 xp sign3 south
  have corner:=center U C.bp C.order t δ ⟨s.1,s2⟩ (by linarith only [h,s.1]) ⟨u1,u2⟩ ⟨v1,v2⟩
  have up:=nextRegion U C.coef C.bp t δ C.order ⟨s.1,s2⟩ xg zg X Z small corner (by linarith only [h])
  have pay:=charge sp C.bp C.order ⟨δ.1,by linarith only [δ.2]⟩ s C.phase C.ghost zg
  have eq := run_succ B f j
  rw [←eq] at up pay
  refine ⟨up,?_,pay.1,?_,?_⟩
  · dsimp only [V,V'];nlinarith only [pay.2,mul_nonneg C.bp.le δ.1]
  · intro root
    have ec:=sweep_edge sp C.bp dl du (r:=1/1000) (by norm_num) (by norm_num) C.small.1
      (by linarith only [C.small.2]) C.reserve C.drift X Z ⟨xg.2,zg.2⟩ south root
    rw [eq];change _≤(orbit B f q 11).X f B;nlinarith only [ec.2.2]
  · have ez:=(abs_le.mp sp.first).1
    have neg:=half sign3;have mom:=half sign1
    have pos:0≤B*f.d*x:=mul_nonneg (mul_nonneg C.bp.le (by linarith only [dl])) xp
    have add:=mul_nonpos_of_nonneg_of_nonpos (by linarith only [dl] : 0≤f.d) mom
    dsimp only [State.S];nlinarith only [neg,ez,add,pos,mul_le_mul_of_nonneg_left C.reserve C.bp.le]
end Replay
end LogisticUniformCollision
