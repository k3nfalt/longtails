import LongTails.Proofs.SeparableLogisticRelay.CollisionReturn
import LongTails.Proofs.SeparableLogisticRelay.CollisionEdge
namespace LogisticUniformCollision
namespace Replay
lemma sweep_edge {q:State} {f:Frame} {B x z r η:ℝ} (C:Sweep B f q x z)
    (b:0<B) (d0:3/5≤f.d) (d1:f.d≤1) (r0:0<r) (r1:r≤1/2) (hp:0≤η)
    (tiny:100*η≤r) (noise:100*Real.exp (-B/1000)≤η) (A:0≤State.A f B)
    (X:weights B f q 1=x) (Z:weights B f (orbit B f q 3) 2=1-z)
    (safe:x≤r ∧ z≤r) (south:-(B*η)≤q.S f B) (atEdge:max x z=r) :
    x<r ∧ z=r ∧ B*(r/3)≤(orbit B f q 11).X f B := by
  let u:=q.X f B/B
  let v:=q.Z f B/B
  let w:=(orbit B f q 11).X f B/B
  have xu : x=Real.sigmoid (q.X f B) := by simpa only [weights,Matrix.cons_val_one,Matrix.cons_val_zero,State.X] using X.symm
  have zv : z=Real.sigmoid (B*(orbit B f q 3).third f) := by
    change Real.sigmoid (-(B*(orbit B f q 3).third f))=1-z at Z
    rw [Real.sigmoid_neg] at Z;linarith only [Z]
  have up (h:x≤1/2):u≤0 := div_nonpos_of_nonpos_of_nonneg (half (xu ▸ h)) b.le
  have ez:=abs_le.mp C.first
  have down (h:z≤1/2) : v+f.d*x≤η := by
    have neg:=half (zv ▸ h)
    apply (mul_le_mul_iff_left₀ b).mp
    rw [add_mul,show v*B=q.Z f B by dsimp [v];field_simp]
    nlinarith only [ez.1,neg,mul_le_mul_of_nonneg_left noise b.le]
  have s : -η≤v+f.d*u := by
    dsimp [u,v];rw [mul_div_assoc',←add_div,le_div_iff₀ b]
    simpa only [State.S,mul_neg,neg_mul,mul_comm B η] using south
  have step : u-x+f.d*z-η≤w := by
    apply (le_div_iff₀ b).mpr
    have e:=Real.exp_pos (-B/1000)
    have ep:70*Real.exp (-B/1000)≤η := by linarith only [e,noise]
    have h:=mul_le_mul_of_nonneg_left ep b.le
    dsimp only [u]
    rw [sub_mul,add_mul,sub_mul,div_mul_cancel₀ _ b.ne']
    nlinarith only [(abs_le.mp C.nextX).1,A,h]
  obtain ⟨h1,h2,h3⟩:=edge r0 r1 d0 d1 hp tiny s (xu ▸ (Real.sigmoid_pos _).le) safe up down step atEdge
  exact ⟨h1,h2,by simpa only [mul_comm B] using (le_div_iff₀ b).mp h3⟩
lemma drift_transfer {q:State} {f:Frame} {B x z:ℝ} (C:Sweep B f q x z) (d0:0≤f.d) (d1:f.d≤1)
    (_b:0≤B) :
    |(orbit B f q 11).S f B-(q.S f B+State.C f B+f.d*State.A f B-B*(f.z-f.d^2)*z)|≤440*B*Real.exp (-B/1000) := by
  have e:=abs_add_le
    ((orbit B f q 11).Z f B-(q.Z f B+State.C f B+B*f.d*x-B*f.z*z))
    (f.d*((orbit B f q 11).X f B-(q.X f B+State.A f B-B*x+B*f.d*z)))
  have hab:=abs_nonneg ((orbit B f q 11).X f B-(q.X f B+State.A f B-B*x+B*f.d*z))
  have m:=mul_le_mul_of_nonneg_right d1 hab
  rw [abs_mul,abs_of_nonneg d0] at e
  have adj : (orbit B f q 11).S f B-(q.S f B+State.C f B+f.d*State.A f B-B*(f.z-f.d^2)*z)=
      ((orbit B f q 11).Z f B-(q.Z f B+State.C f B+B*f.d*x-B*f.z*z))+
      f.d*((orbit B f q 11).X f B-(q.X f B+State.A f B-B*x+B*f.d*z)) := by unfold State.S;ring
  rw [adj]
  linarith only [e,m,C.nextX,C.nextZ]
end Replay
end LogisticUniformCollision
