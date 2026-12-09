import LongTails.Proofs.SeparableLogisticRelay.CollisionDamping
import LongTails.Proofs.SeparableLogisticRelay.CollisionLive
namespace LogisticUniformCollision
namespace Param
open Replay Damping
lemma coefficients {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ):
    let J:=rounds B;let f:=frame (V J) c e
    B*f.δ≤1/1000 ∧ B*(3-4*f.θ)≤1/16 ∧ 0≤3-4*f.θ ∧ State.A f B≤1/4 ∧ State.C f B≤1/4 ∧ 1/2≤f.z :=by
  intro J f
  obtain ⟨C,_,_,_,_,_⟩:=setup large cp ep
  obtain ⟨v,_,n,_,_,_,_,_,_⟩:=counts large
  have np:0<V J:=by linarith only [n]
  have bn:B/(V J)≤1/8:=(div_le_iff₀ np).mpr (by linarith only [v])
  have ed:=abs_le.mp ep
  have rad:f.δ*V J=1/152+e:=by dsimp [f,frame];field_simp
  have pitch:(3-4*f.θ)*V J=8/19:=by dsimp [f,frame];field_simp;ring
  have upper:B*f.δ≤1/1000:=by
    have z:=mul_le_mul_of_nonneg_right v C.delta.1
    dsimp only [μ] at ed;nlinarith only [z,rad,ed.2]
  have pv:0≤3-4*f.θ:=by linarith only [C.phase.2]
  have y:=mul_le_mul_of_nonneg_right v pv
  have θ:B*(3-4*f.θ)≤1/16:=by nlinarith only [y,pitch]
  have av: f.a* (B*(3-4*f.θ))≤B*(3-4*f.θ):=mul_le_of_le_one_left (mul_nonneg C.bp.le pv) C.coef.aa.2
  have bz:=mul_nonneg (show 0≤f.b by linarith only [C.coef.bb.1]) (mul_nonneg C.bp.le pv)
  have ds:=mul_le_mul_of_nonneg_left C.scale.2 C.bp.le
  have kk:=mul_le_mul_of_nonneg_right C.coef.kk.2 (mul_nonneg C.bp.le C.delta.1)
  have bs:=mul_self_le_mul_self (by norm_num : (0:ℝ)≤74/100) C.coef.bb.1
  have am:0≤1-f.a^2:=by nlinarith only [mul_nonneg (show 0≤1-f.a by linarith only [C.coef.aa.2]) (show 0≤1+f.a by linarith only [C.coef.aa.1])]
  refine ⟨upper,θ,pv,?_,?_,?_⟩
  · unfold State.A;rw [C.order];nlinarith only [av,upper,θ]
  · unfold State.C;rw [C.order];nlinarith only [bz,ds,kk,upper]
  · unfold Frame.z;rw [C.order];nlinarith only [bs,am,C.scale.1]
lemma dampingStep {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) (lg:150≤Real.log B) {j:ℕ} (lim:j≤rounds B):
    let f:=frame (V (rounds B)) c e;let q:=run B f j
    (∀ t≤j,danger B f t≤1/1000) → q.X f B≤ -Real.log B+2 → q.Z f B≤ -Real.log B+2 →
    q.S f B≤ -3*Real.log B-30 →
    (run B f (j+1)).X f B≤ -Real.log B+2 ∧ (run B f (j+1)).Z f B≤ -Real.log B+2 ∧
    B*atX B f j≤8 ∧ B*atD B f j≤2^20 :=by
  intro f q safe xx zz ss
  obtain ⟨C,_,_,dl,du,_⟩:=setup large cp ep
  obtain ⟨_,_,_,A,D,z⟩:=coefficients large cp ep
  have U:=in_region large cp ep lim (fun t tj=>safe t tj.le)
  obtain ⟨xp,zp,X,Z,sx,sz⟩:=edges B f j
  have xg:=And.intro xp ((le_max_left ..).trans (safe j le_rfl))
  have zg:=And.intro zp ((le_max_right ..).trans (safe j le_rfl))
  have pos:=Real.exp_pos (-B/1000)
  have sm:33*Real.exp (-B/1000)≤1/1000:=by linarith only [C.ghost,C.delta.2,pos]
  have sp:=sweep U C.coef C.bp.le (by linarith only [C.fine]) ⟨C.delta.1,by linarith only [C.delta.2]⟩ C.order
    ⟨C.scale.1,by linarith only [C.scale.2,C.delta.2]⟩ xg zg X Z sm
  let n:=400*B*Real.exp (-B/1000)
  have nx:0≤n:=by dsimp only [n];positivity [C.bp]
  have top:=error large
  have le:=Real.exp_le_exp.mpr (show -B/1000≤ -(B*(μ/4)) by dsimp only [μ];linarith only [C.bp])
  have sm1:n≤1/4:=by dsimp only [n];nlinarith only [top,mul_le_mul_of_nonneg_left le C.bp.le]
  have p:=half (sx ▸ (by linarith only [xg.2]:atX B f j≤1/2))
  have y:=half (sz ▸ (by linarith only [zg.2]:atD B f j≤1/2))
  let Y:=B*(orbit B f q 3).third f
  have noise:=mul_nonneg C.bp.le pos.le
  have aa:|Y-(q.Z f B+B*f.d*Real.sigmoid (q.X f B))|≤n:=by rw [sx];dsimp only [n];nlinarith only [sp.first,noise]
  have a0:|(orbit B f q 11).X f B-(q.X f B+State.A f B-B*Real.sigmoid (q.X f B)+B*f.d*Real.sigmoid Y)|≤n:=by rw [sx,sz];dsimp only [n];nlinarith only [sp.nextX,noise]
  have a1:|(orbit B f q 11).Z f B-(Y+State.C f B-B*f.z*Real.sigmoid Y)|≤2*n:=by
    rw [sz,abs_le];dsimp only [n,Y,q];constructor <;> nlinarith only [(abs_le.mp sp.first).1,(abs_le.mp sp.first).2,(abs_le.mp sp.nextZ).1,(abs_le.mp sp.nextZ).2,noise]
  have h:=noAmplify (by linarith only [large]:10^30≤B) lg p y ⟨by linarith only [dl],du⟩ z ⟨A,D⟩ ⟨nx,sm1⟩ aa a0 a1 xx zz ss
  rw [run_succ,sx,sz] at *
  exact h
end Param
end LogisticUniformCollision
