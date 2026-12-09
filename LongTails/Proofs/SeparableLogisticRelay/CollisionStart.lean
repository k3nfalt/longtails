import LongTails.Proofs.SeparableLogisticRelay.CollisionSafe
import LongTails.Proofs.SeparableLogisticRelay.CollisionHistory
namespace LogisticUniformCollision
namespace Param
open Replay
lemma initial {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) :
    let J:=rounds B;let s:=shell J;let f:=frame (V J) c e
    Region (run B f s) ∧ -(B*η)≤(run B f s).S f B ∧
    (State.nominal f s).S f B-B*μ≤(run B f s).S f B := by
  intro J s f
  obtain ⟨C,E,h,dl,du,cv⟩:=setup large cp ep
  obtain ⟨_,_,n,_,_,sj,R,_,left⟩:=counts large
  change s≤J at sj;change 1-1001*μ≤r s J at left
  have dd:|f.d|≤1:=abs_le.mpr ⟨by linarith only [dl],du⟩
  have way:=safeFar large cp ep
  have fit:=track large cp ep (N:=s) (by omega) (fun j jn=>way j jn.le) s le_rfl
  let a:=3*(time s:ℝ)*Real.exp (-(B*m))
  change Close a (run B f s) (State.nominal f s) at fit
  have small:=E s (by omega)
  change 11*a≤μ/10000 at small
  have az:0≤a:=by dsimp only [a];positivity
  obtain ⟨_,ux,vz,thick⟩:=locbounds n cv ep C.bp (R s (by omega))
  have q:=nearScore C.coef C.bp az fit dd
  have begin : Region (run B f s) := by
    have h1:=abs_le.mp fit.x;have h2:=abs_le.mp fit.e
    have hs:=height f B (State.start f) (time s) C.scale.1
    have lo:(State.start f).h=f.s/2:=rfl
    have se:=h s (by omega)
    have hi : 0≤(run B f s).h:=by
      exact (show 0≤(State.start f).h by rw [lo];positivity [C.scale.1]).trans hs.1
    refine ⟨?_,?_,?_,?_,hi,?_⟩ <;> dsimp only [μ] at small <;>
      linarith only [thick.1,thick.2.1,thick.2.2.1,thick.2.2.2,h1.1,h1.2,h2.1,h2.2,small,az,se,C.scale.1]
  have r1:r s J≤1 :=by
    dsimp only [r]
    rw [div_le_iff₀ (by dsimp [V];positivity)]
    dsimp only [V]
    have z:(s:ℝ)≤J:=by exact_mod_cast sj
    linarith only [z]
  have model:=Model.fringe (by norm_num [μ]) (by norm_num [μ]) ep left r1 f.d (by linarith only [dl]) du
  have eq (w:State):w.S f B/B=w.Z f B/B+f.d*(w.X f B/B):=by unfold State.S;ring
  have up: (State.nominal f s).S f B/B≥ -(253*μ):=by
    rw [eq]
    have u:=mul_le_mul_of_nonneg_left (abs_le.mp ux).1 (by linarith only [dl] : 0≤f.d)
    have mz:=mul_le_mul_of_nonneg_right du (by norm_num [μ] : 0≤μ)
    have z:0≤f.d:=by linarith only [dl]
    dsimp only [μ] at *;nlinarith only [u,(abs_le.mp vz).1,model,mz,z]
  have de:=abs_le.mp q.2.2
  have err : -μ≤(run B f s).S f B/B-(State.nominal f s).S f B/B:=by
    dsimp only [μ] at small ⊢;linarith only [de.1,small]
  have south : -η≤(run B f s).S f B/B:=by dsimp only [η,μ] at *;linarith only [err,up]
  refine ⟨begin,?_,?_⟩
  · have zz:=(le_div_iff₀ C.bp).mp south
    nlinarith only [zz]
  · rw [←sub_div] at err
    nlinarith only [(le_div_iff₀ C.bp).mp err]
end Param
end LogisticUniformCollision
