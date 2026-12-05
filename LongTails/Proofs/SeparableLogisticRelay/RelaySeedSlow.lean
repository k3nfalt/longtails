import LongTails.Proofs.SeparableLogisticRelay.CollisionStartPath
import LongTails.Proofs.SeparableLogisticRelay.RelayReset
namespace LogisticUniformCollision
namespace Param
open Replay
lemma energy_drift (B:ℝ) (f:Frame) (p:State) (k:f.k=4) (d:0≤f.δ) (j:ℕ):
    |(orbit B f p j).E-p.E|≤(j:ℝ)*(4*f.δ):=by
  induction j with
  | zero=>simp [orbit]
  | succ j ih=>
    have s:=(Reset.raw_step B f p j).2.1
    rw [k] at s
    have x:=Reset.probabilities B f (orbit B f p j) 1
    have z:=Reset.probabilities B f (orbit B f p j) 2
    have mm:=mul_le_mul_of_nonneg_left (show -4≤weights B f (orbit B f p j) 1-4*weights B f (orbit B f p j) 2 by linarith only [x.1,z.2]) d
    have mx:=mul_le_mul_of_nonneg_left (show weights B f (orbit B f p j) 1-4*weights B f (orbit B f p j) 2≤4 by linarith only [x.2,z.1]) d
    rw [abs_le,Nat.cast_succ];constructor <;> nlinarith only [s,mm,mx,(abs_le.mp ih).1,(abs_le.mp ih).2]
lemma end_slow {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ):
    let J:=rounds B;let f:=frame (V J) c e;let p:=run B f (J+1)
    |p.E+3/152|≤1/100000 ∧ p.h∈Set.Icc (0:ℝ) (1/1000000):=by
  intro J f p
  let j:=shell J
  obtain ⟨C,bnd,hh,_,_,cv⟩:=setup large cp ep
  obtain ⟨_,_,n,_,cap,sj,R,_,left⟩:=counts large
  have sJ:j≤rounds B:=sj
  have jJ:j≤J:=sj
  obtain ⟨d,du,_,_,_,sp,_,_,k,_⟩:=main n cv ep
  have np:0<V J:=by linarith only [n]
  have fit:=track large cp ep (N:=j) (by omega) (fun t ht=>safeFar large cp ep t ht.le) j le_rfl
  have close:=abs_le.mp fit.e
  have small:=bnd j (by omega)
  have energy:=(position (c:=c) (e:=e) np j).2.1
  change (State.nominal f j).E= -3*(1/152+e)*r j J at energy
  have L:r j J≤1+μ:=R j (by omega)
  have ez:=abs_le.mp ep
  have w0:0≤r j J:=by dsimp only [r];apply div_nonneg _ np.le;dsimp [V];positivity
  have el:=mul_le_mul_of_nonneg_right ez.1 w0
  have eu:=mul_le_mul_of_nonneg_right ez.2 w0
  have entry:|(run B f j).E+3/152|≤1/10000000:=by
    change _≤r j J at left
    change _≤(run B f j).E-(State.nominal f j).E ∧ (run B f j).E-(State.nominal f j).E≤_ at close
    rw [abs_le];constructor <;> dsimp only [μ] at * <;> nlinarith only [left,L,energy,close.1,close.2,small,el,eu]
  let span:=time (J+1)-time j
  have le:time j≤time (J+1):=by dsimp [time];omega
  have idx:time j+span=time (J+1):=Nat.add_sub_of_le le
  have ds:=energy_drift B f (run B f j) k d.le span
  have realSpan:(span:ℝ)=11*((J-j:ℕ):ℝ)+11:=by
    dsimp only [span];rw [Nat.cast_sub le,Nat.cast_sub jJ]
    dsimp only [time];push_cast;ring
  have dim: f.δ*V J≤1:=by simpa only [one_mul] using (le_div_iff₀ np).mp du
  change ((J-j:ℕ):ℝ)≤251*μ*V J at cap
  have md:=mul_le_mul_of_nonneg_right cap d.le
  have smallδ:f.δ≤1/1000000000:=by apply du.trans;rw [div_le_div_iff₀ np (by norm_num : (0:ℝ)<1000000000)];linarith only [n]
  have spanbound:(span:ℝ)*(4*f.δ)≤1/1000000:=by dsimp only [μ] at md;rw [realSpan];nlinarith only [md,dim,smallδ]
  have de:|p.E-(run B f j).E|≤1/1000000:=by
    change |(orbit B f (State.start f) (time (J+1))).E-_|≤_
    rw [←idx,orbit_add];exact ds.trans spanbound
  have hp:=height f B (State.start f) (time (J+1)) sp.le
  have lo:(State.start f).h=f.s/2:=rfl
  have h0:(State.start f).h≤p.h:=hp.1
  have h1:=hh (J+1) le_rfl
  change p.h+11*f.s≤_ at h1
  exact ⟨abs_le.mpr ⟨by linarith only [(abs_le.mp de).1,(abs_le.mp entry).1],by linarith only [(abs_le.mp de).2,(abs_le.mp entry).2]⟩,
    ⟨by linarith only [h0,lo,sp],by linarith only [h1,sp]⟩⟩
end Param
end LogisticUniformCollision
