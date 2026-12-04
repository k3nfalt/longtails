import LongTails.Proofs.SeparableLogisticRelay.AdjustableEntrance
import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmAngles
namespace LogisticUniformCollision.HighWarm
open Real Set Param Replay Adjustable LongTails.Proofs.SeparableLogisticPlanarShooting
noncomputable def actuator (B c A k x:ℝ):=2*((measure B c A k x-1/6)/(width c A x))-2
lemma seed_span {B c A k:ℝ} (b:10000≤B) (a:10^8≤A) (cc:10^6*A≤c) (kr:k∈Icc (5/4:ℝ) (13/10)):
    span (actuator B c A k) (fun x=>x∈Icc (A/(2*c)) (2*A/c)):=by
  let M:=total (periods c A);let l:=A/(2*c);let r:=2*A/c
  obtain ⟨mp,hm,large,small,lr,lp,rsmall,lo⟩:=bounds a cc
  change l≤r at lr;change 0<l at lp
  have cp:0<c:=by linarith only [cc,a]
  have cu:100≤c*r:=lo.trans (mul_le_mul_of_nonneg_left lr cp.le)
  have z0:pulse c k M l≤ -(1/50):=by simpa only [neg_div] using (Adjustable.signs kr lp (lr.trans rsmall) lo mp hm).1 small
  have z1:1/50≤pulse c k M r:=(Adjustable.signs kr (lp.trans_le lr) rsmall cu mp hm).2 large
  have wl:width c A l=l:=by dsimp only [width,l,r] at *;simp [lr]
  have wr:width c A r=r:=by dsimp only [width,l,r] at *;simp [lr]
  have positive:0<B:=by linarith only [b]
  have ex:exp (-(B*(1/50)))≤1/100:=by
    rw [exp_neg,inv_eq_one_div];apply one_div_le_one_div_of_le (by norm_num);linarith only [Real.add_one_le_exp (B*(1/50)),b]
  have left:1-1/100≤measure B c A k l:=by
    change _≤sigmoid (-(B*pulse c k M (width c A l)));rw [wl]
    have close:=Replay.binary (y:=(1:ℝ)) positive.le (Or.inr ⟨rfl,z0⟩)
    linarith only [(abs_le.mp (close.trans ex)).1]
  have right:measure B c A k r≤1/100:=by
    change sigmoid (-(B*pulse c k M (width c A r)))≤_;rw [wr]
    have close:=Replay.binary (y:=(0:ℝ)) positive.le (Or.inl ⟨rfl,z1⟩)
    linarith only [(abs_le.mp (close.trans ex)).2]
  have cc':Continuous (actuator B c A k):=by
    obtain ⟨δ,_,pres⟩:=functions a cc k
    have ne (x):width c A x≠0:=(interval a cc x).1.ne'
    unfold actuator Adjustable.measure;fun_prop
  apply make_span _ cc' _ lr (Or.inr ⟨?_,?_⟩) (fun _ xx=>xx)
  · dsimp only [actuator];rw [wl]
    have gt:3/2≤(measure B c A k l-1/6)/l:=(le_div_iff₀ lp).mpr (by linarith only [left,lr,rsmall])
    linarith only [gt]
  · dsimp only [actuator];rw [wr]
    have gt:(measure B c A k r-1/6)/r≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith only [right]) (lp.le.trans lr)
    linarith only [gt]
lemma seed_read {c A B k x:ℝ} (ap:10^8≤A) (room:10^6*A≤c) (rd:actuator B c A k x∈Icc (0:ℝ) 1):
    let δ:=width c A x;let t:=measure B c A k x
    t-1/6∈Icc δ (3*δ/2) ∧ t∈Icc (1/8:ℝ) (1/4):=by
  intro δ t
  obtain ⟨dp,du,_⟩:=interval ap room x
  change 0≤2*((t-1/6)/δ)-2 ∧ 2*((t-1/6)/δ)-2≤1 at rd
  have eq:(t-1/6)/δ*δ=t-1/6:=div_mul_cancel₀ _ dp.ne'
  have val:t-1/6∈Icc δ (3*δ/2):=⟨by nlinarith only [eq,mul_le_mul_of_nonneg_right rd.1 dp.le],by nlinarith only [eq,mul_le_mul_of_nonneg_right rd.2 dp.le]⟩
  exact ⟨val,⟨by linarith only [val.1,dp],by linarith only [val.2,du]⟩⟩
lemma integer_pitch (j:ℕ) (jp:0<j):((29*j-1:ℕ):ℝ)+1+(1-129/100)*total (25*j)-(129/100)/6= -(94/100):=by
  have le:1≤29*j:=by omega
  rw [Nat.cast_sub le];dsimp only [total];push_cast;ring
end LogisticUniformCollision.HighWarm
