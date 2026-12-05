import LongTails.Proofs.SeparableLogisticRelay.AdjustableClock
import LongTails.Proofs.SeparableLogisticRelay.CollisionSaturated
import LongTails.Proofs.SeparableLogisticPlanarShooting
namespace LogisticUniformCollision.Adjustable
open Real Set LongTails.Proofs.SeparableLogisticPlanarShooting
noncomputable def measure (B c A k x:ℝ):=sigmoid (-(B*pulse c k (total (periods c A)) (width c A x)))
noncomputable def input (B c A k x:ℝ):=1/2+B*(measure B c A k x-1/6)/8
lemma take {B c A k:ℝ} (bp:10000≤B) (a:10^8≤A) (cc:10^6*A≤c) (kr:k∈Icc (5/4:ℝ) (13/10)):
    span (input B c A k) (fun x => x∈Icc (A/(2*c)) (2*A/c)):=by
  let M:=total (periods c A);let l:=A/(2*c);let r:=2*A/c
  obtain ⟨mp,hm,large,small,lr,lp,rsmall,lo⟩:=bounds a cc
  change l≤r at lr;change 0<l at lp
  have cp:0<c:=by linarith only [cc,a]
  have cu:100≤c*r:=lo.trans (mul_le_mul_of_nonneg_left lr cp.le)
  have z0:pulse c k M l≤ -(1/50):=by simpa only [neg_div] using (signs kr lp (lr.trans rsmall) lo mp hm).1 small
  have z1:1/50≤pulse c k M r:=(signs kr (lp.trans_le lr) rsmall cu mp hm).2 large
  have wl:width c A l=l:=by dsimp only [width,l,r] at *;simp [lr]
  have wr:width c A r=r:=by dsimp only [width,l,r] at *;simp [lr]
  have positive:0<B:=by linarith only [bp]
  have ex:exp (-(B*(1/50)))≤1/100:=by
    rw [exp_neg,inv_eq_one_div];apply one_div_le_one_div_of_le (by norm_num)
    linarith only [Real.add_one_le_exp (B*(1/50)),bp]
  have left:1-1/100≤measure B c A k l:=by
    change _≤sigmoid (-(B*pulse c k M (width c A l)));rw [wl]
    have close:|sigmoid (-(B*pulse c k M l))-1|≤exp (-(B*(1/50))):=Replay.binary positive.le (Or.inr ⟨rfl,z0⟩)
    linarith only [(abs_le.mp (close.trans ex)).1]
  have right:measure B c A k r≤1/100:=by
    change sigmoid (-(B*pulse c k M (width c A r)))≤_;rw [wr]
    have close:|sigmoid (-(B*pulse c k M r))-0|≤exp (-(B*(1/50))):=Replay.binary positive.le (Or.inl ⟨rfl,z1⟩)
    linarith only [(abs_le.mp (close.trans ex)).2]
  have cts:Continuous (input B c A k):=by
    obtain ⟨_,_,pres⟩:=functions a cc k
    unfold input measure;fun_prop
  apply make_span _ cts _ lr (Or.inr ⟨?_,?_⟩) (fun _ xx=>xx)
  · change _≤1/2+B*(measure B c A k l-1/6)/8
    nlinarith only [mul_le_mul_of_nonneg_left left positive.le,bp]
  · change 1/2+B*(measure B c A k r-1/6)/8≤_
    nlinarith only [mul_le_mul_of_nonneg_left right positive.le,bp]
lemma read {B c A k x:ℝ} (bp:10000≤B) (sel:input B c A k x∈Icc (0:ℝ) 1):
    let t:=measure B c A k x
    |t-1/6|≤4/B ∧ t∈Icc (1/8:ℝ) (1/4):=by
  intro t
  have pos:0<B:=by linarith only [bp]
  change 0≤1/2+B*(t-1/6)/8 ∧ 1/2+B*(t-1/6)/8≤1 at sel
  have lim:B*(t-1/6)∈Icc (-(4:ℝ)) 4:=⟨by linarith only [sel.1],by linarith only [sel.2]⟩
  have dist:|t-1/6|≤4/B:=by rw [le_div_iff₀ pos,←abs_of_pos pos,←abs_mul];rw [mul_comm];exact abs_le.mpr lim
  have s:4/B≤1/1000:=(div_le_iff₀ pos).mpr (by linarith only [bp])
  exact ⟨dist,⟨by linarith only [(abs_le.mp (dist.trans s)).1],by linarith only [(abs_le.mp (dist.trans s)).2]⟩⟩
end LogisticUniformCollision.Adjustable
