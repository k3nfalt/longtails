import LongTails.Proofs.SeparableLogisticIntervals.Trace
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticIntervals
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

lemma arc (x:I→E)(B:ℝ)(s t:ℕ):point x B t-point x B s=∑i,(coeff x B t i-coeff x B s i) • x i:=by
  rw [←point_interval x B s t];abel

lemma growth (x:I→E){B:ℝ}(bp:0<B)(hx:∀i,‖x i‖≤1)(s l:ℕ)
    (heat:∀j<l,(Fintype.card I:ℝ)≤B*(∑i,weight x B (s+j) i)^2):
    ‖point x B (s+l)‖^2≤‖point x B s‖^2+3*(total x B (s+l)-total x B s)^2:=by
  induction l with
  | zero=>simp
  | succ l ih=>
    let M:=∑i,weight x B (s+l) i
    have mn:0≤M:=Finset.sum_nonneg (fun i _=>show 0≤weight x B (s+l) i from Real.sigmoid_nonneg _)
    have dn:=sub_nonneg.mpr (total_mono x B (show s≤s+l by omega))
    have prev:=ih (fun j hj=>heat j (by omega))
    have step:=SeparableLogisticIntervalEnergy.update x (0:E) (point x B (s+l)) (A:=0) bp hx (fun i=>by simp)
    simp only [sub_zero,neg_zero,Real.exp_zero,zero_mul,zero_add,mul_one] at step
    change ‖point x B ((s+l)+1)‖^2≤‖point x B (s+l)‖^2+M^2+2*(Fintype.card I:ℝ)/B at step
    have small:2*(Fintype.card I:ℝ)/B≤2*M^2:=(div_le_iff₀ bp).mpr (by nlinarith only [heat l (by omega)])
    rw [show s+(l+1)=(s+l)+1 by omega,total_succ]
    change ‖point x B (s+l+1)‖^2≤‖point x B s‖^2+3*(total x B (s+l)+M-total x B s)^2
    nlinarith only [step,small,prev,mul_nonneg dn mn]

lemma pair (x:I→E){B:ℝ}(bp:0<B)(hx:∀i,‖x i‖≤1){s r t:ℕ}(rt:r≤t)
    (feas:∀i,0≤⟪point x B s,x i⟫)
    (heat:∀j,r≤j→j<t→(Fintype.card I:ℝ)≤B*(∑i,weight x B j i)^2):
    ⟪point x B t-point x B s,point x B t-point x B r⟫≤2*(total x B t-total x B r)^2:=by
  have e:=growth x bp hx r (t-r) (fun j hj=>heat (r+j) (by omega) (by omega))
  rw [Nat.add_sub_of_le rt] at e
  have n:=pow_le_pow_left₀ (norm_nonneg _) (norm_diff_le x B hx rt) 2
  have non:0≤⟪point x B s,point x B t-point x B r⟫:=by
    rw [arc,inner_sum]
    apply Finset.sum_nonneg;intro i _
    rw [real_inner_smul_right];exact mul_nonneg (sub_nonneg.mpr (coeff_mono x B i rt)) (feas i)
  rw [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real] at n
  linarith only [e,n,non]

lemma totalPrices (x:I→E){B g:ℝ}(bp:0<B)(u:E)(un:‖u‖≤1)(gp:0<g)(hx:∀i,‖x i‖≤1)
    (sep:∀i,g≤⟪u,x i⟫)(s:ℕ→ℕ)(k t:ℕ)
    (st:∀i<k,s i≤t)(feas:∀i<k,∀j,0≤⟪point x B (s i),x j⟫)
    (heat:∀j<t,(Fintype.card I:ℝ)≤B*(∑i,weight x B j i)^2):
    let M:=fun i=>total x B t-total x B (s i)
    let D:=fun i=>point x B t-point x B (s i)
    let b:=fun i=>(M i)^2/‖D i‖^2
    (∀i<k,0<M i)→(∀i,i+1<k→2*b i*M (i+1)≤M i)→g^2*(∑i∈Finset.range k,b i)≤5:=by
  intro M D b pos shrink
  have margin i (ik:i<k):g*M i≤⟪u,D i⟫:=by
    dsimp only [M,D];rw [arc,inner_sum,total,total,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum;intro j _;rw [real_inner_smul_right,mul_comm g]
    exact mul_le_mul_of_nonneg_left (sep j) (sub_nonneg.mpr (coeff_mono x B j (st i ik)))
  have dp i (ik:i<k):0<‖D i‖:= (mul_pos gp (pos i ik)).trans_le ((margin i ik).trans
    ((real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) un)))
  apply sumPrice u D M b k gp un pos _ _ margin _ shrink
  · intro i ik
    exact (one_le_div (sq_pos_of_pos (dp i ik))).mpr (pow_le_pow_left₀ (norm_nonneg _) (norm_diff_le x B hx (st i ik)) 2)
  · intro i ik
    exact (div_mul_cancel₀ _ (sq_pos_of_pos (dp i ik)).ne').le
  · intro i j ij jk
    exact pair x bp hx (st j jk) (feas i (ij.trans jk)) (fun j _ jt=>heat j jt)
end LongTails.Proofs.SeparableLogisticIntervals
