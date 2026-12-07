import LongTails.Proofs.SeparableLogisticIntervals.Horizon

open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticCoverage LongTails.Proofs.SeparableLogisticIntervals
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticSignedInteraction
noncomputable section
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I][DecidableEq I]
def gain (x:I→E)(w:I→ℝ)(j:I):ℝ:=∑i,w i*max ⟪x j,x i⟫ 0
omit [DecidableEq I] in
lemma negBill (x:I→E)(w:I→ℝ)(wn:∀i,0≤w i)(rad:∀i,‖x i‖≤1){μ:ℝ}(mn:0≤μ)
    (lower:∀i j,-μ≤⟪x i,x j⟫)(j:I):
    gain x w j≤‖∑i,w i • x i‖+μ*∑i,w i:=by
  have pay:= Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right mn) (by linarith only [lower j i]) : max ⟪x j,x i⟫ 0≤⟪x j,x i⟫+μ) (wn i))
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul] at pay
  have a:= (real_inner_le_norm (x j) (∑i,w i • x i)).trans (mul_le_of_le_one_left (norm_nonneg _) (rad j))
  rw [inner_sum] at a;simp only [real_inner_smul_right] at a
  dsimp only [gain];linarith only [pay,a,mul_comm μ (∑i,w i)]
omit [DecidableEq I] in
lemma shift (x:I→E)(B:ℝ){t k v:ℕ}(tk:t≤k)(kv:k≤v)(i:I):
    ⟪point x B v,x i⟫≤⟪point x B k,x i⟫+∑j,(coeff x B v j-coeff x B t j)*max ⟪x j,x i⟫ 0:=by
  have z:=congrArg (fun y:E=>⟪y,x i⟫) (arc x B k v)
  simp only [inner_sub_left,sum_inner,real_inner_smul_left] at z
  have cap:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>calc
    (coeff x B v j-coeff x B k j)*⟪x j,x i⟫≤(coeff x B v j-coeff x B k j)*max ⟪x j,x i⟫ 0:=
      mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr (coeff_mono x B j kv))
    _≤(coeff x B v j-coeff x B t j)*max ⟪x j,x i⟫ 0:=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (coeff_mono x B j tk) _) (le_max_right ..))
  linarith only [z,cap]
lemma exactCover (R:Run E I)(A:Finset I){s t v:ℕ}(st:s≤t)(tv:t≤v)(vT:v≤R.T)(fs:R.feasible s)
    (all:∀k,s≤k→k<v→touch R.x R.B R.θ k⊆A)
    (whole:∀i∈A,∃k,t≤k ∧ k<v ∧ i∈touch R.x R.B R.θ k):
    let w i:=coeff R.x R.B v i-coeff R.x R.B s i
    let f j:=coeff R.x R.B v j-coeff R.x R.B t j
    R.distance s v^2≤(1/(R.B*R.θ))*R.dose s v+∑j,f j*gain R.x w j+
      total R.x R.B R.T*((Fintype.card I:ℝ)*R.T*R.θ):=by
  intro w f
  let x:=R.x
  let B:=R.B
  let p:=point x B
  let S:=total x B R.T
  have wn i:0≤w i:=sub_nonneg.mpr (coeff_mono _ _ _ (st.trans tv))
  have fn i:0≤f i:=sub_nonneg.mpr (coeff_mono _ _ _ tv)
  have sn:0≤S:=Finset.sum_nonneg fun i _=>coeff_nonneg ..
  have ch:0≤⟪p s,p v-p s⟫:=by rw [arc,inner_sum];exact Finset.sum_nonneg fun i _=>by rw [real_inner_smul_right];exact mul_nonneg (wn i) (fs i)
  have eval':⟪p v,p v-p s⟫=∑i,w i*⟪p v,x i⟫:=by rw [arc,inner_sum];simp only [real_inner_smul_right];rfl
  have tau:0≤1/(B*R.θ):=div_nonneg zero_le_one (mul_pos R.bp R.tp).le
  have hi i (im:i∈A):⟪p v,x i⟫≤1/(B*R.θ)+∑j,f j*max ⟪x j,x i⟫ 0:=by
    obtain ⟨k,tk,kv,hit⟩:=whole i im
    have a:=margin_touched x R.bp R.tp k i (Finset.mem_filter.mp hit).2
    have b:=shift x B tk kv.le i
    linarith only [a,b]
  have dust:∑i∈Aᶜ,w i≤(Fintype.card I:ℝ)*R.T*R.θ:=by
    have one i (out:i∉A):w i≤(R.T:ℝ)*R.θ:=by
      apply (coeff_interval_le x B R.θ s v (st.trans tv) i (fun k sk kv=>by
        by_contra! bad;exact out (all k sk kv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad.le⟩)))).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show v-s≤R.T by omega)) R.tp.le
    apply (Finset.sum_le_sum (fun i im=>one i (Finset.mem_compl.mp im))).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ Aᶜ) (mul_nonneg (Nat.cast_nonneg _) R.tp.le)
  have big i:⟪p v,x i⟫≤S:=((real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) (R.rad i))).trans
    ((norm_point_le x B R.rad v).trans (total_mono x B vT))
  let c i:=1/(B*R.θ)+∑j,f j*max ⟪x j,x i⟫ 0
  have cp i:0≤c i:=add_nonneg tau (Finset.sum_nonneg fun j _=>mul_nonneg (fn j) (le_max_right ..))
  have whole':(∑i,w i*⟪p v,x i⟫)≤(∑i,w i*c i)+S*((Fintype.card I:ℝ)*R.T*R.θ):=by
    rw [←Finset.sum_add_sum_compl A (fun i=>w i*⟪p v,x i⟫)]
    apply add_le_add
    · exact (Finset.sum_le_sum fun i im=>mul_le_mul_of_nonneg_left (hi i im) (wn i)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i=>mul_nonneg (wn i) (cp i))
    · have h:=Finset.sum_le_sum (s:=Aᶜ) (fun i _=>mul_le_mul_of_nonneg_left (big i) (wn i))
      rw [←Finset.sum_mul] at h;rw [mul_comm S];exact h.trans (mul_le_mul_of_nonneg_right dust sn)
  have sumw:(∑i,w i)=R.dose s v:=Finset.sum_sub_distrib ..
  have exch:(∑i,w i*c i)=(1/(B*R.θ))*R.dose s v+∑j,f j*gain x w j:=by
    simp only [c,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,sumw]
    rw [mul_comm (R.dose s v)]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro j _
    dsimp only [gain];rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
  rw [←eval',exch] at whole'
  dsimp only [Run.distance];rw [←real_inner_self_eq_norm_sq,inner_sub_left]
  linarith only [whole',ch]
end
end LongTails.Proofs.SeparableLogisticSignedInteraction

open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticCoverage LongTails.Proofs.SeparableLogisticIntervals
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticSignedInteraction
noncomputable section
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I][DecidableEq I]
lemma budgetCover (R:Run E I){μ:ℝ}(mu:0≤μ)(lb:∀i j,-μ≤⟪R.x i,R.x j⟫)(A:Finset I){s t v:ℕ}
    (st:s≤t)(tv:t≤v)(vT:v≤R.T)(fs:R.feasible s)
    (all:∀k,s≤k→k<v→touch R.x R.B R.θ k⊆A)
    (whole:∀i∈A,∃k,t≤k ∧ k<v ∧ i∈touch R.x R.B R.θ k):
    R.distance s v^2≤(1/(R.B*R.θ))*R.dose s v+
      R.dose t v*(R.distance s v+μ*R.dose s v)+total R.x R.B R.T*((Fintype.card I:ℝ)*R.T*R.θ):=by
  let w i:=coeff R.x R.B v i-coeff R.x R.B s i
  let f i:=coeff R.x R.B v i-coeff R.x R.B t i
  have price j:gain R.x w j≤R.distance s v+μ*R.dose s v:=by
    have p:=negBill R.x w (fun i=>sub_nonneg.mpr (coeff_mono _ _ _ (st.trans tv))) R.rad mu lb j
    change _≤‖point R.x R.B v-point R.x R.B s‖+_
    rw [arc];exact p.trans_eq (by dsimp only [w,Run.dose,total];rw [Finset.sum_sub_distrib])
  have p:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_left (price j) (sub_nonneg.mpr (coeff_mono R.x R.B j tv)))
  rw [←Finset.sum_mul,Finset.sum_sub_distrib] at p
  exact (exactCover R A st tv vT fs all whole).trans (add_le_add_left (add_le_add_right p _) _)
def charge (μ m d:ℝ):ℝ:=m/d+μ*(m/d)^2
lemma paidBin {μ P M d w:ℝ}(mp:0<M)(dp:0<d)(fee:charge μ M d≤P)(wp:0≤w)
    (short:32*P*w≤M):
    w*(d+μ*M)≤d^2/32:=by
  have f:(M/d+μ*(M/d)^2)*d^2=M*(d+μ*M):=by field_simp
  have p:32*(M*(d+μ*M))*w≤d^2*M:=by
    dsimp only [charge] at fee
    nlinarith only [f,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fee (sq_nonneg d)) wp,
      mul_le_mul_of_nonneg_left short (sq_nonneg d),congrArg (·*w) f]
  apply (mul_le_mul_iff_of_pos_right mp).mp
  nlinarith only [p]
end
end LongTails.Proofs.SeparableLogisticSignedInteraction
