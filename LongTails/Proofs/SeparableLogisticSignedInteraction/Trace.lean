import LongTails.Proofs.SeparableLogisticSignedInteraction.Coverage
import LongTails.Proofs.SeparableLogisticSignedInteraction.Moments

open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticCoverage LongTails.Proofs.SeparableLogisticIntervals
open scoped RealInnerProductSpace Classical
namespace LongTails.Proofs.SeparableLogisticSignedInteraction
noncomputable section
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I][DecidableEq I]
variable (R:Run E I)
def q (s t:ℕ):ℝ:=R.dose s t/R.distance s t
def tariff (μ:ℝ)(s t:ℕ):ℝ:=charge μ (R.dose s t) (R.distance s t)
def code (μ:ℝ)(s t:ℕ):Label:=label R.m (R.dose s t) (tariff R μ s t)
omit [DecidableEq I] in
lemma qOne {s t:ℕ}(st:s<t)(tT:t≤R.T):1≤q R s t:=
  (one_le_div (R.distance_pos st tT)).mpr (norm_diff_le R.x R.B R.rad st.le)
omit [DecidableEq I] in
lemma costOne {μ:ℝ}(mn:0≤μ){s t:ℕ}(st:s<t)(tT:t≤R.T):1≤tariff R μ s t:=
  (qOne R st tT).trans (le_add_of_nonneg_right (mul_nonneg mn (sq_nonneg _)))
lemma apart {μ:ℝ}(mn:0≤μ)(lb:∀i j,-μ≤⟪R.x i,R.x j⟫)(F:Finset I){s t v:ℕ}
    (st:s<t)(tv:t≤v)(vT:v≤R.T)(fs:R.feasible s)(key:code R μ s t=code R μ s v)
    (all:∀k,s≤k→k<v→touch R.x R.B R.θ k⊆F)(whole:∀i∈F,∃k,t≤k ∧ k<v ∧ i∈touch R.x R.B R.θ k):False:=by
  have sv:=st.trans_le tv
  let M:=R.dose s v
  let w:=R.dose t v
  let d:=R.distance s v
  have m:R.m≤M:=R.dose_min sv vT
  have wp:0≤w:=sub_nonneg.mpr (total_mono R.x R.B tv)
  have dp:0<d:=R.distance_pos sv vT
  have inc:=width R.mp (R.dose_min st (tv.trans vT)) m (costOne R mn st (tv.trans vT)) key
  change 32*((code R μ s t).fee:ℝ)*(R.dose s v-R.dose s t)≤M at inc
  rw [key,show R.dose s v-R.dose s t=w by dsimp only [w,Run.dose];ring] at inc
  have price:=paidBin (R.mp.trans_le m) dp (roundFee (costOne R mn sv vT)).1 wp inc
  change w*(d+μ*M)≤d^2/32 at price
  have low:= pow_le_pow_left₀ (mul_nonneg R.gp.le (R.mp.le.trans m)) (R.direction sv.le) 2
  change (R.g*M)^2≤d^2 at low
  have th:=R.thermal
  have ch:=mul_le_mul_of_nonneg_right th (R.mp.le.trans m)
  have sm:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m (R.mp.le.trans m)) (sq_nonneg R.g)
  have small:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R.mp.le m 2) (sq_nonneg R.g)
  have cover:=budgetCover R mn lb F st.le tv vT fs all whole
  change d^2≤_*M+w*(d+μ*M)+_ at cover
  nlinarith only [ch,sm,small,R.dust,cover,price,low,sq_pos_of_pos dp]
def priceCap (n:ℕ)(g μ:ℝ):ℝ:=
  let C:=10/g^2
  2*Real.sqrt C*Real.sqrt n+μ*C*(1+Real.log (max 1 (n:ℝ)))
omit [DecidableEq I] in
lemma trace {μ:ℝ}(mn:0≤μ)(a:ℕ→ℕ)(k t:ℕ)(tT:t≤R.T)(kn:k≤Fintype.card I)
    (early:∀i<k,a i<t)(feas:∀i<k,R.feasible (a i))
    (decay:∀i,i+1<k→2*tariff R μ (a i) t*R.dose (a (i+1)) t≤R.dose (a i) t):
    (∑i∈Finset.range k,tariff R μ (a i) t)≤priceCap (Fintype.card I) R.g μ:=by
  let M i:=R.dose (a i) t
  let v i:=point R.x R.B t-point R.x R.B (a i)
  let z i:=q R (a i) t
  let C:=10/R.g^2
  have cp:0<C:=div_pos (by norm_num) (sq_pos_of_pos R.gp)
  have mass i (ik:i<k):0<M i:=R.mp.trans_le (R.dose_min (early i ik) tT)
  have dpos i (ik:i<k):0<‖v i‖:=R.distance_pos (early i ik) tT
  have one i (ik:i<k):1≤z i:=qOne R (early i ik) tT
  have ax i (ik:i<k):R.g*M i≤⟪R.u,v i⟫:=by
    dsimp only [M,v,Run.dose,total];rw [arc,inner_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum;intro j _;rw [real_inner_smul_right,mul_comm R.g]
    exact mul_le_mul_of_nonneg_left (R.sep j) (sub_nonneg.mpr (coeff_mono R.x R.B j (early i ik).le))
  have eql i (ik:i<k):(z i)^2*‖v i‖^2≤(M i)^2:=by
    dsimp only [z,q,Run.distance,v,M];rw [div_pow,div_mul_cancel₀ _ (sq_pos_of_pos (dpos i ik)).ne']
  have short i (ik:i+1<k):2*z i*M (i+1)≤M i:=by
    have sh:=decay i ik
    change 2*(z i+μ*(z i)^2)*M (i+1)≤M i at sh
    nlinarith only [sh,mul_nonneg (mul_nonneg mn (sq_nonneg (z i))) (mass (i+1) ik).le]
  have weak (b:ℝ)(b1:1≤b):=Moments.weak R.u v M z k R.gp R.un.le b1 (pos:=mass) (sep:=ax) (diag:=eql) (qn:=one)
    (cross:=fun i j ij jk=>pair R.x R.bp R.rad (early j jk).le (feas i (ij.trans jk)) (fun j _ jt=>R.heat j (jt.trans_le tT))) (shrink:=short)
  obtain ⟨sm,sq⟩:=Moments.moments (Finset.range k) z cp (fun i im=>one i (Finset.mem_range.mp im)) (fun b lb=>by
    have cap:=weak b lb
    apply (le_div_iff₀ (sq_pos_of_pos R.gp)).mpr
    linarith only [cap,mul_comm (b^2*(((Finset.range k).filter (fun i=>b≤z i)).card:ℝ)) (R.g^2),mul_assoc (R.g^2) (b^2) (((Finset.range k).filter (fun i=>b≤z i)).card:ℝ)])
  simp only [Finset.card_range] at sm sq
  have hk:Moments.har k≤1+Real.log (max 1 (Fintype.card I:ℝ)):=by
    by_cases kp:0<k
    · exact (Moments.logHar kp).trans (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr kp) ((by exact_mod_cast kn : (k:ℝ)≤Fintype.card I).trans (le_max_right ..))) _)
    · have eq:k=0:=by omega
      rw [eq];simp only [Moments.har,Finset.range_zero,Finset.sum_empty]
      linarith only [Real.log_nonneg (show (1:ℝ)≤max 1 (Fintype.card I:ℝ) from le_max_left ..)]
  have high:=sm.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast kn : (k:ℝ)≤(Fintype.card I:ℝ))) (show 0≤2*Real.sqrt C by positivity))
  change (∑i∈Finset.range k,(z i+μ*(z i)^2))≤_
  rw [Finset.sum_add_distrib,←Finset.mul_sum];dsimp only [priceCap]
  have quad:=sq.trans (mul_le_mul_of_nonneg_left hk cp.le)
  change _≤2*Real.sqrt C*Real.sqrt (Fintype.card I:ℝ)+μ*C*(1+Real.log (max 1 (Fintype.card I:ℝ)))
  rw [mul_assoc μ];exact add_le_add high (mul_le_mul_of_nonneg_left quad mn)
end
end LongTails.Proofs.SeparableLogisticSignedInteraction
