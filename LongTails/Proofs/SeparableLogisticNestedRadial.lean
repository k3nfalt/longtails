import LongTails.Proofs.SeparableLogisticNestedContacts

namespace LongTails.Proofs.SeparableLogisticNestedRadial

lemma scale {n k S w : ℝ} (kp : 2≤k) (large : 2^30*k^4≤n) (init : n/2≤S) (wn : 0≤w) (wu : w≤1)
    (energy : (S*w)^2≤n^2/4+(n+1)*(S-n/2)) (cost : n*(1-w^2)≤2*k+1/16) :
    let b:=1/(1000*k)
    S≤n*(1/2+b) ∧ 1-b≤w ∧ S*(1-w)≤k/2+1/32 := by
  intro b
  have pos : 0<k := by linarith only [kp]
  have np : 0<n := (show 0<2^30*k^4 by positivity).trans_le large
  have bp : 0<b := by dsimp only [b];positivity
  have fee : b*k=1/1000 := by dsimp only [b];field_simp
  have bu : b≤1/1000 := by nlinarith only [mul_le_mul_of_nonneg_right kp bp.le,fee,bp]
  have k1 : 0≤k*k*(k-1) := mul_nonneg (mul_nonneg pos.le pos.le) (by linarith only [kp])
  have k2 : 0≤k^2*(k-1)^2 := by positivity
  have k3 : k^3≤k^4 := by nlinarith only [mul_le_mul_of_nonneg_right kp (pow_nonneg pos.le 3),pow_nonneg pos.le 3]
  have ksq : k^2≤k^3 := by nlinarith only [k1]
  have kk : k≤k^2 := by nlinarith only [mul_le_mul_of_nonneg_right kp pos.le,pos]
  have large' : 1000000*k^3≤n := by nlinarith only [large,k3,pow_nonneg pos.le 3]
  have wide : 5000*k^2≤n := by nlinarith only [large',ksq,sq_nonneg k]
  have wsmall : 1-b≤w := by
    have tax : 2*k+1/16≤n*b := by
      apply (mul_le_mul_iff_right₀ pos).mp
      nlinarith only [wide,kk,congrArg (fun z:ℝ=>n*z) fee,kp]
    have norm : w^2≤w := by nlinarith only [mul_le_mul_of_nonneg_right wu wn]
    apply (mul_le_mul_iff_right₀ np).mp
    nlinarith only [cost,tax,mul_le_mul_of_nonneg_left norm np.le]
  let D:=S-n/2
  have dn : 0≤D := sub_nonneg.mpr init
  have ds : D^2-D≤S^2*(1-w^2) := by dsimp only [D];nlinarith only [energy]
  have small : D≤n*b := by
    by_contra! bad
    have high : 2≤D := by
      have room : 2≤n*b := by
        apply (mul_le_mul_iff_right₀ pos).mp
        nlinarith only [wide,kk,kp,congrArg (fun z:ℝ=>n*z) fee]
      linarith only [room,bad]
    have ratio : S≤(500*k+1)*D := by
      have join:=mul_lt_mul_of_pos_right bad pos
      dsimp only [D] at join ⊢
      nlinarith only [join,congrArg (fun z:ℝ=>n*z) fee]
    have sq:=pow_le_pow_left₀ (by linarith only [init,np] : 0≤S) ratio 2
    have low:=mul_nonneg (sub_nonneg.mpr high) dn
    have price:=mul_le_mul_of_nonneg_right cost (sq_nonneg S)
    have go:=mul_le_mul_of_nonneg_left ds np.le
    have cap:=mul_le_mul_of_nonneg_right sq (show 0≤2*k+1/16 by positivity)
    have impos : 2*(500*k+1)^2*(2*k+1/16)<n := by
      nlinarith only [large,k3,ksq,kk,kp]
    have neg:=mul_lt_mul_of_pos_right impos (sq_pos_of_pos (by linarith only [high] : 0<D))
    nlinarith only [price,go,cap,neg,mul_nonneg np.le low]
  have su : S≤n*(1/2+b) := by dsimp only [D] at small;linarith only [small]
  refine ⟨su,wsmall,?_⟩
  have deficit : 0≤1-w := sub_nonneg.mpr wu
  have one : n*(1-w)*(2-b)≤2*k+1/16 := by
    nlinarith only [mul_le_mul_of_nonneg_left wsmall (mul_nonneg np.le deficit),cost]
  have cap:=mul_le_mul_of_nonneg_right su deficit
  have product:=mul_le_mul_of_nonneg_right one (show 0≤1/2+b by positivity)
  have paid:=mul_le_mul_of_nonneg_right cap (by linarith only [bu] : 0≤2-b)
  apply (mul_le_mul_iff_right₀ (by linarith only [bu] : 0<2-b)).mp
  nlinarith only [product,paid,fee,bu]

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma project {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (q : Fin n → ℝ) (qp : ∀ i,1/2≤q i)
    (G : Finset (Fin n)) {S k b : ℝ} (card : (G.card:ℝ)=k) (bn : 0≤b) (bu : b≤1/100)
    (tax : b*k≤1/100) (W : E) (sum : ∑ i,q i=S) (vec : ∑ i,q i • x i=S • W) (rad : 99/100≤‖W‖)
    (cap : S*(1-‖W‖)≤k/2+1/32) (low : ∀ i∈G,⟪W,x i⟫≤b) :
    (∑ i∈G,q i)≤k/2+1/8 ∧ ∀ i,i∉G → 3/4*‖W‖≤⟪W,x i⟫ := by
  let h:=fun i=>⟪W,x i⟫/‖W‖
  let f:=fun i=>q i*(1-h i)
  have wp : 0<‖W‖ := by linarith only [rad]
  have qn i : 0≤q i := by linarith only [qp i]
  have hu i : h i≤1 := (div_le_one wp).mpr ((real_inner_le_norm _ _).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i) wp.le))
  have fn i : 0≤f i := mul_nonneg (qn i) (sub_nonneg.mpr (hu i))
  have ip : ∑ i,q i*⟪W,x i⟫=S*‖W‖^2 := by
    calc
      _=⟪W,∑ i,q i • x i⟫ := by simp only [inner_sum,real_inner_smul_right]
      _=_ := by rw [vec,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have all : ∑ i,f i≤k/2+1/32 := by
    simp only [f,h,mul_sub,mul_one,Finset.sum_sub_distrib,←mul_div_assoc,←Finset.sum_div,ip,sum]
    rw [show S*‖W‖^2/‖W‖=S*‖W‖ by field_simp];linarith only [cap]
  have small i (hi : i∈G) : h i≤2*b := (div_le_iff₀ wp).mpr (by
    nlinarith only [low i hi,mul_le_mul_of_nonneg_right rad bn,bn])
  have debit : (1-2*b)*(∑ i∈G,q i)≤∑ i∈G,f i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    dsimp only [f];nlinarith only [mul_le_mul_of_nonneg_left (small i hi) (qn i)]
  have minG : k/2≤∑ i∈G,q i := by
    have each:=Finset.sum_le_sum (s:=G) (fun i _=>qp i)
    simp only [Finset.sum_const,nsmul_eq_mul,card] at each
    linarith only [each]
  have used:=Finset.sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.subset_univ G) (fun i _ _=>fn i)
  have pos : 0<1-2*b := by linarith only [bu]
  constructor
  · apply (mul_le_mul_iff_right₀ pos).mp
    nlinarith only [debit,all,tax,bu,used]
  intro i hi
  have withi:=Finset.sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.subset_univ (insert i G)) (fun i _ _=>fn i)
  rw [Finset.sum_insert hi] at withi
  have pay:=mul_le_mul_of_nonneg_right (qp i) (sub_nonneg.mpr (hu i))
  have good : 3/4≤h i := by
    change _≤f i at pay
    nlinarith only [all,withi,debit,pay,mul_le_mul_of_nonneg_left minG pos.le,tax]
  exact (le_div_iff₀ wp).mp good

end LongTails.Proofs.SeparableLogisticNestedRadial
