import LongTails.Proofs.SeparableLogisticFourthFreeze

namespace LongTails.Proofs.SeparableLogisticFifthFreeze

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma radial_bound {n S W Dmax : ℝ} (large : 10^6≤n) (init : n/2≤S) (wp : 0≤W) (wu : W≤1)
    (energy : (S*W)^2≤n^2/4+(n+1)*(S-n/2))
    (cost : Dmax≤41/5) (loss : n*(1-W^2)≤Dmax) :
    S≤51*n/100 ∧ 99/100≤W ∧ S*(1-W)≤51*Dmax/199 := by
  let D:=S-n/2
  have nr : 0<n := by linarith only [large]
  have sp : 0<S := by linarith only [init,nr]
  have gap : D^2-D ≤ S^2*(1-W^2) := by dsimp only [D];nlinarith only [energy]
  have bill := mul_le_mul_of_nonneg_left gap nr.le
  have loss0 := loss.trans cost
  have fee := mul_le_mul_of_nonneg_right loss0 (sq_nonneg S)
  have small : D≤n/100 := by
    by_contra! no
    have d2 : 2≤D := by linarith only [no,large]
    have sr : S≤51*D := by dsimp only [D] at no ⊢;linarith only [no]
    have prod := mul_nonneg (show 0≤D-2 by linarith only [d2]) (show 0≤D by linarith only [d2])
    have stiff := mul_le_mul_of_nonneg_left prod nr.le
    have bigger:=mul_pos (show 0<n-60000 by linarith only [large]) (sq_pos_of_pos (by linarith only [d2] : 0<D))
    nlinarith only [bill,fee,stiff,pow_le_pow_left₀ sp.le sr 2,bigger]
  have cap : S≤51*n/100 := by dsimp only [D] at small;linarith only [small]
  have high : 99/100≤W := by
    by_contra! no
    have sq:=mul_self_lt_mul_self wp no
    have up:=mul_lt_mul_of_pos_left sq nr
    nlinarith only [loss0,up,large]
  have deficit : 0≤1-W := sub_nonneg.mpr wu
  have low:=mul_le_mul_of_nonneg_right (show 199/100≤1+W by linarith only [high]) (mul_nonneg nr.le deficit)
  have count:=mul_le_mul_of_nonneg_right cap deficit
  exact ⟨cap,high,by nlinarith only [low,count,loss]⟩

lemma project {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (q : Fin n → ℝ) (qp : ∀ i,1/2≤q i)
    (G : Finset (Fin n)) (card : G.card=4) {S : ℝ} (W : E) (sum : ∑ i,q i=S)
    (vec : ∑ i,q i • x i=S • W) (rad : 99/100≤‖W‖) (cap : S*(1-‖W‖)≤211/100)
    (low : ∀ i∈G,⟪W,x i⟫≤1/1000) :
    (∑ i∈G,q i)≤9/4 ∧ ∀ i,i∉G → 3/4*‖W‖≤⟪W,x i⟫ := by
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
  have all : ∑ i,f i≤211/100 := by
    simp only [f,h,mul_sub,mul_one,Finset.sum_sub_distrib,←mul_div_assoc,←Finset.sum_div,ip,sum]
    rw [show S*‖W‖^2/‖W‖=S*‖W‖ by field_simp];linarith only [cap]
  have small i (hi : i∈G) : h i≤1/900 := (div_le_iff₀ wp).mpr (by linarith only [low i hi,rad])
  have debit : (899/900)*(∑ i∈G,q i)≤∑ i∈G,f i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    dsimp only [f];nlinarith only [mul_le_mul_of_nonneg_left (small i hi) (qn i)]
  have minG : (2:ℝ)≤∑ i∈G,q i := by
    have each:=Finset.sum_le_sum (s:=G) (fun i _=>qp i)
    simp only [Finset.sum_const,card,nsmul_eq_mul,Nat.cast_ofNat] at each
    linarith only [each]
  have used:=Finset.sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.subset_univ G) (fun i _ _=>fn i)
  constructor
  · linarith only [all,debit,used]
  intro i hi
  have withi:=Finset.sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.subset_univ (insert i G)) (fun i _ _=>fn i)
  rw [Finset.sum_insert hi] at withi
  have pay:=mul_le_mul_of_nonneg_right (qp i) (sub_nonneg.mpr (hu i))
  have good : 3/4≤h i := by change _≤f i at pay;linarith only [all,withi,minG,debit,pay]
  exact (le_div_iff₀ wp).mp good

end LongTails.Proofs.SeparableLogisticFifthFreeze
