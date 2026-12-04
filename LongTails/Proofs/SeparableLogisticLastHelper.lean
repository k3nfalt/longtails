import LongTails.Proofs.SeparableLogisticTrajectory
import LongTails.Proofs.SeparableLogisticFirstFaceEnergy

namespace LongTails.Proofs.SeparableLogisticLastHelper

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma projected {n:ℕ} (x : Fin n → E) (w:E) (q : Fin n → ℝ) (z:Fin n)
    {τ:ℝ} (tn : 0≤τ) (qn : ∀ i,0≤q i) (eq : w=∑ i,q i • x i) (cold : ∀ i,i≠z → ⟪w,x i⟫≤τ) :
    ‖w‖^2≤q z*⟪w,x z⟫+τ*(∑ i,q i) := by
  have id : ‖w‖^2=∑ i,q i*⟪w,x i⟫ := by
    rw [←real_inner_self_eq_norm_sq];conv_lhs => rhs;rw [eq]
    simp only [inner_sum,real_inner_smul_right]
  rw [id,←Finset.add_sum_erase (Finset.univ (α:=Fin n)) (fun i=>q i*⟪w,x i⟫) (Finset.mem_univ z)]
  apply add_le_add_right
  have bound:=Finset.sum_le_sum (s:=Finset.univ.erase z) (fun i (hi: i∈Finset.univ.erase z)=>
    mul_le_mul_of_nonneg_left (cold i (Finset.mem_erase.mp hi).1) (qn i))
  have total:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset z (Finset.univ (α:=Fin n)))
    (fun i _ _=>mul_nonneg (qn i) tn)
  exact bound.trans (total.trans_eq (by rw [←Finset.sum_mul,mul_comm]))

lemma increment {n:ℕ} (x : Fin n → E) (w p:E) (q b : Fin n → ℝ) (z:Fin n)
    {h τ :ℝ} (hn : 0≤h) (hx : ‖x z‖≤1) (start : ∀ i,1/2≤b i) (past : ∀ i,b i≤q i)
    (age : q z-b z≤1+τ) (touch : ⟪p,x z⟫≤τ) (bound : ∀ i,i≠z → ⟪x i,x z⟫≤h)
    (offset : w-p=∑ i,(q i-b i) • x i) :
    ⟪w,x z⟫≤1+2*τ+h*((∑ i,q i)-q z-((n:ℝ)-1)/2) := by
  let A:=Finset.univ.erase z
  have cc : (A.card:ℝ)+1=n := by exact_mod_cast (Finset.card_erase_add_one (Finset.mem_univ z)).trans (Fintype.card_fin n)
  have startA:=Finset.sum_le_sum (s:=A) (fun k _=>start k)
  rw [Finset.sum_const,nsmul_eq_mul] at startA
  have amount : (∑ i∈A,(q i-b i))≤(∑ i,q i)-q z-((n:ℝ)-1)/2 := by
    rw [Finset.sum_sub_distrib,←Finset.add_sum_erase (Finset.univ (α:=Fin n)) q (Finset.mem_univ z)]
    change _≤q z+(∑ i∈A,q i)-q z-_
    linarith only [cc,startA]
  have side:=Finset.sum_le_sum (s:=A) (fun i (hi:i∈A)=>mul_le_mul_of_nonneg_left (bound i (Finset.mem_erase.mp hi).1) (sub_nonneg.mpr (past i)))
  rw [←Finset.sum_mul] at side
  have dot:=congrArg (fun d:E=>⟪d,x z⟫) offset
  simp only [inner_sub_left,sum_inner,real_inner_smul_left] at dot
  rw [←Finset.add_sum_erase (Finset.univ (α:=Fin n)) (fun i=>(q i-b i)*⟪x i,x z⟫) (Finset.mem_univ z),real_inner_self_eq_norm_sq] at dot
  change _=(q z-b z)*‖x z‖^2+∑ i∈A,(q i-b i)*⟪x i,x z⟫ at dot
  have lim : ‖x z‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2
  nlinarith only [touch,age,dot,side,mul_le_mul_of_nonneg_right amount hn,mul_le_mul_of_nonneg_left lim (sub_nonneg.mpr (past z))]

lemma angular {S A z H τ W:ℝ} (ap:0<A) (zp:0≤z) (sp:z+A≤S) (cap:A*H≤1)
    (bound : W≤z*(1+2*τ+H*(S-z-A))+τ*S) :
    4*A*W≤S^2+4*A*τ*(2*z+S) := by
  let d:=S-z-A
  have dp:0≤d:=by dsimp only [d];linarith only [sp]
  have joint:=mul_le_mul_of_nonneg_right cap (mul_nonneg zp dp)
  have go:=mul_le_mul_of_nonneg_left bound ap.le
  dsimp only [d] at joint dp
  nlinarith only [go,joint,sq_nonneg (2*z-S)]

end LongTails.Proofs.SeparableLogisticLastHelper
