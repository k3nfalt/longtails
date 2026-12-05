import LongTails.Proofs.SeparableLogisticIntervalEnergy
import LongTails.Proofs.SeparableLogisticTriple

namespace LongTails.Proofs.SeparableLogisticFirstFaceEnergy

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma initial (x : ι → E) (B : ℝ) : total x B 1=(Fintype.card ι:ℝ)/2 := by
  simp [total,coeff,weight,point,div_eq_mul_inv]

lemma energy (x : ι → E) {B m : ℝ} (bp : 0<B) (hx : ∀ i,‖x i‖≤1) (scale : 2*(Fintype.card ι:ℝ)≤B*m)
    {t : ℕ} (init : 1≤t) (any : ∀ s,1≤s → s<t → m≤∑ i,weight x B s i) :
    let n:ℝ:=Fintype.card ι
    ‖point x B t‖^2≤n^2/4+(n+1)*(total x B t-n/2) := by
  intro n
  induction t,init using Nat.le_induction with
  | base =>
    have h:=norm_diff_le x B hx (Nat.zero_le 1)
    simp only [point,sub_zero,total,coeff,Finset.range_zero,Finset.sum_empty,Finset.sum_const_zero] at h
    have he:=initial x B
    change ‖point x B 1‖≤total x B 1 at h
    rw [he] at h ⊢
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]
  | succ s hs ih =>
    have prev:=ih (fun j hj lt=>any j hj (by omega))
    let M:=∑ i,weight x B s i
    have mp : 0≤M:=Finset.sum_nonneg (fun i _=>Real.sigmoid_nonneg _)
    have mn : M≤n := calc
      _≤∑ _i : ι,(1:ℝ) := Finset.sum_le_sum fun i _=>Real.sigmoid_le_one _
      _=n := by simp [n]
    have step:=SeparableLogisticIntervalEnergy.update x (0:E) (point x B s) (A:=0) bp hx (fun i=>by simp)
    simp only [sub_zero,neg_zero,Real.exp_zero,zero_mul,zero_add,mul_one] at step
    change ‖point x B (s+1)‖^2 ≤ ‖point x B s‖^2+M^2+2*n/B at step
    have room : 2*n/B≤M := ((div_le_iff₀ bp).mpr (by linarith only [scale] : 2*n≤m*B)).trans (any s hs (by omega))
    rw [total_succ]
    change _ ≤ n^2/4+(n+1)*(total x B s+M-n/2)
    nlinarith only [step,room,prev,mul_le_mul_of_nonneg_right mn mp]

end LongTails.Proofs.SeparableLogisticFirstFaceEnergy
