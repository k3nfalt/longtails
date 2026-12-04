import LongTails.Proofs.SeparableLogisticPrefixCharge
import LongTails.Proofs.SeparableLogisticDyadicMass

namespace LongTails.Proofs.SeparableLogisticScaleCharge

open LongTails.Proofs.SeparableLogisticDyadicMass
open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticPrefixCharge

lemma fold_eq (f : ℝ → ℝ) (k : ℕ) (b : ℝ) :
    fold 1 f k b=∑ i ∈ Finset.range k,f (b/2^i) := by
  induction k generalizing b with
  | zero => simp [fold]
  | succ k ih =>
    rw [fold,ih,Finset.sum_range_succ',pow_zero,div_one,one_mul,add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [pow_succ,div_div,mul_comm (2:ℝ)]

lemma total_threshold {b : ℝ} (hb : 0≤b) (k : ℕ) : (∑ i ∈ Finset.range k,b/2^i) ≤ 2*b := by
  induction k generalizing b with
  | zero => simp; linarith
  | succ k ih =>
    rw [Finset.sum_range_succ',pow_zero,div_one]
    have h : (∑ i ∈ Finset.range k,b/2^(i+1))=∑ i ∈ Finset.range k,(b/2)/2^i := by
      apply Finset.sum_congr rfl; intro i _; rw [div_div,pow_succ,mul_comm (2:ℝ)]
    rw [h]
    linarith only [ih (b:=b/2) (by positivity)]

lemma inverse_threshold {b : ℝ} (hb : 0<b) (k : ℕ) :
    (∑ i ∈ Finset.range k,1/(b/2^i)) ≤ 2^k/b := by
  induction k with
  | zero => simp [hb.le]
  | succ k ih =>
    rw [Finset.sum_range_succ,pow_succ,show 1/(b/2^k)=2^k/b by field_simp]
    linear_combination ih

lemma atom {b x K : ℝ} (hb : 0<b) (hx : 0≤x) (hK : 0≤K) (k : ℕ) (hcut : 2^k*K ≤ b) :
    (∑ i ∈ Finset.range k, (if b/2^i<x then (b/2^i)^2 else 3*x^2+K*x)/(b/2^i)) ≤ 13*x := by
  have h := estimate (rate:=1) hb hx le_rfl (by norm_num) k
  simp only [profit,sub_self,zero_mul,add_zero,fold_eq] at h
  have hnon : 0 ≤ (if x ≤ b then 3*x^2/b else 0) := by split <;> positivity
  have hpt (i : ℕ) : (if b/2^i<x then (b/2^i)^2 else 3*x^2+K*x)/(b/2^i) ≤
      cost (b/2^i) x+K*x*(1/(b/2^i)) := by
    have z : 0<b/2^i := by positivity
    unfold cost; by_cases hl : x ≤ b/2^i
    · rw [ite_eq_left hl,ite_eq_right hl.not_gt,add_div]; ring_nf; rfl
    · rw [ite_eq_right hl,ite_eq_left (lt_of_not_ge hl),sq, mul_div_cancel_right₀ _ z.ne']
      exact le_add_of_nonneg_right (by positivity)
  have H := Finset.sum_le_sum (s:=Finset.range k) fun i _ => hpt i
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at H
  have hK' : K*(2^k/b) ≤ 1 := by rw [← mul_div_assoc,div_le_one hb,mul_comm]; exact hcut
  have hi := mul_le_mul_of_nonneg_left (inverse_threshold hb k) (mul_nonneg hK hx)
  nlinarith only [h,hnon,H,hi,mul_le_mul_of_nonneg_right hK' hx]

lemma capped_atom {b x K : ℝ} (hb : 0<b) (hx : 0≤x) (hK : 0≤K) (k : ℕ) (hcut : 2^k*K ≤ b) :
    (∑ i ∈ Finset.range k, (if b/2^i<x then (b/2^i)^2 else 3*x^2+K*x)/(b/2^i)) ≤ 13*min x b := by
  by_cases h : x ≤ b
  · rw [min_eq_left h]; exact atom hb hx hK k hcut
  · rw [min_eq_right (le_of_not_ge h)]
    have he (i : ℕ) : b/2^i<x := (div_le_self hb.le (one_le_pow₀ (by norm_num))).trans_lt (lt_of_not_ge h)
    have heq (i : ℕ) : (if b/2^i<x then (b/2^i)^2 else 3*x^2+K*x)/(b/2^i)=b/2^i := by
      rw [ite_eq_left (he i),sq,mul_div_cancel_right₀ _ (by positivity)]
    simp_rw [heq]
    linarith only [total_threshold hb.le k,hb]

lemma resource (a : ℕ → ℝ) (ha : ∀ t,0≤a t) {b K : ℝ} (hb : 0<b) (hK : 0≤K)
    (d T : ℕ) (hcut : 2^d*K ≤ b) :
    (∑ j ∈ Finset.range d,((b/2^j)+accum (fun t =>
      charge a (fun i => 3*(a i)^2+K*a i) (b/2^j) t/(b/2^j)) T)) ≤ 2*b+13*accum (fun i => min (a i) b) T := by
  rw [Finset.sum_add_distrib]
  apply add_le_add (total_threshold hb.le d)
  unfold accum
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => capped_atom hb (ha i) hK d hcut

end LongTails.Proofs.SeparableLogisticScaleCharge
