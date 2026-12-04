import LongTails.Proofs.SeparableLogisticDyadicMass
import LongTails.Proofs.SeparableLogisticMassDistribution

namespace LongTails.Proofs.SeparableLogisticDistributionCount

open LongTails.Proofs.SeparableLogisticDyadicMass

variable {ι : Type*}

lemma average (F : Finset ι) (x : ι → ℝ) {b g rate : ℝ} (hb : 0 ≤ b)
    (hr : 0 ≤ rate) (hr' : rate ≤ 3/2) (k : ℕ)
    (h : ∀ j<k,let z := b/2^j
      g*(∑ i ∈ F,truncated z (x i)) ≤ z+∑ i ∈ F,cost z (x i)) :
    g*(∑ i ∈ F,fold rate (fun a => truncated a (x i)) k b) ≤
      4*b+∑ i ∈ F,fold rate (fun a => cost a (x i)) k b := by
  induction k generalizing b with
  | zero => simp [fold,hb]
  | succ k ih =>
    have hstart := h 0 (Nat.zero_lt_succ k)
    simp only [pow_zero,div_one] at hstart
    have htail := ih (b:=b/2) (by positivity) (fun j hj => by
      have hh := h (j+1) (Nat.succ_lt_succ hj)
      simpa only [pow_succ',div_div] using hh)
    simp only [fold,Finset.sum_add_distrib,← Finset.mul_sum]
    nlinarith only [hstart,mul_le_mul_of_nonneg_left htail hr,mul_le_mul_of_nonneg_right hr' hb]

lemma count (F : Finset ι) (x : ι → ℝ) {b g m : ℝ} (hb : 0 < b) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : 0 ≤ m) (hx : ∀ i ∈ F,m ≤ x i) (k : ℕ) (hk : (2:ℝ)^k*m ≤ b)
    (h : ∀ j<k,let z := b/2^j
      g*(∑ i ∈ F,truncated z (x i)) ≤ z+∑ i ∈ F,cost z (x i)) :
    (F.card:ℝ)*(1+g/32)^k*m ≤ 2*(∑ i ∈ F,x i)+b := by
  let rate := 1+g/32
  have hr : 1 ≤ rate := by dsimp [rate]; linarith
  have hr' : rate ≤ 3/2 := by dsimp [rate]; linarith
  have hsum := average F x hb.le (by linarith only [hr] : 0 ≤ rate) hr' k h
  have hcost : (∑ i ∈ F,fold rate (fun a => cost a (x i)) k b) ≤
      12*∑ i ∈ F,profit rate k b (x i) := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i hi
    have he := estimate hb (hm.trans (hx i hi)) hr hr' k
    have hnn : 0 ≤ (if x i ≤ b then 3*(x i)^2/b else 0) := by split <;> positivity
    linarith only [he,hnn]
  have hp : (∑ i ∈ F,profit rate k b (x i))=(∑ i ∈ F,x i)+
      (g/32)*(∑ i ∈ F,fold rate (fun a => truncated a (x i)) k b) := by
    simp only [profit,rate,add_sub_cancel_left,Finset.sum_add_distrib,Finset.mul_sum]
  have h₁ := Finset.sum_le_sum (s:=F) fun i hi => minimum hm (hx i hi) hr hr' k hk
  simp only [Finset.sum_const,nsmul_eq_mul] at h₁
  have hnn : 0 ≤ ∑ i ∈ F,x i := Finset.sum_nonneg (fun i hi => hm.trans (hx i hi))
  change (F.card:ℝ)*rate^k*m ≤ _
  nlinarith only [hsum,hcost,hp,h₁,hnn,hb]

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma trajectory (x : ι → E) (u : E) {B A g b m : ℝ} (hB : 0 < B) (hg : 0 < g) (hg' : g ≤ 1)
    (hu : ‖u‖=1) (hx : ∀ i,‖x i‖ ≤ 1) (hs : ∀ i,g ≤ ⟪u,x i⟫)
    (hb : 0 < b) (hb' : b<1/2) (hm : 0 ≤ m) (k T : ℕ) (hk : (2:ℝ)^k*m ≤ b)
    (hscale : 2*(A/B) ≤ g*(b/2^k))
    (hcut : ∀ j<T,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B j)^2)
    (hmin : ∀ j<T,m ≤ mass x B j) :
    (T:ℝ)*(1+g/32)^k*m ≤ 2*total x B T+b := by
  have hsum : ∑ j ∈ Finset.range T,mass x B j=total x B T := by
    suffices ∀ t,∑ j ∈ Finset.range t,mass x B j=total x B t by exact this T
    intro t; induction t with
    | zero => simp [total,coeff]
    | succ t ih => rw [Finset.sum_range_succ,total_succ,ih]; rfl
  rw [← hsum]
  conv_lhs => rw [← Finset.card_range T]
  apply count _ (mass x B) hb hg hg' hm (fun j hj => hmin j (Finset.mem_range.mp hj)) k hk
  intro j hj
  let z := b/2^j
  have hz : 0 < z := div_pos hb (by positivity)
  have hlow : b/2^k ≤ z := div_le_div_of_nonneg_left hb.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hj.le)
  have hupper : z ≤ b := div_le_self hb.le (one_le_pow₀ (by norm_num))
  have he := SeparableLogisticMassDistribution.threshold x u hB hg.le hu hx hs hz (hupper.trans_lt hb')
    (hscale.trans (mul_le_mul_of_nonneg_left hlow hg.le)) T hcut
  have hid (i : ℕ) : (if mass x B i ≤ z then g*z*mass x B i-3*(mass x B i)^2 else -z^2)=
      z*(g*truncated z (mass x B i)-cost z (mass x B i)) := by
    unfold truncated cost
    split
    · field_simp
    · ring
  simp_rw [hid] at he
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum] at he
  change g*(∑ i ∈ Finset.range T,truncated z (mass x B i)) ≤ z+∑ i ∈ Finset.range T,cost z (mass x B i)
  have h₁ := (le_of_mul_le_mul_left (a:=z) (by convert he using 1; ring)
    hz : g*(∑ i ∈ Finset.range T,truncated z (mass x B i))-(∑ i ∈ Finset.range T,cost z (mass x B i)) ≤ z)
  linarith

end LongTails.Proofs.SeparableLogisticDistributionCount
