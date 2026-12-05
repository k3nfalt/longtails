import LongTails.Proofs.SeparableLogisticWeakPairs

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticLastTouch

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

lemma overshoot (x : ι → E) (z : ι) {B θ : ℝ} (hB : 0<B) (hθ : 0<θ) (hx : ‖x z‖≤1) (t : ℕ) :
    ⟪point x B t,x z⟫ ≤ ‖x z‖^2+1/(B*θ)+t*θ+
      ∑ j∈Finset.univ.erase z,coeff x B t j*max 0 ⟪x j,x z⟫ := by
  let d := fun j => max 0 ⟪x j,x z⟫
  let S := Finset.univ.erase z
  let P := fun t => ∑ j∈S,coeff x B t j*d j
  let Q := fun t => ∑ j∈S,weight x B t j*d j
  have hP (t : ℕ) : 0≤P t := Finset.sum_nonneg fun j _ => mul_nonneg (coeff_nonneg x B t j) (le_max_left _ _)
  have hPQ (t : ℕ) : P (t+1)=P t+Q t := by
    dsimp only [P,Q,coeff]; simp_rw [Finset.sum_range_succ,add_mul]; rw [Finset.sum_add_distrib]
  change ⟪point x B t,x z⟫≤‖x z‖^2+1/(B*θ)+t*θ+P t
  induction t with
  | zero => simp only [point,inner_zero_left,Nat.cast_zero,zero_mul,add_zero]; positivity [hP 0]
  | succ t ih =>
    change ⟪point x B t+∑ j,weight x B t j • x j,x z⟫≤_
    rw [inner_add_left,sum_inner]
    simp only [real_inner_smul_left]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z),real_inner_self_eq_norm_sq,hPQ,Nat.cast_succ]
    have hQ := Finset.sum_le_sum (s:=S) (fun j _ => mul_le_mul_of_nonneg_left (le_max_right 0 ⟪x j,x z⟫)
      (Real.sigmoid_nonneg (-(B*⟪point x B t,x j⟫))))
    change (∑ j∈S,weight x B t j*⟪x j,x z⟫)≤Q t at hQ
    change ⟪point x B t,x z⟫+(weight x B t z*‖x z‖^2+∑ j∈S,weight x B t j*⟪x j,x z⟫)≤_
    by_cases h : θ≤weight x B t z
    · have hw : weight x B t z≤1 := Real.sigmoid_le_one _
      nlinarith only [margin_touched x hB hθ t z h,hQ,hP t,hθ,
        mul_nonneg (Nat.cast_nonneg t) hθ.le,mul_le_mul_of_nonneg_right hw (sq_nonneg ‖x z‖)]
    · have hw : weight x B t z*‖x z‖^2≤θ := by
        have hh := pow_le_pow_left₀ (norm_nonneg _) hx 2
        exact (mul_le_mul (le_of_not_ge h) (by simpa using hh) (sq_nonneg _) hθ.le).trans_eq (mul_one _)
      linarith only [ih,hw,hQ]

lemma corner (x : ι → E) {B θ m τ : ℝ} (hx : ∀ i,‖x i‖≤1) (hB : 0<B) (hθ : 0<θ)
    (hm : 0<m) (ht : 0<τ) (ht' : τ<1/2) (hsize : (Fintype.card ι:ℝ)*θ≤τ*m/8)
    (hstep : 1/(B*θ)≤τ*m/4) (hscale : 1/(B*θ)≤τ)
    (t : ℕ) (h₀ : m≤∑ i,weight x B t i) (h₁ : m≤∑ i,weight x B (t+1) i)
    (hsmall : (∑ i,weight x B t i)≤τ) :
    ∃ i j, θ≤weight x B (t+1) i ∧ θ≤weight x B t j ∧ ⟪x j,x i⟫<τ ∧
      (0≤⟪point x B t,x j⟫ ∧ ⟪point x B t,x j⟫≤2*τ) ∧
      (0≤⟪point x B t,x i⟫ ∧ ⟪point x B t,x i⟫≤2*τ) := by
  have hgood (i) : 0≤⟪point x B t,x i⟫ := by
    by_contra! h
    have H := Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB.le h.le))
    rw [Real.sigmoid_zero] at H
    have hh := Finset.single_le_sum (s:=Finset.univ) (fun j _ => Real.sigmoid_nonneg (-(B*⟪point x B t,x j⟫)))
      (Finset.mem_univ i)
    change weight x B t i≤∑ j,weight x B t j at hh
    change 2⁻¹≤weight x B t i at H
    linarith only [H,hh,hsmall,ht']
  have hpair := SeparableLogisticWeakPairs.acute_step x t hx hB hθ hm ht (by linarith) hsize hstep hgood h₀ h₁
  change ¬(∀ i ∈ touch x B θ (t+1),∀ j ∈ touch x B θ t,τ≤⟪x j,x i⟫) at hpair
  push Not at hpair
  obtain ⟨i,hi,j,hj,h⟩ := hpair
  have hcur := margin_touched x hB hθ t j (Finset.mem_filter.mp hj).2
  have hnext := margin_touched x hB hθ (t+1) i (Finset.mem_filter.mp hi).2
  have hmv := (abs_le.mp (margin_move x B hx (Nat.le_succ t) i)).1
  rw [total_succ] at hmv
  exact ⟨i,j,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,h,⟨hgood j,by linarith only [hcur,hscale,ht]⟩,⟨hgood i,by linarith only [hmv,hnext,hscale,hsmall]⟩⟩

end LongTails.Proofs.SeparableLogisticLastTouch
