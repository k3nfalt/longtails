import LongTails.Proofs.MeanLogisticExecution

open LongTails.Setups.SeparableLogisticLossGDExpectation
open scoped RealInnerProductSpace

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι] {a v : E} {x : ι → E} {c : ι → ℝ}

def across (a v : E) := v - ⟪v,a⟫ • a

lemma across_sq (ha : ‖a‖ = 1) (v : E) : ‖across a v‖^2 = ‖v‖^2 - ⟪v,a⟫^2 := by
  rw [across, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, ha,
    mul_one, sq_abs]
  ring

lemma across_le (ha : ‖a‖ = 1) (v : E) : ‖across a v‖ ≤ ‖v‖ := by
  nlinarith [across_sq ha v, sq_nonneg ⟪v,a⟫, norm_nonneg v]

lemma across_orth (ha : ‖a‖ = 1) (v : E) : ⟪across a v,a⟫ = 0 := by
  rw [across, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ha]
  ring

lemma across_inner (ha : ‖a‖ = 1) (v x : E) :
    ⟪across a v,across a x⟫ = ⟪v,x⟫ - ⟪v,a⟫ * ⟪x,a⟫ := by
  rw [show across a x = x - ⟪x,a⟫ • a from rfl, inner_sub_right, real_inner_smul_right,
    across_orth ha, mul_zero, sub_zero, across, inner_sub_left, real_inner_smul_left,
    real_inner_comm a x]

lemma spread (ha : ‖a‖ = 1) (v x : E) :
    ‖v‖^2 * ‖x‖^2 - ⟪v,x⟫^2 ≤
      2 * (‖across a v‖^2 * ‖x‖^2 + ‖across a x‖^2 * ‖v‖^2) := by
  have h := abs_real_inner_le_norm (across a v) (across a x)
  rw [across_inner ha] at h
  have b := mul_le_mul (abs_real_inner_le_norm v a) (abs_real_inner_le_norm x a)
    (abs_nonneg _) (by positivity)
  rw [ha, mul_one, mul_one, ← abs_mul] at b
  have j := (le_abs_self _).trans (show
      |(⟪v,a⟫ * ⟪x,a⟫) * (⟪v,a⟫ * ⟪x,a⟫ - ⟪v,x⟫)| ≤
        ‖v‖ * ‖x‖ * (‖across a v‖ * ‖across a x‖) by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul b h (abs_nonneg _) (by positivity))
  have d : ‖v‖^2 * ‖x‖^2 - (⟪v,a⟫ * ⟪x,a⟫)^2 ≤
      ‖across a v‖^2 * ‖x‖^2 + ‖across a x‖^2 * ‖v‖^2 := by
    rw [across_sq ha, across_sq ha]
    have t := mul_nonneg (sq_nonneg ‖across a v‖) (sq_nonneg ‖across a x‖)
    rw [across_sq ha, across_sq ha] at t
    linarith
  linarith only [d,j,sq_nonneg (‖across a v‖ * ‖x‖ - ‖across a x‖ * ‖v‖),
    sq_nonneg (⟪v,a⟫ * ⟪x,a⟫ - ⟪v,x⟫)]

def residual (x : ι → E) (c : ι → ℝ) (v : E) :=
  v - ∑ i, (c i * ⟪v,x i⟫) • x i

def energy (x : ι → E) (c : ι → ℝ) (v : E) := ∑ i, c i * ⟪v,x i⟫^2

def mass (x : ι → E) (c : ι → ℝ) := ∑ i, c i * ‖x i‖^2

lemma energy_eq (x : ι → E) (c : ι → ℝ) (v : E) :
    energy x c v = ‖v‖^2 - ⟪v,residual x c v⟫ := by
  simp only [residual, inner_sub_right, inner_sum, real_inner_smul_right,
    real_inner_self_eq_norm_sq, sub_sub_cancel, energy, sq, mul_assoc]

lemma mass_upper (hc : ∀ i, 0 ≤ c i) (x : ι → E) (v : E) :
    energy x c v ≤ mass x c * ‖v‖^2 := by
  rw [mass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc, ← mul_pow, ← sq_abs, mul_comm ‖x i‖]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm v (x i)) 2) (hc i)

lemma cross_energy (ha : ‖a‖ = 1) (hc : ∀ i, 0 ≤ c i) (x : ι → E) (v : E) :
    ‖across a v‖^2 ≤ 2*‖v‖*‖residual x c v‖ +
      energy x c v * mass (fun i => across a (x i)) c := by
  let z := across a v
  have pair : ⟪z,v⟫ = ‖z‖^2 := by
    unfold z
    rw [across_sq ha, across, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_comm a v, sq ⟪a,v⟫]
  have e := real_inner_le_norm z (residual x c v)
  have u := e.trans (mul_le_mul_of_nonneg_right (across_le ha v) (norm_nonneg _))
  conv_lhs at u =>
    rw [residual, inner_sub_right, pair, inner_sum]
  have q (i : ι) : ⟪z,x i⟫ = ⟪z,across a (x i)⟫ := by
    rw [show across a (x i) = x i - ⟪x i,a⟫ • a from rfl, inner_sub_right,
      real_inner_smul_right, show ⟪z,a⟫ = 0 from across_orth ha v, mul_zero, sub_zero]
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => √(c i) * ⟪v,x i⟫) (fun i => √(c i) * ⟪z,x i⟫)
  simp only [mul_pow, mul_mul_mul_comm (√_) _ (√_) _, ← sq,
    Real.sq_sqrt (hc _)] at b
  have cc : energy x c z ≤ mass (fun i => across a (x i)) c * ‖z‖^2 := by
    unfold energy
    simp_rw [q]
    exact mass_upper hc _ z
  have ep : 0 ≤ energy x c v := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  let S := ∑ i, c i * ⟪v,x i⟫ * ⟪z,x i⟫
  have sqs : S^2 ≤ energy x c v * (mass (fun i => across a (x i)) c * ‖z‖^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left cc ep)
    simpa only [S,energy,mul_assoc] using b
  have h : 2*S ≤ ‖z‖^2 + energy x c v * mass (fun i => across a (x i)) c := by
    by_cases hz : ‖z‖ = 0
    · rw [hz] at sqs ⊢
      have hm : 0 ≤ mass (fun i => across a (x i)) c :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
      nlinarith only [sqs, mul_nonneg ep hm]
    apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hz)).mp
    linarith only [sqs, sq_nonneg (S - ‖z‖^2)]
  simp only [real_inner_smul_right] at u
  change ‖z‖^2 - S ≤ _ at u
  change ‖z‖^2 ≤ _
  linarith

lemma energy_gap (ha : ‖a‖ = 1) (hc : ∀ i, 0 ≤ c i) (x : ι → E) (v : E) :
    ‖v‖^2 * mass x c - energy x c v ≤ 2 * (‖across a v‖^2 * mass x c +
      mass (fun i => across a (x i)) c * ‖v‖^2) := by
  unfold mass energy
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by
    linarith only [mul_le_mul_of_nonneg_left (spread ha v (x i)) (hc i)])

lemma inverse_bound {r : ℝ} (hr : 0 < r) (rs : r ≤ 1/64)
    (ha : ‖a‖ = 1) (hc : ∀ i, 0 ≤ c i)
    (thin : mass (fun i => across a (x i)) c ≤ r)
    (gap : mass x c ≤ 1-2*r ∨ 1+32*r ≤ mass x c) (v : E) :
    r*‖v‖ ≤ ‖residual x c v‖ := by
  by_contra! bad
  have vp : 0 < ‖v‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt bad) hr.le
  have h := mul_lt_mul_of_pos_left bad vp
  have b := abs_real_inner_le_norm v (residual x c v)
  rw [abs_le] at b
  have eq := energy_eq x c v
  have low : (1-r)*‖v‖^2 < energy x c v := by linarith
  have high : energy x c v < (1+r)*‖v‖^2 := by linarith
  rcases gap with g|g
  · linarith only [low,mass_upper hc x v,mul_le_mul_of_nonneg_right g (sq_nonneg ‖v‖),
      mul_pos hr (sq_pos_of_pos vp)]
  have ep : 0 ≤ energy x c v := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have cl : ‖across a v‖^2 ≤ 4*r*‖v‖^2 := by
    have e : energy x c v ≤ 2*‖v‖^2 := by
      linarith only [high, mul_le_mul_of_nonneg_right rs (sq_nonneg ‖v‖),sq_nonneg ‖v‖]
    linarith only [cross_energy ha hc x v,h,mul_le_mul_of_nonneg_left thin ep,
      mul_le_mul_of_nonneg_right e hr.le]
  have mp : 0 ≤ mass x c := by linarith
  have u : 1+5*r ≤ (1-8*r)*mass x c := by
    apply le_trans _ (mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ 1-8*r))
    nlinarith
  linarith only [energy_gap ha hc x v, high, mul_le_mul_of_nonneg_right cl mp,
    mul_le_mul_of_nonneg_right thin (sq_nonneg ‖v‖), mul_le_mul_of_nonneg_right u (sq_nonneg ‖v‖),
    mul_pos hr (sq_pos_of_pos vp)]

lemma score_bound {r K : ℝ} (hr : 0 < r) (rs : r ≤ 1)
    (hc : ∀ i, 0 ≤ c i) (v : E) (b : r*‖v‖ ≤ ‖residual x c v‖)
    (i : ι) (hi : K^2 ≤ c i) : r * |K * ⟪v,x i⟫| ≤ 2*‖residual x c v‖ := by
  let y := residual x c v
  have e : (K * ⟪v,x i⟫)^2 ≤ energy x c v := by
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans
    exact Finset.single_le_sum (f := fun j => c j * ⟪v,x j⟫^2)
      (fun j _ => mul_nonneg (hc j) (sq_nonneg _)) (Finset.mem_univ i)
  rw [energy_eq] at e
  have g : (K * ⟪v,x i⟫)^2 ≤ ‖v‖^2 + ‖v‖*‖y‖ := by
    linarith only [e,(abs_le.mp (abs_real_inner_le_norm v y)).1,
      show ⟪v,y⟫ = ⟪v,residual x c v⟫ from rfl]
  have b' : r*‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg _) rs
  change _ ≤ 2*‖y‖
  have t : (r * |K * ⟪v,x i⟫|)^2 ≤ (2*‖y‖)^2 := by
    rw [mul_pow,sq_abs]
    change r*‖v‖ ≤ ‖y‖ at b
    linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg r),
      pow_le_pow_left₀ (by positivity) b 2, mul_le_mul b b' (by positivity) (norm_nonneg _),
      sq_nonneg ‖y‖]
  exact le_of_sq_le_sq t (by positivity)

end

end LongTails.Proofs.MeanLogistic
