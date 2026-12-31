import LongTails.Proofs.PowerMarginErosionScale

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginPanel

variable {k : ℕ}

noncomputable def penalty (L : ℝ) (U : Finset (Fin k)) := exp (-10*L)^U.card

noncomputable def weight (δ : ℝ) (J : Finset (Fin k)) :=
  if J = ∅ then 1 else δ^2*(2^20)^J.card

lemma weight_nn (δ : ℝ) (J : Finset (Fin k)) : 0 ≤ weight δ J := by
  unfold weight
  split <;> positivity

lemma powers {a : ℝ} (ha : 0 ≤ a) (W : Finset (Fin k)) :
    ∑ J ∈ W.powerset, a^J.card ≤ exp (W.card*a) := by
  have h := prod_one_add (f:=fun _ : Fin k => a) W
  simp only [prod_const] at h
  rw [←h,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp a]) _

lemma penalties {L : ℝ} (hk : (k:ℝ) ≤ exp L) :
    ∑ U : Finset (Fin k), penalty L U ≤ exp (exp (-9*L)) := by
  have h := powers (exp_pos (-10*L)).le (univ : Finset (Fin k))
  rw [powerset_univ,card_univ,Fintype.card_fin] at h
  refine h.trans (exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans
    (by rw [←exp_add]; exact le_of_eq (congrArg exp (by ring)))

lemma cost_item {L δ t : ℝ} (hL : 0 < L) (ht : 0 ≤ t)
    (ht' : t ≤ (2^20*L^8)⁻¹) (J : Finset (Fin k)) :
    weight δ J * t^(J.card-1) ≤
      (if J = ∅ then 1 else 0) + δ^2*(2^20*L^8)*((L^8)⁻¹)^J.card := by
  by_cases h : J = ∅
  · simp only [h,weight,ite_true,card_empty,Nat.zero_sub,pow_zero,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  rw [weight,ite_eq_right h,ite_eq_right h,zero_add]
  have hj := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [hn,Nat.succ_sub_one]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' n) (by positivity))
  rw [pow_succ _ n,pow_succ _ n,mul_inv,mul_pow _ _ n,inv_pow (2^20:ℝ)]
  have ha := mul_inv_cancel₀ (by positivity : ((2:ℝ)^20)^n ≠ 0)
  have hb := mul_inv_cancel₀ (by positivity : L^8 ≠ 0)
  conv_lhs => rw [show ∀ a b c e f : ℝ, a * (b * c) * (e * f) = b * e * (a*c*f) from by intros; ring,ha,one_mul]
  conv_rhs => rw [show ∀ a b c e f : ℝ, a * (b * c) * (e * f) = c * f * (a*b*e) from by intros; ring,hb,one_mul]

lemma priced {L δ t : ℝ} (hL : 0 < L) (ht : 0 ≤ t)
    (ht' : t ≤ (2^20*L^8)⁻¹) (W : Finset (Fin k)) (hw : (W.card:ℝ) ≤ L^8) :
    (∑ J : Finset (Fin k), if J ⊆ W then weight δ J*t^(J.card-1) else 0) ≤
      exp (δ^2*2^22*L^8) := by
  rw [←sum_filter,show univ.filter (fun J => J ⊆ W) = W.powerset by ext; simp]
  refine (sum_le_sum fun J _ => cost_item (δ:=δ) hL ht ht' J).trans ?_
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (by simp),←mul_sum]
  have hw' : W.card*(L^8)⁻¹ ≤ 1 := (mul_inv_le_one_of_le₀ hw (by positivity))
  have he : ∑ J ∈ W.powerset, ((L^8)⁻¹)^J.card ≤ 4 :=
    (powers (by positivity) _).trans ((exp_le_exp.mpr hw').trans (by linarith [exp_one_lt_d9]))
  refine le_trans ?_ (add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ δ^2*(2^20*L^8))]

end LongTails.Proofs.PowerMarginPanel
