import LongTails.Proofs.PowerMarginPanelCredit

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginErosion

variable {T : Type} [Fintype T] [DecidableEq T] {L α : ℝ}

noncomputable def bank (L α : ℝ) (x : T → Point d) (G : Grid k d) :=
  1 + ∑ c : T → Slot L k, credit α x c G

lemma bank_one (L α : ℝ) (x : T → Point d) (G : Grid k d) :
    1 ≤ bank L α x G := le_add_of_nonneg_right (sum_nonneg fun c _ => (credit_light x c).pos G)

lemma bank_light (L α : ℝ) (x : T → Point d) : Light (bank (k:=k) L α x) := by
  have h : Light (fun G : Grid k d => ∑ c : T → Slot L k, credit α x c G) :=
    light_sum fun c => credit_light _ c
  obtain ⟨C,hc⟩ := h.bound
  exact ⟨h.meas.const_add _,fun G => zero_le_one.trans (bank_one _ _ _ _),
    1+C,fun G => add_le_add le_rfl (hc G)⟩

lemma cover_all (x : T → Point d) {c : T → Slot L k} {G : Grid k d}
    (h : G ∈ admitted α x c) :
    totalRows c/(2^20*(8*L)^2)-toll c ≤ log (bank L α x G) := by
  rw [le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one (bank_one _ _ _ _))]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (single_le_sum (f:=fun i => credit α x i G)
    (fun i _ => (credit_light _ i).pos G) (mem_univ c))
  rw [credit,Set.indicator_of_mem h]

lemma bank_mean (hk : (k:ℝ)+1 ≤ exp (2*L)) (hL : 1 ≤ L)
    (hT : (Fintype.card T:ℝ) ≤ exp L)
    (ha : 2*(17*α) ∈ Set.Icc (exp (-(8*L))) ((2:ℝ)^(-24:ℤ)))
    {x : T → Point d} (hx : ∀ t, ‖x t‖ ≤ 1) (y : Grid k d) {v : ℝ} (hv : 1/2 ≤ v) :
    (∫ Z, bank L α x (y+v • Z) ∂stdGaussian (Grid k d)) ≤
      exp (2+2^36*((k:ℝ)*d+1)*(8*L)*α) := by
  have hi (c : T → Slot L k) := ((credit_light (α:=α) x c).comp
    (show Measurable (fun Z => y+v • Z) from by fun_prop)).integrable (μ:=stdGaussian (Grid k d))
  have hn : (Fintype.card T:ℝ)*k ≤ exp (8*L) := by
    refine (mul_le_mul hT (show (k:ℝ) ≤ exp (2*L) by linarith) (by positivity)
      (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_exp]
    linarith
  unfold bank
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun c _ => hi c)),
    integral_finsetSum _ (fun c _ => hi c),integral_const,probReal_univ,one_smul]
  refine le_trans (add_le_add le_rfl (sum_le_sum fun c _ =>
    credit_integral hL hn ha hx y hv c)) ?_
  rw [←sum_mul]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (fee_total hk hL hT)
    (exp_pos _).le)) ?_
  have hp := lt_of_lt_of_le (exp_pos _) ha.1
  have h₀ : 0 < L := by linarith
  have hp' : 0 < α := by linarith
  let z := exp (2^36*((k:ℝ)*d+1)*(8*L)*α)
  have hz : 1 ≤ z := one_le_exp_iff.mpr (by positivity)
  rw [exp_add (2:ℝ),show exp 2=exp 1*exp 1 by rw [←exp_add]; norm_num]
  change 1 + exp 1*z ≤ exp 1*exp 1*z
  nlinarith [add_one_le_exp 1,mul_le_mul_of_nonneg_right (add_one_le_exp 1) (show 0 ≤ z by positivity),
    mul_le_mul_of_nonneg_right (add_one_le_exp 1) (show 0 ≤ exp 1*z by positivity)]

end LongTails.Proofs.PowerMarginPanel
