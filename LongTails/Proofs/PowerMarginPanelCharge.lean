import LongTails.Proofs.PowerMarginPanelBeam

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open LongTails.Setups.PowerMarginConvex PowerMarginLink PowerMarginMasked

variable {p : Params} {a : ℝ}

namespace Beam

variable (H : Beam p a)

noncomputable def charge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (v W : E) :=
  exp (-L) * (exp ⟪v,W⟫ + exp ⟪-v,W⟫)

lemma charge_ge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (v W : E) : |⟪v,W⟫| ≤ L + charge L v W := by
  unfold charge
  rw [mul_add,←exp_add,←exp_add,inner_neg_left,abs_le]
  constructor <;> linarith [add_one_le_exp (-L+⟪v,W⟫),add_one_le_exp (-L+ -⟪v,W⟫),
    exp_pos (-L+⟪v,W⟫),exp_pos (-L+ -⟪v,W⟫)]

lemma charge_int {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℝ) (v : E) (hv : ‖v‖ ≤ 1) :
    Integrable (charge L v) (stdGaussian E) ∧
    (∫ W, charge L v W ∂stdGaussian E) ≤ exp (-L)*6 := by
  have h (u : E) (hu : ‖u‖ ≤ 1) :
      Integrable (fun W => exp ⟪u,W⟫) (stdGaussian E) ∧
      (∫ W, exp ⟪u,W⟫ ∂stdGaussian E) ≤ 3 := by
    have hl : HasLaw (fun W => ⟪u,W⟫) (gaussianReal 0 (‖u‖^2).toNNReal) (stdGaussian E) :=
      ⟨by fun_prop,SymmetricReverseFisherGaussian.gaussian_projection u⟩
    have he := mgf_gaussianReal hl 1
    have hh : 0 < mgf (fun W => ⟪u,W⟫) (stdGaussian E) 1 := by rw [he]; positivity
    have hi := mgf_pos_iff.mp hh
    simp only [mgf,one_mul,mul_one,one_pow,zero_add,
      Real.coe_toNNReal _ (sq_nonneg _)] at he hi
    refine ⟨hi,he.le.trans ((exp_le_exp.mpr ?_).trans (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]))⟩
    nlinarith [norm_nonneg u]
  obtain ⟨hi,he⟩ := h v hv
  obtain ⟨hj,hf⟩ := h (-v) (by rwa [norm_neg])
  refine ⟨(hi.add hj).const_mul _,?_⟩
  unfold charge
  rw [integral_const_mul,integral_add hi hj]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

end Beam

end LongTails.Proofs.PowerMarginPanel
