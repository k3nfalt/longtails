import LongTails.Proofs.PowerMarginPanelHeat

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Gram

noncomputable def dry (x : Point d) :=
  fuel (1/(2*√d)) x + fuel (-(1/(2*√d))) x

lemma dry_pos (x : Point d) : 0 ≤ dry x :=
  add_nonneg (exp_pos _).le (exp_pos _).le

lemma dry_bound (hd : 0 < (d:ℝ)) (x : Point d) (L : ℝ) :
    |‖x‖^2-d| ≤ 4*√d*(L+dry x/exp L) := by
  let t := 1/(2*√d)/2*(‖x‖^2-d)
  have hh : dry x = exp t + exp (-t) := by
    unfold dry fuel t
    rw [neg_div,neg_mul]
  have ht : |t| ≤ L+dry x/exp L := by
    rw [hh,add_div,←exp_sub,←exp_sub,abs_le]
    constructor <;> linarith [exp_pos (t-L),exp_pos (-t-L),add_one_le_exp (t-L),
      add_one_le_exp (-t-L)]
  have he : 4*√d*|t| = |‖x‖^2-d| := by
    unfold t
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(2*√d)/2)]
    field_simp; ring
  rw [←he]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

lemma dry_integral {f : Grid k d → Point d} (hf : Measurable f)
    (h : (stdGaussian (Grid k d)).map f = stdGaussian (Point d)) (hd : 1 ≤ (d:ℝ)) :
    Integrable (fun G => dry (f G)) (stdGaussian (Grid k d)) ∧
      (∫ G, dry (f G) ∂stdGaussian (Grid k d)) ≤ 6 := by
  obtain ⟨hi,h₁⟩ := fuel_int hd (1/(2*√d)) (abs_of_nonneg (by positivity))
  obtain ⟨hj,h₂⟩ := fuel_int hd (-(1/(2*√d))) (by rw [abs_neg,abs_of_nonneg (by positivity)])
  have hm : Measurable (dry (d:=d)) := by unfold dry fuel; fun_prop
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mp
    (by rw [h]; exact hi.add hj),?_⟩
  rw [←integral_map hf.aemeasurable hm.aestronglyMeasurable,h]
  unfold dry
  rw [integral_add hi hj]
  linarith

end Gram

end LongTails.Proofs.PowerMarginPanel
