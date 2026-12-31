import LongTails.Proofs.PowerMarginPanelRotate
import LongTails.Proofs.PowerMarginPanelStrip
import LongTails.Proofs.PowerMarginPanelOmit

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale)

open PowerMarginErosion
open scoped BigOperators

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma stage_two {g : Grid k d × Grid k d → ℝ} (hg : Light g) {b : ℝ}
    (h : ∀ A B Z, tax B ≤ (𝔼 z, g (clue A Z C.σ C.s, Mask.view A B C.σ z)) +
      (C.waste A + C.waste B + C.waste Z) + b) :
    k*(d:ℝ)/128 ≤ (∫ G, ∫ W, g (G-C.s • W,G)
      ∂stdGaussian (Grid k d) ∂stdGaussian (Grid k d)) + b := by
  let f (p : Grid k d × Grid k d) (W : Grid k d) :=
    g (p.2-C.σ • W-√(C.s^2-C.σ^2) • p.1,p.2)
  have hf : Light (Function.uncurry f) := hg.comp (by fun_prop)
  let μ := stdGaussian (Grid k d)
  have hm := marginal hf μ
  let v (Z G : Grid k d) := ∫ W, f (Z,G) W ∂μ
  have hv : Light (Function.uncurry v) := hm
  have hu := C.ignore_waste (marginal hv μ) (b:=12*(k*d:ℝ)/C.L)
    (c:=b) (a:=k*(d:ℝ)/64) (fun Z => C.stage_one hg Z (fun A =>
      C.strip_mean hg A Z (fun B => h A B Z)))
  have ht (G : Grid k d) :
      (∫ Z, v Z G ∂μ) = ∫ W, g (G-C.s • W,G) ∂μ := by
    have he := rotate_pair C.sig.1 C.hs (f:=fun X => g (G-X,G)) (hg.comp (by fun_prop))
    simp only [sub_add_eq_sub_sub] at he
    exact he
  have he : (∫ Z, ∫ G, v Z G ∂μ ∂μ) = ∫ G, ∫ Z, v Z G ∂μ ∂μ := integral_integral_swap hv.integrable
  rw [he] at hu
  simp_rw [ht] at hu
  have hi : 6*(k*d:ℝ)/C.L+12*(k*d:ℝ)/C.L ≤ k*(d:ℝ)/128 := by
    rw [←add_div,div_le_iff₀ C.pos]
    linarith only [mul_le_mul_of_nonneg_left C.hL (by positivity : 0 ≤ k*(d:ℝ)),
      show 0 ≤ k*(d:ℝ) by positivity]
  unfold μ at hu
  linarith only [hu,hi]

end Scale

end LongTails.Proofs.PowerMarginPanel
