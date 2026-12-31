import LongTails.Proofs.PowerMarginPanelLines
import LongTails.Proofs.PowerMarginPanelMarginal

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale)

open PowerMarginPolicy PowerMarginPrefix PowerMarginErosion Session

variable {n : ℕ} (D : Tree n d) (T : Experiment (Grid k d) n)
    (x : Tape n → Point d)

lemma add_three {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, f x + g x + h x ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + ∫ x, h x ∂μ :=
  (integral_add' (hf.add hg) hh).trans (congrArg (· + ∫ x, h x ∂μ) (integral_add hf hg))

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma separate :
    (∫ G, ∫ W, C.invoice D T x (G-C.s • W,G)
      ∂stdGaussian (Grid k d) ∂stdGaussian (Grid k d)) =
    64*C.L*(∫ G, ∫ W, C.line D T (G-C.s • W,G)
      ∂stdGaussian (Grid k d) ∂stdGaussian (Grid k d)) +
    2^37*C.L^4*(∫ G, C.pile D T G ∂stdGaussian (Grid k d)) +
      ∫ G, C.error T x G ∂stdGaussian (Grid k d) := by
  let μ := stdGaussian (Grid k d)
  let f (G W : Grid k d) := C.line D T (G-C.s • W,G)
  have hf : Light (Function.uncurry f) := (C.line_light D T).comp (by fun_prop)
  have he (G : Grid k d) :
      (∫ W, C.invoice D T x (G-C.s • W,G) ∂μ) =
      64*C.L*(∫ W, f G W ∂μ) + 2^37*C.L^4*C.pile D T G + C.error T x G := by
    have hi : Integrable (f G) μ :=
      (hf.comp (g:=fun W => (G,W)) (by fun_prop)).integrable
    simp only [split_invoice]
    rw [add_three (hi.const_mul (64*C.L)) (integrable_const (2^37*C.L^4*C.pile D T G))
      (integrable_const (C.error T x G)),integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
  have h₁ := ((marginal hf μ).integrable (μ:=μ)).const_mul (64*C.L)
  have h₂ := ((C.pile_light D T).integrable (μ:=μ)).const_mul (2^37*C.L^4)
  have h₃ := (C.error_light T x).integrable (μ:=μ)
  unfold μ at he
  simp_rw [he]
  rw [add_three h₁ h₂ h₃,integral_const_mul,integral_const_mul]

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma pile_bound {b : ℝ} (hc : T.Cost 1 b)
    (hk : (k:ℝ)+1 ≤ exp (2*C.L)) (ht : 2*(n:ℝ) ≤ exp C.L)
    (ha : 2*(17*C.α) ∈ Set.Icc (exp (-(8*C.L))) ((2:ℝ)^(-24:ℤ))) :
    (∫ G, C.pile D T G ∂stdGaussian (Grid k d)) ≤
      2+2^36*((k:ℝ)*d+1)*(8*C.L)*C.α+n*b := by
  apply large_total (T:=fun t => Fin (route D n t).length)
    (x:=fun t => (route D n t).get) T hc hk C.one _ ha (fun t => route_unit D n t)
  intro t
  rw [Fintype.card_fin,route_size D n le_rfl,Nat.cast_mul,Nat.cast_ofNat]
  exact ht

end Scale

end LongTails.Proofs.PowerMarginPanel
