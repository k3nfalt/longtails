import LongTails.Proofs.StrongGrowthSplitTuning
import LongTails.Proofs.StrongGrowthSplitDrift

open Set
open scoped RealInnerProductSpace

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex
open LongTails.Proofs

noncomputable def energy (p : Params) (f : Space p → ℝ) (u : Space p) (s : State p) : ℝ :=
  s.2.1 * (f s.2.2.1 - f u) + ‖s.2.2.2-u‖^2/2

lemma cold_step (p : Params) {f : Space p → ℝ} (u : Space p)
    (hg : ∀ x, HasGradientAt f (gradient f x) x) (hcont : Continuous (gradient f))
    (hc : ConvexOn ℝ univ f) (h0 : 0 < p.L0) (hR : 0 < p.R)
    (hQ : 1 ≤ confidence p) (hu : ‖p.x0-u‖ ≤ p.R)
    (hgs : ∀ x y, ‖gradient f x-gradient f y‖ ≤
      (p.L0 + slope p * sSup ((fun z => ‖gradient f z‖) '' segment ℝ x y)) * ‖x-y‖)
    (s : State p) (hA : 0 < s.2.1) (hrun : s.2.1 < 16*p.R^2/p.ε)
    (v m : Space p) (hp : ‖v-gradient f (predictor p s)‖ ≤ ‖gradient f (predictor p s)‖/8) :
    let a := increment p s.2.1 v
    let G := gradient f (predictor p s)
    let Q := confidence p
    let H := clip (p.R/(Q*a)) m
    energy p f u (cold p s v m) + 32*Q*a^2*‖G‖^2 ≤
      energy p f u s + GapStrongGrowth.energyIncrement Q a G
        (s.2.2.2-u-(32*Q*a) • G) H := by
  let A := s.2.1
  let r := ratio p A
  let a := increment p A v
  let Q := confidence p
  let y := predictor p s
  let G := gradient f y
  let H := clip (p.R/(Q*a)) m
  obtain ⟨ha,hcap,hloc,_,_⟩ := increment_bounds p hR h0 hQ hA v
  obtain ⟨hr,hr1,_,_⟩ := ratio_bounds p hR h0 hQ hA
  change 0 < a at ha
  change a ≤ A*r at hcap
  change 8192*Q*a*r*(p.L0+2*slope p*‖v‖) ≤ 1 at hloc
  have hq : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hS := slope_pos p hR
  let z := y - (128*Q*a*r) • v
  have hz := StrongGrowthSplitPotential.pilot_descent hg hcont h0 hS hgs y v
    (s := 128*Q*a*r) (by positivity) hp (by linarith only [hloc])
  have hz' : f z ≤ f y - (64*Q)*a*r*‖G‖^2 := by
    change f z ≤ f y - (128*Q*a*r)/2*‖G‖^2 at hz
    linarith only [hz]
  have hcap' : a ≤ (A+a)*r := by nlinarith only [hcap,mul_pos ha hr]
  have h := StrongGrowthSplitPotential.split_energy_step f hc s.2.2.1 y s.2.2.2 z u G H
    (project p (s.2.2.2-a • H)) A a r (64*Q) hA.le ha hr hr1 hcap' rfl
    (fun w => by have hh := Gradient.convex_support hc hg y w; change f y + ⟪gradient f y, w-y⟫ ≤ f w; linarith) hz' (project_distance p hu _)
  dsimp only at h ⊢
  rw [StrongGrowthSplitDrift.shifted_increment]
  simp only [cold, not_le.mpr hrun, ite_false, energy]
  change (A+a)*(f ((1-(a/((A+a)*r))) • s.2.2.1 + (a/((A+a)*r)) • z)-f u) +
    ‖project p (s.2.2.2-a • H)-u‖^2/2 + 32*Q*a^2*‖G‖^2 ≤
    A*(f s.2.2.1-f u)+‖s.2.2.2-u‖^2/2 +
      (-32*Q*a^2*‖G‖^2+a^2*‖H‖^2+a*⟪G-H,s.2.2.2-u⟫)
  nlinarith only [h, mul_nonneg (sq_nonneg a) (sq_nonneg ‖H‖)]

end OracleTemplate.StrongGrowthSplit
