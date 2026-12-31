import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Real Set

namespace LongTails.Proofs.PowerMarginMellin

noncomputable def wave (s t : ℝ) := t * exp (-(s*t^2))

noncomputable def slope (s t : ℝ) := (1-2*s*t^2)*exp (-(s*t^2))

noncomputable def bend (s t : ℝ) := (-6*s*t+4*s^2*t^3)*exp (-(s*t^2))

lemma wave_diff (s t : ℝ) : HasDerivAt (wave s) (slope s t) t := by
  have h := hasDerivAt_id' t
  unfold wave slope
  convert h.mul (((h.pow 2).const_mul s).neg.exp) using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

lemma slope_diff (s t : ℝ) : HasDerivAt (slope s) (bend s t) t := by
  have h := hasDerivAt_id' t
  unfold slope bend
  convert (((h.pow 2).const_mul (2*s)).const_sub (1:ℝ)).mul
    (((h.pow 2).const_mul s).neg.exp) using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

noncomputable def density (a r s : ℝ) := s^(a-1) * exp (-(r*s))

noncomputable def core (a γ t : ℝ) := t*(t^2+γ^2)^(-a)

noncomputable def first (a γ t : ℝ) :=
  (t^2+γ^2)^(-a) - 2*a*t^2*(t^2+γ^2)^(-a-1)

noncomputable def second (a γ t : ℝ) :=
  -6*a*t*(t^2+γ^2)^(-a-1) + 4*a*(a+1)*t^3*(t^2+γ^2)^(-a-2)

variable {γ a r : ℝ}

lemma core_diff (hγ : 0 < γ) (a t : ℝ) : HasDerivAt (core a γ) (first a γ t) t := by
  have h := hasDerivAt_id' t
  have hh := (h.pow 2).add_const (γ^2)
  unfold core first
  convert h.mul (hh.rpow_const (p := -a) (Or.inl (by simp only [Pi.pow_apply]; positivity))) using 1
  simp only [Pi.pow_apply]
  ring

lemma first_diff (hγ : 0 < γ) (a t : ℝ) : HasDerivAt (first a γ) (second a γ t) t := by
  have h := hasDerivAt_id' t
  have hh := (h.pow 2).add_const (γ^2)
  unfold first second
  convert (hh.rpow_const (p := -a) (Or.inl (by simp only [Pi.pow_apply]; positivity))).sub
    (((h.pow 2).const_mul (2*a)).mul
      (hh.rpow_const (p := -a-1) (Or.inl (by simp only [Pi.pow_apply]; positivity)))) using 1
  simp only [Pi.pow_apply]
  rw [show -a-1-1 = -a-2 by ring]
  ring

lemma density_value (ha : 0 < a) (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0, density a r s) = r^(-a)*Gamma a := by
  unfold density
  rw [integral_rpow_mul_exp_neg_mul_Ioi ha hr,one_div,inv_rpow hr.le,rpow_neg hr.le]

lemma finite (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (density a r) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [density_value ha hr]
  positivity

lemma decompose (ha : 0 < a) (hγ : 0 < γ) (t : ℝ) :
    (∫ s : ℝ in Ioi 0, density a (γ^2) s * bend s t) = Gamma a * second a γ t := by
  let R := t^2+γ^2
  have hr : 0 < R := by unfold R; positivity
  have h₁ : 0 < a+1 := by positivity
  have h₂ : 0 < a+1+1 := by positivity
  have he (s : ℝ) (hs : s ∈ Ioi 0) :
      density a (γ^2) s * bend s t =
        -6*t * density (a+1) R s + 4*t^3 * density (a+1+1) R s := by
    have hp : s ≠ 0 := (mem_Ioi.mp hs).ne'
    unfold density bend
    rw [show a+1+1-1 = a+1-1+1 by ring,rpow_add_one hp,
      show a+1-1 = a-1+1 by ring,rpow_add_one hp,
      show -(R*s) = -(γ^2*s) + -(s*t^2) by unfold R; ring,exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add ((finite h₁ hr).const_mul _) ((finite h₂ hr).const_mul _),
    integral_const_mul,integral_const_mul,density_value h₁ hr,density_value h₂ hr,
    Gamma_add_one h₁.ne',Gamma_add_one ha.ne',show -(a+1) = -a-1 by ring,
    show -(a+1+1) = -a-2 by ring]
  unfold R second
  ring

end LongTails.Proofs.PowerMarginMellin
