import LongTails.Proofs.PowerMarginResponse
import LongTails.Proofs.PowerMarginSlab

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginDensity

open PowerMarginResponse PowerMarginRegular

variable (m : Model)

lemma raw (t : ℝ) :
    mag m t ^ 2 ≤ m.δ^2 * (1 + 1 / max m.γ |t|) := by
  let r := √(t^2+m.γ^2)
  have hγ := m.hγ
  have hr : 0 < r := by unfold r; positivity
  have hx : max m.γ |t| ≤ r := by
    refine max_le (le_sqrt_of_sq_le (by nlinarith [sq_nonneg t]))
      (le_sqrt_of_sq_le (by nlinarith [sq_abs t,sq_nonneg m.γ]))
  rw [mag,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [alt hγ]
  change (r^(1-2*m.a) / r)^2 ≤ _
  rw [← rpow_sub_one hr.ne',← Real.rpow_mul_natCast hr.le]
  push_cast
  have hm : 0 < max m.γ |t| := hγ.trans_le (le_max_left _ _)
  rcases le_total r 1 with hs|hs
  · have he : r^((1-2*m.a-1)*2) ≤ r^(-1:ℝ) :=
      rpow_le_rpow_of_exponent_ge hr hs (by linarith [m.ha'])
    rw [Real.rpow_neg_one] at he
    exact he.trans ((by simpa using one_div_le_one_div_of_le hm hx :
      r⁻¹ ≤ 1 / max m.γ |t|).trans (le_add_of_nonneg_left zero_le_one))
  have he : r^((1-2*m.a-1)*2) ≤ r^(0:ℝ) :=
    rpow_le_rpow_of_exponent_le hs (by linarith [m.ha])
  rw [rpow_zero] at he
  exact he.trans (le_add_of_nonneg_right (by positivity))

lemma rescaled {R : ℝ} (hR : 0 < R) (hR' : R ≤ 4) {n : ℕ}
    (hn : (1/2:ℝ)^n * R ≤ m.γ) (t : ℝ) :
    R * mag m t ^ 2 ≤ m.δ^2 * (4 + 1 / max ((1/2:ℝ)^n) (|t|/R)) := by
  refine (mul_le_mul_of_nonneg_left (raw m t) hR.le).trans ?_
  rw [mul_left_comm,mul_add,mul_one]
  refine mul_le_mul_of_nonneg_left (add_le_add hR' ?_) (sq_nonneg _)
  rw [← div_eq_mul_one_div,div_le_div_iff₀
    (m.hγ.trans_le (le_max_left _ _)) (by positivity),mul_max_of_nonneg _ _ hR.le,
    mul_div_cancel₀ _ hR.ne',one_mul,mul_comm R]
  exact max_le_max_right _ hn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure Posterior (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  f : E → ℝ
  D : E → E →L[ℝ] ℝ
  hd : ∀ x, HasFDerivAt f (D x) x
  hn : ∀ x, 0 ≤ f x
  hb : ∀ x, ‖f x‖ ≤ 1

namespace Posterior

variable (p : Posterior E)

lemma int : Integrable p.f (stdGaussian E) := by
  have hc := continuous_iff_continuousAt.mpr fun x => (p.hd x).continuousAt
  exact Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ p.hb)

def Calm (u : E) :=
  ‖u‖ = 1 ∧ ∃ s : E → ℝ, (∀ x, p.D x u = p.f x * s x) ∧ MemLp s 2 (stdGaussian E) ∧
    (∫ x, s x ^ 2 * p.f x ∂stdGaussian E) ≤ ∫ x, p.f x ∂stdGaussian E

lemma moment {u v : E} {R : ℝ} (h : p.Calm u) (hR : 0 < R) (hv : R ≤ ⟪v,u⟫)
    (a : ℝ) (n : ℕ) :
    (∫ x, 1 / max ((1/2:ℝ)^n) (|⟪v,x⟫+a|/R) * p.f x ∂stdGaussian E) ≤
      (1+32*n) * ∫ x, p.f x ∂stdGaussian E := by
  obtain ⟨hu,s,hs,hi,hc⟩ := h
  apply PowerMarginSlab.inverse_bound (by fun_prop) p.hn p.int
  intro t ht
  simpa only [div_le_iff₀ hR] using PowerMarginSlab.near hu p.hd p.hn p.hb hs hi hc hR hv a ht

lemma hazard {v : E} {R : ℝ} (hR : 0 < R) (hr : R ≤ 4) (a : ℝ)
    {n : ℕ} (hn : (1/2:ℝ)^n * 4 ≤ m.γ)
    (h : R ≤ m.γ ∨ ∃ u, p.Calm u ∧ R ≤ ⟪v,u⟫) :
    (∫ x, R * mag m (⟪v,x⟫+a) ^ 2 * p.f x ∂stdGaussian E) ≤
      m.δ^2*(5+32*n)*(∫ x, p.f x ∂stdGaussian E) := by
  have hpos (x : E) : 0 ≤ R * mag m (⟪v,x⟫+a) ^ 2 * p.f x :=
    mul_nonneg (by positivity) (p.hn _)
  rcases h with h|⟨u,h,hv⟩
  · rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ hpos)
      (p.int.const_mul _) (ae_of_all _ fun x => ?_)
    apply mul_le_mul_of_nonneg_right _ (p.hn _)
    refine (mul_le_mul_of_nonneg_left (raw m _) hR.le).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [mul_add,mul_one,← div_eq_mul_one_div]
    have he : R / max m.γ |⟪v,x⟫+a| ≤ 1 :=
      div_le_one_of_le₀ (h.trans (le_max_left _ _)) (m.hγ.le.trans (le_max_left _ _))
    linarith
  let z := fun x : E => 1 / max ((1/2:ℝ)^n) (|⟪v,x⟫+a|/R)
  have hi : Integrable (fun x => z x * p.f x) (stdGaussian E) := by
    refine p.int.bdd_mul (c := 1 / ((1/2:ℝ)^n)) (by unfold z; apply Measurable.aestronglyMeasurable; fun_prop)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < z x by unfold z; positivity)]
    exact one_div_le_one_div_of_le (by positivity) (le_max_left _ _)
  have hh := (p.int.const_mul 4).add hi
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ hpos)
    (hh.const_mul (m.δ^2)) (ae_of_all _ fun x => ?_)) ?_
  · simp only [Pi.add_apply,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rescaled m hR hr
      ((mul_le_mul_of_nonneg_left hr (by positivity)).trans hn) _) (p.hn x)
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (p.int.const_mul _) hi,integral_const_mul,mul_assoc (m.δ^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change _ + (∫ x, 1 / max ((1/2:ℝ)^n) (|⟪v,x⟫+a|/R) * p.f x ∂stdGaussian E) ≤ _
  linarith only [p.moment h hR hv a n]

end Posterior

end LongTails.Proofs.PowerMarginDensity
