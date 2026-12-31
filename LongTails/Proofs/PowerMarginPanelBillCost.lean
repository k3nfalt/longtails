import LongTails.Proofs.PowerMarginPanelTravel
import LongTails.Proofs.PowerMarginPanelWatch

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open LongTails.Setups.PowerMarginConvex PowerMarginLink PowerMarginMasked

variable {p : Params} {a : ℝ}

namespace Beam

variable (H : Beam p a)

open PowerMarginExecution PowerMarginPrefix PowerMarginPolicy Gram
open scoped unitInterval

variable [NeZero k] {n : ℕ}

lemma weak_pow {x b : ℝ} (hx : 0 ≤ x) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    x^b ≤ 1+x := by
  rcases le_total x 1 with h|h
  · linarith [rpow_le_one hx h hb.1]
  exact (rpow_le_rpow_of_exponent_le h hb.2).trans (by rw [rpow_one]; linarith)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma bill (D : Tree n p.d) (L : ℝ) (hL : 1 ≤ L) (hk : (k:ℝ) ≤ exp L)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (H.watch D k).Cost s ((1024*L^2*noise p a)^2) := by
  intro G i t
  let x := (D.ask i t).1
  let y := (D.ask i t).2
  let e (W : Grid k p.d) := travel k L x.val W + travel k L y.val W
  obtain ⟨hi,he⟩ := travel_int L hk x
  obtain ⟨hj,hf⟩ := travel_int L hk y
  have hi' : Integrable e (stdGaussian (Grid k p.d)) := hi.add hj
  have hh : (∫ W, e W ∂stdGaussian (Grid k p.d)) ≤ 2*(L+6) := by
    unfold e
    rw [integral_add hi hj]
    linarith only [he,hf]
  have hlow : 0 ≤ L := by linarith
  have hn := H.noise_pos
  have hp (W : Grid k p.d) : (H.watch D k).diff G s i t W ≤
      8*noise p a^2*(1+2*e W) := by
    have hx := travel_pos L hlow x.val W
    have hy := travel_pos L hlow y.val W
    have hz : 0 ≤ e W := add_nonneg hx hy
    have hu := H.prob_shift ((peak_move L x.val G W s hs).trans (le_add_of_nonneg_right hy))
      ((peak_move L y.val G W s hs).trans (le_add_of_nonneg_left hx))
    have ht := pow_le_pow_left₀ (abs_nonneg _) hu 2
    change _ ≤ (noise p a*(2*e W)^p.β)^2 at ht
    rw [sq_abs,mul_pow,←Real.rpow_mul_natCast (show 0 ≤ 2*e W by positivity)] at ht
    have hv := weak_pow (x:=2*e W) (b:=p.β*(2:ℕ)) (by positivity)
      ⟨by have := H.valid.2.1.1; positivity,by push_cast; linarith [H.high]⟩
    rw [mul_assoc (8:ℝ) (noise p a^2)]
    exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))
      (by norm_num)
  have hr := (integrable_const (1:ℝ)).add (hi'.const_mul 2)
  refine (integral_mono ((H.watch D k).diff_light G s i t).integrable
    (hr.const_mul _) hp).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (integrable_const _) (hi'.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,mul_pow]
  have hv := le_self_pow₀ hL (show 4 ≠ 0 by decide)
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (noise p a)),
    mul_le_mul_of_nonneg_right hv (sq_nonneg (noise p a)),
    mul_le_mul_of_nonneg_right hL (sq_nonneg (noise p a)),sq_nonneg (noise p a)]

end Beam

end LongTails.Proofs.PowerMarginPanel
