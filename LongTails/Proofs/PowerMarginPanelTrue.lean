import LongTails.Proofs.PowerMarginPanelBillCost
import LongTails.Proofs.PowerMarginPanelSignal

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

variable (C : Scale)

include H

lemma noise_le : noise p a ≤ 1 := by
  have hd : 1 ≤ (p.d:ℝ) := by exact_mod_cast NeZero.pos p.d
  have ha : 0 < a := by linarith [H.lower,H.valid.2.2.2.2.2.2]
  have he : amp p a ≤ 6*a :=
    (div_le_self ha.le (one_le_sqrt.mpr hd)).trans (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow H.amp_pos.le he H.valid.2.1.1.le)
    H.valid.2.2.1.le) (H.signal.trans (by norm_num))

noncomputable def powerSignal (hd : C.δ = 1024*C.L^2*noise p a) : C.Signal where
  p := prob p a
  η := noise p a*(2*(5*C.width.u))^p.β
  pos := mul_nonneg H.noise_pos.le (rpow_nonneg
    (by have := (show 0 < C.width.u from exp_pos _); positivity) _)
  range := H.range_prob
  vary _ _ _ _ hu hv := by
    refine (H.prob_shift hu hv).trans ?_
    rw [hd,mul_comm (noise p a)]
    apply mul_le_mul_of_nonneg_right _ H.noise_pos.le
    have hl := C.sig
    have hh := C.one
    refine le_trans (weak_pow (by have := hl.1; positivity)
      ⟨H.valid.2.1.1.le,by linarith [H.high]⟩) ?_
    linarith [one_le_pow₀ hh (n:=2),mul_le_mul_of_nonneg_right hl.2 (sq_nonneg C.L)]
  stable _ _ _ _ hu hv := H.prob_shift hu hv

lemma tiny (hd : C.δ = 1024*C.L^2*noise p a) (ht : 8*(n:ℝ) ≤ exp (p.β*C.L)) :
    8*n*(H.powerSignal C hd).η ≤ 1 := by
  let z := exp (p.β*C.L)
  have hβ := H.valid.2.1.1
  have hz : 1 ≤ z := one_le_exp_iff.mpr (mul_nonneg hβ.le C.pos.le)
  have hh : 2*(5*C.width.u) ≤ exp (-(2*C.L)) := by
    change 2*(5*exp (-(3*C.L))) ≤ _
    have ht' := C.grow (a:=-3) (b:=-2) (by norm_num)
    rw [neg_mul,neg_mul] at ht'
    linarith [exp_pos (-(3*C.L))]
  have he : (H.powerSignal C hd).η ≤ z⁻¹*z⁻¹ := by
    have hq := (show 0 < C.width.u from exp_pos _)
    refine le_trans (mul_le_mul H.noise_le (rpow_le_rpow (by positivity) hh hβ.le)
      (rpow_nonneg (by positivity) _) zero_le_one) ?_
    unfold z
    rw [one_mul,←exp_neg,←exp_add,←exp_mul]
    exact le_of_eq (congrArg _ (by ring))
  change 8*(n:ℝ) ≤ z at ht
  have hz' : 0 < z := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8*(n:ℝ))) ?_
  field_simp
  nlinarith [one_le_pow₀ hz (n:=2)]

end Beam

end LongTails.Proofs.PowerMarginPanel
