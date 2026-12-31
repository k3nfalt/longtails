import LongTails.Proofs.PowerMarginPolicyBound
import LongTails.Proofs.PowerMarginObserve
import LongTails.Proofs.PowerMarginConnection

open MeasureTheory OracleTemplate Finset Real Module
open scoped unitInterval RealInnerProductSpace
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginContrast

open PowerMarginPrefix PowerMarginLink PowerMarginPolicy PowerMarginExecution
  PowerMarginHash PowerMarginRequest PowerMarginResponse PowerMarginBackdrop PowerMarginTerrain
  PowerMarginLogBook PowerMarginRegistry PowerMarginValley PowerMarginTube

variable {d n : ℕ} {p : Params} {a τ : ℝ} {M : Model}

structure Scale (p : Params) (M : Model) (d : ℕ) (a τ : ℝ) : Prop where
  hp : parameterRange p
  hd : 0 < d
  ha : 0 < a
  ht : 0 < τ
  ht' : τ ≤ 1
  hg : 2^31*a ≤ (p.G:ℝ)
  hr : 2^32*a ≤ p.ρ
  hc : p.κ*(2^32*a)^p.β ≤ 1/4
  rate : 1-2*M.a = p.β
  size : M.δ = p.κ*(a*τ/√d)^p.β

namespace Scale

variable (H : Scale p M d a τ)

include H in
lemma link {z v : ℝ} (hz : |z| ≤ 2^32*a) (hv : z = a*τ/√d*v) :
    |PowerMarginSpline.clip (arg M v) - power p z| ≤ M.δ*M.γ^p.β := by
  have hd := H.hd
  have ha := H.ha
  have ht := H.ht
  have hh := H.hp.2.2.1
  have he : M.δ*|v|^p.β = p.κ*|z|^p.β := by
    rw [H.size,hv,abs_mul,abs_of_pos (by positivity : 0 < a*τ/√d),Real.mul_rpow
      (by positivity) (abs_nonneg _),mul_assoc]
  have hn := near M v
  rw [H.rate,he] at hn
  have hs := (hn.1.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (abs_nonneg _) hz H.hp.2.1.1.le) hh.le)).trans H.hc
  rw [(PowerMarginSpline.inside hs).1,power,ite_eq_left (hz.trans H.hr)]
  have hh' := PowerMarginResponse.hp M v
  have hx' : 0 ≤ M.δ*M.γ^p.β := mul_nonneg M.hδ.le (Real.rpow_nonneg M.hγ.le _)
  split
  · next hl =>
      have hv' : v < 0 := by
        by_contra! h
        rw [hv] at hl
        exact (not_lt.mpr (by positivity)) hl
      have hx : arg M v ≤ 0 := by rw [arg_eq]; exact (mul_neg_of_neg_of_pos hv' hh').le
      rw [abs_of_nonpos hx] at hn
      rw [abs_le]
      constructor <;> linarith
  next hl =>
    have hv' := nonneg_of_mul_nonneg_right (show 0 ≤ a*τ/√d*v by rw [←hv]; exact le_of_not_gt hl)
      (by positivity : 0 < a*τ/√d)
    have hx : 0 ≤ arg M v := by rw [arg_eq]; exact mul_nonneg hv' hh'.le
    rw [abs_of_nonneg hx] at hn
    rw [abs_le]
    constructor <;> linarith

end Scale

end LongTails.Proofs.PowerMarginContrast
