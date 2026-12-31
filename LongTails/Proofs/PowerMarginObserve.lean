import LongTails.Proofs.PowerMarginExtract

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBackdrop

open PowerMarginPrefix PowerMarginArray PowerMarginHash PowerMarginReport
  PowerMarginLogBook PowerMarginRegistry PowerMarginExposure PowerMarginTerrain PowerMarginValley
  PowerMarginSlots PowerMarginRequest PowerMarginResponse PowerMarginFields PowerMarginForest
  PowerMarginReserve PowerMarginSpin PowerMarginBand PowerMarginCargoPath

variable {d n : ℕ} {τ : ℝ}

namespace Grid

variable (B : Grid d) (Q : Request n d) (A : Space d →L[ℝ] Space d) (ht : 0 < τ) (M : Model)

open PowerMarginFibre

variable (q : Tape n → Space d)

noncomputable def signal (x : B.E) :=
  ∑ t, (B.expmt Q A ht M).likelihood n t x * ⟪B.direction x,q t⟫

lemma signal_le (hq : ∀ t, ‖q t‖ ≤ 1) (x : B.E) :
    B.signal Q A ht M q x ≤ ‖B.direction x‖ := by
  let F := B.expmt Q A ht M
  refine (sum_le_sum (g:=fun t => F.likelihood n t x*‖B.direction x‖) ?_).trans_eq ?_
  · intro t _
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hq t))) ((F.trial x).pos n t)
  have he : ∑ t, F.likelihood n t x = 1 := (F.trial x).total n le_rfl
  rw [←sum_mul,he,one_mul]

lemma int_piece (t : Tape n) :
    Integrable (fun x => (B.expmt Q A ht M).likelihood n t x * ⟪B.direction x,q t⟫)
      (stdGaussian B.E) :=
  weighted _ (B.nice.inner_const _ |>.integrable (by norm_num)) n le_rfl _

lemma int_signal : Integrable (B.signal Q A ht M q) (stdGaussian B.E) :=
  integrable_finsetSum _ fun t _ => B.int_piece Q A ht M q t

lemma weak {p k : ℕ} (hd : 0 < d) (hp : n ≤ 2^p) (hk : (1/2:ℝ)^k * 4 ≤ M.γ)
    (ha : 0 < M.a) (hγ : M.γ ≤ 2) (hδ : 32*M.δ ≤ 1)
    (he : 2*(1024*τ*(4*(1/2:ℝ)^B.l)+(4*B.l+2)*(2*n+1:ℝ)^2*(4/5:ℝ)^B.m) ≤
      12*(1024*τ)*B.R*√M.γ)
    {r : ℝ} (hx : ∀ t, (finrank ℝ ((Q.panel A τ).P t n)ᗮ : ℝ) ≤ r)
    (hq : ∀ t, ‖q t‖ ≤ 1) (hc : √r+(p+1)*B.cost Q A ht M p k ≤ √d/32) :
    -(1/32:ℝ) ≤ ∫ x, B.signal Q A ht M q x ∂stdGaussian B.E := by
  have hh := (abs_le.mp ((B.limit Q A ht M hp hk ha hγ hδ he hx hq).trans hc)).1
  unfold signal
  rw [integral_finsetSum _ (fun t _ => B.int_piece Q A ht M q t)]
  simp only [direction,real_inner_smul_left,mul_left_comm _ ((√d)⁻¹),integral_const_mul,←mul_sum]
  rw [le_inv_mul_iff₀ (by positivity)]
  exact le_trans (by linarith : √d * -(1/32:ℝ) ≤ -(√d/32)) hh

end Grid

end LongTails.Proofs.PowerMarginBackdrop
