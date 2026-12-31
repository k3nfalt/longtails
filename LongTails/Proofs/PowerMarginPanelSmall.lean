import LongTails.Proofs.PowerMarginPanelAverage
import LongTails.Proofs.PowerMarginPanelIterate

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginErosion PowerMarginPrefix

variable {E : Type} [MeasurableSpace E] {n : ℕ}

lemma log_light {g : E → ℝ} (hg : Light g) (h : ∀ p, 1 ≤ g p) :
    Light (fun p => log (g p)) := by
  obtain ⟨C,hC⟩ := hg.bound
  refine ⟨hg.meas.log,fun p => log_nonneg (h p),C,fun p => ?_⟩
  exact (log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (h p))).trans
    ((sub_le_self _ zero_le_one).trans (hC p))

variable {D : Decoder k d} {L r s b : ℝ}

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma small_total (T : Experiment (Grid k d) n) (hc : T.Cost s b)
    (hL : 0 < L) (hk : (k:ℝ) ≤ exp L) (hr : 0 < r) (hs : 0 < s)
    (ht : 2*(2*r/(s/normer s)) ≤ (2^20*L^8)⁻¹)
    (hw : ∀ P x B G, ((D.find P x B G).card:ℝ) ≤ L^8)
    (δ : ℝ) (xs : Tape n → List (Point d)) (hlen : ∀ t, (xs t).length = 2*n)
    (P : Memory k d) :
    (∫ G, ∫ W, T.truth (fun t p => log (tally D L δ r (xs t) P p))
      (G-s • W,G) ∂stdGaussian (Grid k d) ∂stdGaussian (Grid k d)) ≤
      2*n*(exp (-9*L)+δ^2*2^22*L^8)+n*b := by
  apply T.average hc (fun t => log_light (tally_light _ _ _ _ _ _) (tally_one _ _ _ _ _ _))
  intro t B
  have h := tally_mean hL hk hr (div_pos hs (normer_pos s)) ht
    (fun P x => hw P x (normer s • B)) δ ((normer s)⁻¹ • B) (xs t) P
  rw [hlen,Nat.cast_mul,Nat.cast_ofNat] at h
  have hp (p) := lt_of_lt_of_le zero_lt_one (tally_one D L δ r (xs t) P p)
  simp_rw [exp_sub,exp_log (hp _)]
  rw [integral_div,div_le_iff₀ (exp_pos _),one_mul]
  exact h

end LongTails.Proofs.PowerMarginPanel
