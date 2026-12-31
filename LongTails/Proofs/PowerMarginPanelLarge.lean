import LongTails.Proofs.PowerMarginPanelBank
import LongTails.Proofs.PowerMarginPanelSmall

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginPrefix PowerMarginErosion

variable {n : ℕ} {T : Tape n → Type} [∀ t, Fintype (T t)] [∀ t, DecidableEq (T t)] {L α b : ℝ}

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma large_total (S : Experiment (Grid k d) n) (hc : S.Cost 1 b)
    (hk : (k:ℝ)+1 ≤ exp (2*L)) (hL : 1 ≤ L) (hT : ∀ t, (Fintype.card (T t):ℝ) ≤ exp L)
    (ha : 2*(17*α) ∈ Set.Icc (exp (-(8*L))) ((2:ℝ)^(-24:ℤ)))
    {x : (t : Tape n) → T t → Point d} (hx : ∀ t i, ‖x t i‖ ≤ 1) :
    (∫ G, ∑ t, (S.law G).mass n t * log (bank L α (x t) G) ∂stdGaussian (Grid k d)) ≤
      2+2^36*((k:ℝ)*d+1)*(8*L)*α+n*b := by
  let f (t : Tape n) (p : Grid k d × Grid k d) := log (bank L α (x t) p.2)
  have hf (t) : Light (f t) :=
    (log_light (bank_light _ _ _) (bank_one _ _ _)).comp measurable_snd
  have h : Experiment.Moment 1 (2+2^36*((k:ℝ)*d+1)*(8*L)*α) f := by
    intro t B
    have hv : 1/2 ≤ 1/normer 1 := by
      rw [le_div_iff₀ (normer_pos _)]
      have hh : normer 1 ≤ 2 := by rw [normer,sqrt_le_iff]; norm_num
      linarith
    have he := bank_mean hk hL (hT t) ha (hx t) ((normer 1)⁻¹ • B) hv
    have hp (G : Grid k d) := lt_of_lt_of_le zero_lt_one (bank_one L α (x t) G)
    simp only [f,exp_sub,exp_log (hp _)]
    rw [integral_div,div_le_iff₀ (exp_pos _),one_mul]
    exact he
  simpa only [Experiment.truth,f,integral_const,probReal_univ,one_smul] using S.average hc hf h

end LongTails.Proofs.PowerMarginPanel
