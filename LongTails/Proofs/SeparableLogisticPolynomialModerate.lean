import LongTails.Proofs.SeparableLogisticModerateHorizon

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticModerateHorizon

namespace LongTails.Proofs.SeparableLogisticPolynomialModerate

lemma polynomial {p : Params} (hn : (p.n : ℕ)=10) {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1/512)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B) (hcap : B*g^11 ≤ 1)
    (hε : 0 < p.ε) (hε' : p.ε ≤ g^17/65536) (he : p.ε < Real.log 2) (T : ℕ) (hT : (T:ℝ)*g^8 ≤ 1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  apply linear_horizon (k := 9) (by decide) (by omega) hg (by linarith) hR hγ hB hε he T
  have hn' : (p.n:ℝ)=10 := by exact_mod_cast hn
  rw [hn']
  have ht' := mul_le_mul_of_nonneg_right hT (pow_nonneg hg.le 9)
  have hsize := mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg T (α := ℝ))
  have htime : p.ε*T ≤ g^9/65536 := by nlinarith only [ht',hsize]
  have he' := pow_le_one₀ hg.le (show g ≤ 1 by linarith) (n := 17)
  nlinarith only [hε',he',hcap,mul_le_mul_of_nonneg_right htime (mul_nonneg hB.le (sq_nonneg g))]

end LongTails.Proofs.SeparableLogisticPolynomialModerate
