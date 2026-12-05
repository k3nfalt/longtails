import LongTails.Proofs.SeparableLogisticPaddedBounds

namespace LongTails.Proofs.SeparableLogisticThreeHighCompact

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

lemma bounded {p : Params} (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε)
    (hn : 3 ≤ (p.n:ℕ)) {η H : ℝ} (rate : 0<η) (scale : p.ε*H^2=1)
    (hl : 3 ≤ H) (hu : H ≤ 10^200) :
    let c:=(p.R/p.γ)^2
    4 ≤ c → ∀t:ℕ,(t:ℝ) ≤ c*H/10^215 → ∃D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0) := by
  intro c big t cost
  have z : 0<p.R/p.γ := div_pos rp gp
  have ratio : 2 ≤ p.R/p.γ := by
    by_contra! small
    have q := (sq_lt_sq₀ z.le (by norm_num : (0:ℝ) ≤ 2)).mpr small
    change 4 ≤ (p.R/p.γ)^2 at big
    nlinarith only [big,q]
  have gr : p.γ/p.R ≤ 1/2 := by
    rw [div_le_div_iff₀ rp (by norm_num)]
    linarith only [(le_div_iff₀ gp).mp ratio]
  have fine : p.ε ≤ 1/8 := by
    have sq:=pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hl 2
    nlinarith only [scale,mul_le_mul_of_nonneg_left sq ep.le]
  apply SeparableLogisticPaddedBounds.planar (by omega) rp gp gr ep fine η rate t
  apply Nat.le_floor
  have one : 1 ≤ 1/p.ε := (le_div_iff₀ ep).mpr (by linarith only [fine])
  have gain : 0 ≤ log (min c (1/p.ε)) := log_nonneg (le_min (by linarith only [big]) one)
  have cp : 0 ≤ c := by linarith only [big]
  change (t:ℝ) ≤ c*(1+log (min c (1/p.ε)))/2^40
  nlinarith only [cost,mul_le_mul_of_nonneg_left hu cp,mul_nonneg cp gain,cp]

end LongTails.Proofs.SeparableLogisticThreeHighCompact
