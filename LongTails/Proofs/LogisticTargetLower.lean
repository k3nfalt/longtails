import LongTails.Proofs.LogisticTargetExecution
import LongTails.Proofs.SeparableLogisticPracticalLower

open Real
open LongTails.Setups.SeparableLogisticLossGD hiding spec
open LongTails.Setups.LogisticTargetLoss
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticTargetLoss

lemma practical {row : Regime} {p : Params} (hp : (rowSpec row).valid p)
    {η : ℝ} (hη : 0 < η) (t : ℕ) :
    let κ := (p.R/p.γ)^2
    let Δ := log 2 - p.ε
    let M := min (p.n : ℝ) (log (2/p.ε)/p.ε)
    t ≤ ⌊κ*Δ*M/2^42⌋₊ →
      ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨⟨⟨ep, gp, ⟨I⟩⟩, eu⟩, n5, hc, _⟩ := hp
  have rp := (SeparableLogisticNormalization.rows_scaled I gp).1
  intro κ Δ M ht
  have cp : 0 < κ := sq_pos_of_pos (div_pos rp gp)
  have hn : 1 ≤ (p.n : ℝ) := by exact_mod_cast p.n.pos
  have d0 : 0 ≤ Δ := sub_nonneg.mpr eu.le
  have mp : 0 ≤ M := le_min (by positivity)
    (div_nonneg (zero_le_one.trans (SeparableLogisticPracticalScale.logs ep eu).1) ep.le)
  let β := SeparableLogisticPracticalScale.angular κ
  have b : 1/2 ≤ β := by
    apply le_trans _ (le_max_right _ _)
    have h : 2/κ ≤ 1/2 := (div_le_iff₀ cp).mpr (by change 64 ≤ κ at hc; linarith)
    linarith
  have hm := (SeparableLogisticPracticalScale.sample_bounds hn cp ep eu).2.2
  have hm' : M/2 ≤ SeparableLogisticPracticalScale.samples p.n κ p.ε := by
    change β*M ≤ _ at hm
    linarith only [hm, mul_le_mul_of_nonneg_right b mp]
  apply SeparableLogisticPracticalLower.hard I rp gp ep eu (by omega) hη t
  apply ht.trans (Nat.floor_mono _)
  change κ*Δ*M/2^42 ≤ max 0 (κ-2)*Δ*_ / 2^40
  have hκ : κ/2 ≤ max 0 (κ-2) := by
    apply le_trans _ (le_max_right ..)
    change 64 ≤ κ at hc
    linarith
  have h := mul_le_mul (mul_le_mul_of_nonneg_right hκ d0) hm'
    (by linarith only [mp]) (mul_nonneg (le_max_left ..) d0)
  linarith only [h]

lemma precision {p : Params} (ep : 0 < p.ε) (n5 : 5 ≤ (p.n : ℕ))
    (fine : (p.n : ℝ) < 1/sqrt p.ε) :
    let H := 1/sqrt p.ε
    1 ≤ log H ∧ p.ε ≤ 1/25 ∧ (p.n : ℝ) ≤ log (2/p.ε)/p.ε := by
  intro H
  have hn : 5 ≤ (p.n : ℝ) := by exact_mod_cast n5
  have hp : 0 < H := by dsimp [H]; positivity
  have hs : p.ε*H^2=1 := by dsimp [H]; rw [div_pow, one_pow, sq_sqrt ep.le]; field_simp
  change (p.n : ℝ) < H at fine
  have h5 : 5 ≤ H := hn.trans fine.le
  have ε5 : p.ε ≤ 1/25 := by
    nlinarith only [hs, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : 0 ≤ (5:ℝ)) h5 2) ep.le]
  have hl : 1 ≤ log (2/p.ε) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans ((le_div_iff₀ ep).mpr (by linarith)))
  refine ⟨(le_log_iff_exp_le hp).mpr (exp_one_lt_three.le.trans (by linarith)), ε5,
    (le_div_iff₀ ep).mpr ?_⟩
  have hh : H ≤ H^2 := by nlinarith only [h5, sq_nonneg (H-1)]
  nlinarith only [hl,hs,mul_le_mul_of_nonneg_right (fine.le.trans hh) ep.le]

end LongTails.Proofs.LogisticTargetLoss
