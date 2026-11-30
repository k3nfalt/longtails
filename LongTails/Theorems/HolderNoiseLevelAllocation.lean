import LongTails.Setups.HolderNoiseNonconvex
import LongTails.Proofs.HolderNoiseLevelAllocationAccuracy
import LongTails.Proofs.HolderNoiseLevelAllocationRates
import LongTails.Proofs.HolderNoiseExecution
import LongTails.Proofs.HolderNoiseCount

namespace OracleTemplate.HolderNoiseLevelAllocation

open MeasureTheory DyadicHolder HolderNoise LongTails.Setups.HolderNoiseNonconvex
open LongTails.Proofs.HolderNoiseAccuracy

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let D := p.L * p.Δ / p.ε ^ 2
  let A := p.σ ^ 2 / p.ε ^ 2
  let S := D * A
  let X := p.Δ * p.M * (p.L / p.ε) ^ (1 - 2 * p.ν) / p.ε ^ 3
  let Y := p.Δ * p.M ^ (1 / (2 * p.ν)) * p.σ ^ (2 - 1 / p.ν) / p.ε ^ 3
  let H := 1 + Real.logb 2 (2 + 16 * D)
  let G := (1 - (2 : ℝ) ^ (1/2 - p.ν))⁻¹ + (1 - (2 : ℝ) ^ (-(1/2 : ℝ)))⁻¹
  let U := 3200 * H ^ 2 * (1 + D + A + max X Y)
  let V := if p.ν < 1/2 then 512 * (1 - (2 : ℝ) ^ (p.ν - 1/2))⁻¹ ^ 2 * X else 256 * G ^ 2 * Y
  let W := if p.ν = 1/2 then U else 1 + 32 * (D + A) + V
  ⌈min (min (600 * (1 + D + A + S)) U) W⌉₊

set_option maxHeartbeats 600000 in
theorem result : Convergence LongTails.Setups.HolderNoiseNonconvex.spec budget := by
  let prior := fun (q : Params) => selectConfig
    (if q.ν ≤ 1/2 then tcfg q.L (q.M * tEta q.L q.ε ^ (2*q.ν-1)) (1/2) q.σ q.Δ q.ε
      else tcfg q.L q.M q.ν q.σ q.Δ q.ε) (anchorConfig q.L q.σ q.Δ q.ε)
  let fresh := fun (q : Params) => LevelAllocation.config q.L q.M q.ν q.σ q.Δ q.ε
  refine ⟨fun q => outputAlgorithm (fresh q) (prior q) q.x0, ?_, fun _ _ => trivial⟩
  intro q hq f O hadm
  obtain ⟨hL,hM,hν,hν1,hσ,hΔ,hε⟩ := hq
  let cfg := selectConfig (fresh q) (prior q)
  have hb : off cfg (cfg.K+1) ≤ budget q 0 := by
    rw [← calls_eq_off]
    apply (Nat.cast_le (α := ℝ)).mp
    unfold budget
    refine le_trans ?_ (Nat.le_ceil _)
    dsimp only [cfg]
    rw [select_calls, Nat.cast_min]
    have h := combined_calls_le hL hM hν hν1 hσ hΔ hε
    dsimp only at h
    rw [show 1 + (q.L*q.Δ + q.σ^2)/q.ε^2 = 1+q.L*q.Δ/q.ε^2+q.σ^2/q.ε^2 by ring,
      show q.L*q.Δ*q.σ^2/q.ε^4 = q.L*q.Δ/q.ε^2*(q.σ^2/q.ε^2) by ring,
      show 16*q.L*q.Δ/q.ε^2 = 16*(q.L*q.Δ/q.ε^2) by ring] at h
    refine le_min ((min_le_right ..).trans h) ?_
    split_ifs with heq hlo
    · exact (min_le_right ..).trans (h.trans (min_le_right ..))
    · rw [mul_add, ← add_assoc]
      exact (min_le_left ..).trans (LevelAllocation.low_calls hL hM hν hlo hσ hΔ hε)
    · rw [mul_add, ← add_assoc]
      exact (min_le_left ..).trans
        (LevelAllocation.high_calls hL hM (lt_of_le_of_ne (le_of_not_gt hlo) (Ne.symm heq)) hν1 hσ hΔ hε)
  refine execution_successful q ⟨hL,hM,hν,hν1,hσ,hΔ,hε⟩ cfg (budget q 0) ?_ hb f ?_ O hadm
  · dsimp only [cfg, selectConfig]
    split
    · intro k
      unfold DyadicConfig.batch
      split <;> exact LevelAllocation.size_pos ..
    · exact selected_batches q.L q.M q.ν q.σ q.Δ q.ε
  · intro g p H hgap
    let acc (c : DyadicConfig) : Prop :=
      ∫⁻ ω, ENNReal.ofReal ‖gradient f (X c g q.x0 0 ω.2 ω.1.val)‖
        ∂((PMF.uniformOfFintype (Fin (c.K+1))).toMeasure.prod
          (Measure.infinitePi fun _ : ℕ => (p : Measure q.Ω))) ≤ ENNReal.ofReal q.ε
    change acc (selectConfig (fresh q) (prior q))
    unfold selectConfig
    split
    · exact LevelAllocation.accuracy H hε q.x0 hgap
    · exact selected_accuracy H hν1 hσ hΔ hε q.x0 hgap

end OracleTemplate.HolderNoiseLevelAllocation
