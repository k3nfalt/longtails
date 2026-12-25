import LongTails.Proofs.PointwiseSospZero
import LongTails.Proofs.PointwiseSospTuning
import LongTails.Proofs.PointwiseSospInstance
import LongTails.Proofs.RelativeHessianHardness

set_option exponentiation.threshold 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LongTails.Proofs.PointwiseSospHardness

open LongTails.Setups.PointwiseHessianSosp LongTails.Algorithms.PointwiseHessianSosp
open OracleTemplate MeasureTheory PointwiseSospTuning PointwiseSospComplexity PointwiseSospInstance
open PointwiseSospSimulation
open RelativeHessianTuning (edges)

variable {p : Params} {T : ℕ}

noncomputable def first (p : Params) : LongTails.Setups.PointwiseHessianStationarity.Params :=
  ⟨p.d, p.L₀, p.L₁, p.Δ, 16 * p.ε, p.ε⟩

lemma reduction (hp : spec.valid p) (ht : 1 ≤ T) (hb : 2 ^ 500 * (T : ℝ) ≤ p.Δ * rate p)
    (he : rate p = Real.sqrt (p.L₀ + p.L₁ * p.ε) / (p.ε * Real.sqrt p.ε)) :
    LongTails.Setups.PointwiseHessianStationarity.spec.valid (first p) ∧
      T ≤ RelativeHessianTuning.limit (first p) := by
  have hs : RelativeHessianTuning.scale (first p) = p.Δ * rate p := by
    rw [he]
    unfold RelativeHessianTuning.scale first
    dsimp
    ring
  have ht' : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have h₀ := hp.1
  obtain ⟨hL₀,hL₁,hL,hΔ,hε,_⟩ := h₀
  refine ⟨⟨⟨hL₀, hL₁, hL, hΔ, mul_nonneg (by norm_num) hε.le, hε⟩, le_rfl, ?_, ?_⟩, ?_⟩
  · change 2 ^ 39 ≤ RelativeHessianTuning.scale (first p)
    linarith only [hs, ht', hb]
  · change 2 ^ 140 * (1 + ⌈RelativeHessianTuning.scale (first p)⌉₊) ^ 4 ≤ p.d
    rw [hs]
    have hdim : 2 ^ 400 * (1 + ⌈p.Δ * rate p + offset p⌉₊) ^ 4 ≤ p.d := hp.2
    exact le_trans (Nat.mul_le_mul (by norm_num)
      (Nat.pow_le_pow_left (Nat.add_le_add_left
        (Nat.ceil_mono (le_add_of_nonneg_right (offset_pos hp.1).le)) _) _)) hdim
  unfold RelativeHessianTuning.limit
  rw [hs]
  apply Nat.le_floor
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 39)).mpr
  linarith only [ht', hb]

lemma hard (hp : spec.valid p) (A : Algorithm (Point p) (Reply p) (Point p))
    (b : Fin 1 → ℕ) (hb : b 0 < ⌊p.Δ * rate p / 2 ^ 500⌋₊ + 1) :
    ∃ (f : Point p → ℝ) (O : Oracle (Point p) (Reply p)), spec.admissible p f O ∧
      ¬ spec.successful p f (fun ω : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b ω.1 ω.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have heq : b = fun _ => b 0 := funext (fun i => congrArg b (Subsingleton.elim i 0))
  by_cases hzero : b 0 = 0
  · rw [heq, hzero]
    exact PointwiseSospZero.hard hp A
  have ht : 1 ≤ b 0 := by omega
  have hc := count hp.1 hb
  rcases le_total (scale p ^ 2 / p.δ ^ 3)
    (Real.sqrt (p.L₀ + p.L₁ * p.ε) / (p.ε * Real.sqrt p.ε)) with hg | hk
  · obtain ⟨hv,hl⟩ := reduction hp ht hc (max_eq_left hg)
    obtain ⟨f,O,⟨hf,hg',hd,_,ho⟩,hn⟩ := RelativeHessianHardness.hard (first p) hv A b hl
    exact ⟨f,O,⟨hf,hg',hd,ho⟩,fun hs => hn ⟨hs.1,hs.2.1,hs.2.2.1⟩⟩
  rw [heq]
  obtain ⟨hD,hd,hsize⟩ := dimension hp hc ht
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure _).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩
  have hT : b 0 < edges (b 0) := by unfold edges; omega
  obtain ⟨w,hw⟩ := failure hp.1 (amplitude_pos hp.1) (frequency_pos hp.1) (cutoff_ge hp.1)
    (product hp.1) (far hp.1) A P (b 0) hT ((p.d : ℝ) / 2) hD hd hsize
  let π := FiniteSumNondualLowerAveraging.coordinateEmbedding w
  refine ⟨scaled (amplitude p) (frequency p) (cutoff p (b 0)) π,
    oracle (amplitude p) (frequency p) (cutoff p (b 0)) π, ?_, ?_⟩
  · exact admissible hp.1 (amplitude_pos hp.1) (frequency_pos hp.1) (cutoff_ge hp.1)
      (sizes hp.1) (gap_budget hp.1 hc ht (max_eq_right hk)) π
  exact hw

lemma relative_nonempty : ∃ p : Params, spec.valid p ∧ p.L₀ = 0 ∧ p.L₁ = 1 ∧ p.δ < p.ε := by
  let p : Params := ⟨2 ^ 400 * (1 + (2 ^ 500 + 4)) ^ 4, 0, 1, 2 ^ 500, 4, 1⟩
  refine ⟨p, ?_, rfl, rfl, by norm_num [p]⟩
  norm_num [spec, regular, p, show Real.sqrt 4 = 2 by norm_num]

end LongTails.Proofs.PointwiseSospHardness
