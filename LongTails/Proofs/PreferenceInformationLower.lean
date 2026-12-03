import LongTails.Proofs.PreferenceLinearFamily
import LongTails.Proofs.PreferenceTranscriptBound
import LongTails.TemplateLowerBound

open MeasureTheory OracleTemplate
open scoped unitInterval
open LongTails.Setups.StronglyConvexDueling (Ball)
open LongTails.Setups.FlatPreferenceConvex (Params)
open LongTails.Setups.FlatPreferenceConvexHard (spec)
open LongTails.Proofs.PreferenceLinearFamily
open LongTails.Proofs.DuelingTestingExecution

namespace LongTails.Proofs.PreferenceInformationLower

lemma confidence {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    4/3 < Real.log (1/δ) ∧ δ*(Real.exp (Real.log (1/δ)/2)-1) ≤ 1/4 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 4)
    ((le_div_iff₀ hδ).2 (by linarith : 4*δ ≤ 1))
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h
  have he : Real.exp (Real.log (1/δ)/2)^2 = 1/δ := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by positivity)]
  have hm := congrArg (fun x : ℝ => x*δ) he
  change Real.exp (Real.log (1/δ)/2)^2 * δ = (1/δ)*δ at hm
  rw [div_mul_cancel₀ 1 hδ.ne'] at hm
  constructor
  · linarith only [h, Real.log_two_gt_d9]
  · nlinarith only [hm, mul_nonneg hδ.le (sq_nonneg (Real.exp (Real.log (1/δ)/2)-2))]

lemma budget_energy {p : Params} (hp : spec.valid p) {n : ℕ}
    (hn : n ≤ ⌊(p.d/(96*(p.k+1 : ℝ)*p.ε^2))^(p.k+1) * Real.log (1/p.δ)/(32*p.c^2)⌋₊) :
    n * (p.c^2 * (96*(p.k+1 : ℝ)*p.ε^2/p.d)^(p.k+1)) ≤ Real.log (1/p.δ)/32 := by
  obtain ⟨⟨_, _, hc, _, _, _, hε, hδ, _⟩, _, _, hδ'⟩ := hp
  have hd : 0 < (p.d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hL := (confidence hδ hδ').1
  have hlog : 0 ≤ Real.log (1/p.δ) := by linarith
  have hcast : (n:ℝ) ≤ (p.d/(96*(p.k+1 : ℝ)*p.ε^2))^(p.k+1) * Real.log (1/p.δ)/(32*p.c^2) :=
    (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  have hrec : (p.d/(96*(p.k+1 : ℝ)*p.ε^2)) * (96*(p.k+1 : ℝ)*p.ε^2/p.d) = 1 := by
    field_simp
  apply (mul_le_mul_of_nonneg_right hcast (show 0 ≤ p.c^2*(96*(p.k+1 : ℝ)*p.ε^2/p.d)^(p.k+1)
    by positivity)).trans_eq
  calc
    _ = Real.log (1/p.δ)/32 * ((p.d/(96*(p.k+1 : ℝ)*p.ε^2)) *
          (96*(p.k+1 : ℝ)*p.ε^2/p.d))^(p.k+1) := by
          rw [mul_pow (p.d/(96*(p.k+1 : ℝ)*p.ε^2))]
          field_simp
    _ = _ := by rw [hrec, one_pow, mul_one]

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma exists_failure {p : Params} (hp : spec.valid p) (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d))
    (n : ℕ) (hn : n * (p.c^2 * (96*(p.k+1 : ℝ)*p.ε^2/p.d)^(p.k+1)) ≤ Real.log (1/p.δ)/32) :
    ∃ θ : Signs p.d, ¬spec.successful p (loss p θ)
      (fun s : A.Seed × (ℕ → I) => execute (oracle (chance p θ)) A (fun _ => n) s.1 s.2)
      ⟨(A.law : Measure _).prod (uniforms : Measure (ℕ → I)), inferInstance⟩ := by
  classical
  by_contra! hall
  let P := (A.law : Measure A.Seed).prod (uniforms : Measure (ℕ → I))
  let out (θ : Signs p.d) (s : A.Seed × (ℕ → I)) :=
    execute (oracle (chance p θ)) A (fun _ => n) s.1 s.2
  let bad (θ : Signs p.d) (s : A.Seed × (ℕ → I)) := if fails p θ (out θ s) then (1:ℝ) else 0
  let total (s : A.Seed × (ℕ → I)) := ∑ θ, bad θ s
  let L := Real.log (1/p.δ)
  let η := L/2
  let rate := p.c^2 * (96*(p.k+1 : ℝ)*p.ε^2/p.d)^(p.k+1)
  have hε : 0 < p.ε := hp.1.2.2.2.2.2.2.1
  have hδ : 0 < p.δ := hp.1.2.2.2.2.2.2.2.1
  have hconf := confidence hδ hp.2.2.2
  have hη : 0 ≤ η := by dsimp [η,L]; linarith only [hconf.1]
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hη)
  let event (θ : Signs p.d) := {s : A.Seed × (ℕ → I) | p.ε < loss p θ (out θ s) + 2*p.ε}
  have hm (θ : Signs p.d) : Measurable (out θ) := (hall θ).1
  have hev (θ : Signs p.d) : MeasurableSet (event θ) :=
    measurableSet_lt measurable_const (((loss_continuous p θ).measurable.comp
      (measurable_subtype_coe.comp (hm θ))).add_const _)
  have hind (θ : Signs p.d) : bad θ = (event θ).indicator (fun _ => (1:ℝ)) := by
    funext s
    simp [bad, fails, event, Set.indicator]
  have hi (θ : Signs p.d) : Integrable (bad θ) P := by
    rw [hind]
    exact (integrable_const _).indicator (hev θ)
  have htotal : Integrable total P := integrable_finsetSum _ fun θ _ => hi θ
  have hupper (θ : Signs p.d) : (∫ s, bad θ s ∂P) ≤ p.δ := by
    obtain ⟨u, hu, hpr⟩ := (hall θ).2
    have hmin := hu (minimizer p θ).property
    change loss p θ u.val ≤ loss p θ (minimizer p θ).val at hmin
    rw [minimum_value] at hmin
    rw [hind]
    change (∫ s, (event θ).indicator (1 : A.Seed × (ℕ → I) → ℝ) s ∂P) ≤ p.δ
    rw [integral_indicator_one (hev θ)]
    change P.real {s | p.ε < loss p θ (out θ s) - loss p θ u.val} ≤ p.δ at hpr
    apply le_trans _ hpr
    refine measureReal_mono ?_ (measure_ne_top P _)
    intro s hs
    change p.ε < loss p θ (out θ s) + 2*p.ε at hs
    change p.ε < loss p θ (out θ s) - loss p θ u.val
    linarith
  have hu : (∫ s, total s ∂P) ≤ (2:ℝ)^p.d * p.δ := by
    dsimp [total]
    rw [integral_finsetSum _ (fun θ _ => hi θ)]
    convert Finset.sum_le_sum (s := Finset.univ) (fun θ _ => hupper θ) using 1
    simp [Signs]
  have hs (a : A.Seed) : η*((2:ℝ)^p.d/2) ≤ (Real.exp η-1)*(∫ ξ, total (a,ξ) ∂(uniforms : Measure _))
      + n*((2:ℝ)^p.d*rate) := by
    have hslice (θ : Signs p.d) : Integrable (fun ξ => bad θ (a,ξ)) (uniforms : Measure _) := by
      have hev' : MeasurableSet ((fun ξ : ℕ → I => (a,ξ)) ⁻¹' event θ) :=
        (hev θ).preimage measurable_prodMk_left
      have hid (ξ : ℕ → I) : bad θ (a,ξ) = ((fun ξ : ℕ → I => (a,ξ)) ⁻¹' event θ).indicator
          (fun _ => (1:ℝ)) ξ := by rw [hind]; rfl
      simp_rw [hid]
      exact (integrable_const _).indicator hev'
    have hei (θ : Signs p.d) :
        (∫ ξ, bad θ (a,ξ) ∂(uniforms : Measure _)) =
        DuelingBinaryTesting.acceptance A.update (fun st => (1+signal p θ (A.query st).2)/2)
          (fun st => fails p θ (A.output st)) n (A.initial a) := by
      dsimp only [bad, out]
      simp_rw [execute_readout, readout_integral]
      rfl
    dsimp only [total]
    rw [integral_finsetSum _ (fun θ _ => hslice θ)]
    simp_rw [hei]
    apply PreferenceTranscriptBound.failure_cost A.update
      (fun θ st => signal p θ (A.query st).2) (fun θ st => fails p θ (A.output st)) hη
    · intro θ st
      rw [signal_eq hp]
      exact signal_bound hp _ _
    · exact fun st => energy hp (A.query st).2
    · exact fun st => fair_failures hε (A.output st)
  have hin := integral_mono (integrable_const (μ := (A.law : Measure _)) (η*((2:ℝ)^p.d/2)))
    ((htotal.integral_prod_left.const_mul (Real.exp η-1)).add (integrable_const (n*((2:ℝ)^p.d*rate)))) hs
  have hre : (∫ s, total s ∂P) =
      ∫ a, ∫ ξ, total (a,ξ) ∂(uniforms : Measure _) ∂(A.law : Measure _) := integral_prod _ htotal
  change (∫ _ : A.Seed, η*((2:ℝ)^p.d/2) ∂(A.law : Measure _)) ≤
    ∫ a, (Real.exp η-1)*(∫ ξ, total (a,ξ) ∂(uniforms : Measure _)) + n*((2:ℝ)^p.d*rate) ∂(A.law : Measure _) at hin
  rw [integral_add (htotal.integral_prod_left.const_mul _) (integrable_const _), integral_const_mul (Real.exp η - 1),
    ← hre] at hin
  simp only [integral_const, probReal_univ, one_smul] at hin
  have hh := mul_le_mul_of_nonneg_left hu he
  have hpos : 0 < (2:ℝ)^p.d := by positivity
  have hforce : η/2 ≤ (Real.exp η-1)*p.δ + n*rate := by
    apply le_of_mul_le_mul_left _ hpos
    nlinarith only [hin, hh]
  change (n:ℝ)*rate ≤ L/32 at hn
  change 4/3 < L ∧ p.δ*(Real.exp η-1) ≤ 1/4 at hconf
  have hηdef : η = L/2 := rfl
  rw [hηdef] at hforce hconf
  linarith only [hforce, hconf.1, hconf.2, hn]

end LongTails.Proofs.PreferenceInformationLower
