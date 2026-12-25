import LongTails.Setups.TimedErrorFeedback
import LongTails.Proofs.FeedbackSchedule
import LongTails.Proofs.FeedbackTuning

namespace LongTails.Theorems.TimedErrorFeedback

open DistributedTemplate MeasureTheory
open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.TimedErrorFeedback
open LongTails.Proofs.TimedFeedback

noncomputable def budget (p : Params) : Time :=
  let N := if p.L * p.R ^ 2 ≤ 2 * p.ε then 0 else ⌈8 * Real.sqrt (p.L * p.R ^ 2 / p.ε)⌉₊
  let m := 1 + ⌊16 * p.D * N * Real.sqrt N / (p.L * p.R)⌋₊
  N * (4 * m * p.h + 2048 * (p.d + 1 : Time) * p.b)

theorem result : DistributedTemplate.TimedConvergence
    LongTails.Setups.TimedErrorFeedback.spec budget := by
  let rounds (p : Params) :=
    if p.L * p.R ^ 2 ≤ 2 * p.ε then 0 else ⌈8 * Real.sqrt (p.L * p.R ^ 2 / p.ε)⌉₊
  let config (p : Params) :=
    let N := rounds p
    configure p N (1 + ⌊16 * p.D * N * Real.sqrt N / (p.L * p.R)⌋₊)
  refine ⟨fun p => protocol p (config p) (budget p), ?_⟩
  intro p hp
  refine ⟨trivial, ?_⟩
  intro f O ho
  change Params at p
  change Sites p at f
  change valid p at hp
  obtain ⟨hc,hl,⟨u,hu,hr⟩,r,he,rfl⟩ := ho
  let a : Trial p := ⟨config p,fun i => gradient (f i),r⟩
  have H := a.geometry hp.1 f u hc hl hu hr
  have hm : 0 < a.c.m := Nat.add_pos_left Nat.one_pos _
  have hN : a.c.N = rounds p := rfl
  have h : a.stamp a.c.N ≤ budget p ∧ (∀ k < a.c.N, a.aligned k) ∧
      obj f (a.mom a.c.N).x - obj f u ≤ p.ε := by
    by_cases h0 : p.L*p.R^2 ≤ 2*p.ε
    · rw [hN,show rounds p = 0 by simp [rounds,h0],a.stamp_zero]
      exact ⟨zero_le,fun k hk => (Nat.not_lt_zero k hk).elim,a.skip H hp.1 h0⟩
    have hn : 8 * Real.sqrt (p.L*p.R^2/p.ε) ≤ (a.c.N : ℝ) := by
      rw [hN]
      unfold rounds
      rw [ite_eq_right h0]
      exact Nat.le_ceil _
    have hn' : 0 < a.c.N := by
      have hL := hp.1
      have hR := hp.2.1
      have hε := hp.2.2.2.1
      have hh : (0 : ℝ) < a.c.N := lt_of_lt_of_le (by positivity) hn
      exact_mod_cast hh
    have hcal := a.calibrate hp hn' rfl rfl (fun i => (he i).2)
    exact ⟨a.enough hcal H,fun k _ => a.synchronized hcal H k,
      a.accuracy hcal hn (a.summary hcal H).1⟩
  have hex := a.actual (budget p) hp hm h.1 h.2.1
  refine ⟨Filter.Eventually.of_forall fun seed => (hex seed).1, u,hu,?_⟩
  have hx : (fun seed : (a.A (budget p)).Seed × a.O.Seed =>
      obj f (execute a.O (a.A (budget p)) (budget p) seed.1 seed.2) - obj f u) =
      fun _ => obj f (a.mom a.c.N).x - obj f u := by
    funext seed
    rw [(hex seed).2]
  refine ⟨fun seed => (congrFun hx seed).le.trans h.2.2,?_⟩
  have hconst {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
      Integrable (fun _ => obj f (a.mom a.c.N).x - obj f u) (P : Measure Ω) ∧
      (∫ _ω, obj f (a.mom a.c.N).x - obj f u ∂(P : Measure Ω)) ≤ p.ε :=
    ⟨integrable_const _, by simpa using h.2.2⟩
  have hh := hconst (law a.O (a.A (budget p)))
  rw [← hx] at hh
  exact hh

end LongTails.Theorems.TimedErrorFeedback
