import LongTails.Setups.TimedPairedGradients
import LongTails.Proofs.TimedLocalSchedule

open MeasureTheory DistributedTemplate
open LongTails.Setups.TimedPairedGradients
open LongTails.Algorithms.TimedLocal
open LongTails.Proofs.TimedLocal

namespace LongTails.Theorems.TimedLocalAcceleration

noncomputable def budget (p : Params) : Time :=
  let Z := (p.σ*p.D/p.ε)^2
  let w := 17 + ⌈Real.logb 2 (((p.d : ℝ)+1) * (1 + (p.L+p.S)*p.D^2/p.ε + Z))⌉₊
  let C := p.b * (p.d*w + 64 : ℕ)
  let K := ⌊C/p.h⌋₊ + 1
  let R := ⌈16 * Real.sqrt (p.L/p.ε) * p.D / K +
    32 * Real.sqrt (p.S / (p.ε * Real.sqrt K)) * p.D + 512 * Z / (p.m * (K : ℝ))⌉₊
  R * (3*K*p.h + 2*C)

theorem result : TimedConvergence LongTails.Setups.TimedPairedGradients.spec budget := by
  refine ⟨method, ?_⟩
  intro p hp
  change Params at p
  refine ⟨trivial, ?_⟩
  intro f O hO
  change Point p → ℝ at f
  obtain ⟨g,μ,ν,η,P,r,hd,hw,hs,h,rfl⟩ := hO
  let K := depth p
  let R := epochs p K
  let q := factor p R
  have hb : budget p = (R : Time) * duration p K := by
    change (R : Time) * (3*K*p.h + 2*(p.b * payload p)) = _
    unfold duration
    ring
  rw [hb]
  refine ⟨Filter.Eventually.of_forall (fun seed => ?_), ?_⟩
  · exact (execution p K R q g P seed.2).finite seed.1
  · have he : (fun seed : Unit × Samples p =>
        execute (system p g P) (method p) (R*duration p K) seed.1 seed.2) =
        fun seed => output p g seed.2 := by
      funext seed
      exact scheduled p K R q g P seed.2 seed.1
    obtain ⟨hm,hi,ha⟩ := accuracy h hp hd hw hs
    let Q : ProbabilityMeasure Unit := (method p).law
    have ht : MeasurePreserving Prod.snd ((Q : Measure Unit).prod (P : Measure (Samples p))) (P : Measure (Samples p)) :=
      measurePreserving_snd
    refine ⟨?_,r,h.minimum,?_,?_⟩
    · erw [he]
      exact hm.comp measurable_snd
    · erw [he]
      exact ht.integrable_comp_of_integrable hi
    · erw [he]
      exact (transfer ht (((loss_meas h).comp hm).sub measurable_const)).le.trans ha

end LongTails.Theorems.TimedLocalAcceleration
