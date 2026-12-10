import LongTails.Setups.StrongGrowthGeneralizedConvex
import LongTails.Proofs.StrongGrowthSplitAccuracy
import LongTails.Proofs.Execution

open MeasureTheory

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex
open ContinuizedSimilarQuasar

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let K := ⌈2^68 * (1 + Real.log (4 / p.δ)) *
    (2 + p.L1 * p.R + Real.sqrt (p.L0 * p.R^2 / p.ε))⌉₊
  2 * K * (⌈2 * Real.log (8 * (K + 1 : ℝ) / p.δ)⌉₊ + 2) * (⌈2^20 * p.ρ⌉₊ + 1)

theorem result : Convergence LongTails.Setups.StrongGrowthGeneralizedConvex.spec budget := by
  apply convergence_of_public_budget (S := spec) (fun p => budget p 0)
  refine ⟨algorithm, ?_, fun _ _ => trivial⟩
  intro p hp f O ho
  rcases hp with ⟨h0,h1,hR,_,hε,hd,hd1⟩
  rcases ho with ⟨g,μ,P,hIID,rfl,hc,hg,hcont,hgs,⟨u,hmin,hu⟩,horacle⟩
  have hBorel : WithLp.measurableSpace 2 (Fin p.d → ℝ) = borel (Space p) :=
    @BorelSpace.measurable_eq (Space p) _ (WithLp.measurableSpace 2 (Fin p.d → ℝ))
      (PiLp.borelSpace (X := fun _ : Fin p.d => ℝ) 2)
  have horacle' := Eq.mp (congrArg (fun m : MeasurableSpace (Space p) =>
    @LongTails.Setups.GapSmoothStrongGrowth.IsStrongGrowthOracle (Space p) p.Ω _ _ _ m _
      (μ : Measure _) _ f g p.ρ) hBorel) horacle
  let K := horizon p
  let N := (groups p+2)*batch p
  let k := 2*K
  let init := (0,warmState p true p.x0)
  let run := fun ξ : Fin k → Block p => (iterateSamples (transition p g) k init
    (fun i => unpack p (ξ i))).2.2.2.1
  have hb : budget p 0 = k*N := by
    have hscale : (2:ℝ)^68*(1+Real.log (4/p.δ)) = 2^60*confidence p := by unfold confidence; ring
    simp only [budget,hscale]
    exact Nat.mul_assoc _ _ _
  have hfin := finite_accuracy p u hg hcont hc h0 h1 hR hε hd hd1 hu hmin
    (larger_slope p _ hcont hgs) (μ : Measure _) horacle'
  let samples := fun s : Unit × (ℕ → p.Ω) => fun (i : Fin k) (j : Fin N) => s.2 (i.val*N+j.val)
  have hgroups := GapStrongGrowth.iid_groups_law (μ : Measure p.Ω) (P : Measure (ℕ → p.Ω)) hIID k N
  have hseed : MeasurePreserving Prod.snd ((Measure.dirac ()).prod (P : Measure (ℕ → p.Ω)))
      (P : Measure (ℕ → p.Ω)) := measurePreserving_snd
  have hpres := hgroups.comp hseed
  let O : Oracle (Space p) (Space p) :=
    {Seed := fun _ => p.Ω,law := P,answer := fun _ (_,x) ω => g x ω}
  have he (s : Unit × (ℕ → p.Ω)) : output p O (budget p 0) s.2 = run (samples s) := by
    rw [hb]; exact execute_blocks p g P s.2 k
  change @Measurable _ (Space p) _ (WithLp.measurableSpace 2 (Fin p.d → ℝ))
    (fun s : Unit × (ℕ → p.Ω) => output p O (budget p 0) s.2) ∧ _
  rw [hBorel]
  refine ⟨?_,u,hmin,?_⟩
  · simp_rw [he]
    exact hfin.1.comp hpres.measurable
  · change ((Measure.dirac ()).prod (P : Measure _))
      {s : Unit × (ℕ → p.Ω) | p.ε < f (output p O (budget p 0) s.2)-f u} ≤ _
    simp_rw [he]
    have hf : Measurable f := (continuous_iff_continuousAt.mpr
      (fun x => (hg x).differentiableAt.continuousAt)).measurable
    have hm : MeasurableSet {ξ | p.ε < f (run ξ)-f u} :=
      measurableSet_lt measurable_const ((hf.comp hfin.1).sub_const _)
    exact (hpres.measure_preimage hm.nullMeasurableSet).trans_le hfin.2

end OracleTemplate.StrongGrowthSplit
