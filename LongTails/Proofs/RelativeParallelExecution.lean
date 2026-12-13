import LongTails.Setups.ParallelRelativeMonotone
import LongTails.Proofs.RelativeParallelRates
import LongTails.Proofs.RelativeParallelHiding
import LongTails.Proofs.Execution

open MeasureTheory OracleTemplate
open scoped Real

namespace LongTails.Proofs.RelativeParallelExecution

open LongTails.Setups.ParallelRelativeMonotone
open RelativeSpectralModel RelativeMask RelativeParallelHiding

private lemma finite_failure {ι Ω : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (g : ι → Ω → ℝ) {ε : ℝ} (he : 0 < ε)
    (h : ∀ ω, (Fintype.card ι : ℝ) * (3 * ε / 2) ≤ ∑ i, g i ω) :
    ∃ i, ¬ (Integrable (g i) (P : Measure Ω) ∧ (∫ ω, g i ω ∂(P : Measure Ω)) ≤ ε) := by
  by_contra hn
  push Not at hn
  have hi := integrable_finsetSum Finset.univ (fun i _ => (hn i).1)
  have hl := integral_mono (integrable_const _) hi h
  have hu : (∑ i, ∫ ω, g i ω ∂(P : Measure Ω)) ≤ Fintype.card ι * ε := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hn i).2)
  rw [integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ (fun i _ => (hn i).1)] at hl
  have hc : (0 : ℝ) < Fintype.card ι := by positivity
  nlinarith [mul_pos hc he]

lemma failure (q : Params) (hq : spec.valid q) (b : ℕ)
    (hb : b ≤ ⌊(q.L * q.R * q.p / (40 * q.ε)) ^ (1 / q.p) / 2⌋₊)
    (A : Algorithm (Batch q.d q.m q.P) (Batch q.d q.m q.P) (Space q)) :
    ∃ (f : Space q → Space q) (O : Oracle (Batch q.d q.m q.P) (Batch q.d q.m q.P)),
      spec.admissible q f O ∧
        ¬ spec.successful q f
          (fun w : A.Seed × ((k : ℕ) → O.Seed k) => execute O A (fun _ => b) w.1 w.2)
          ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨hP, hL, hR, he, hp, hp1, ha, ha1, hr, hd, hm⟩ := hq
  obtain ⟨hbd, hμL, ⟨M⟩⟩ := RelativeParallelRates.spectrum hL hR he hp hp1 hr rfl hd hb
  obtain ⟨δ, hm0, hβ, hδ, hδ1, hbudget, hsize⟩ :=
    RelativeParallelRates.threshold hp hp1 ha ha1 hP hbd hm
  let μ := 8 * q.ε / q.R
  have hμ : 0 ≤ μ := by unfold μ; positivity
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure A.Seed).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩
  let U := Keys q.d (Signs q.m)
  let v := fun s : U => direction ∘ s
  have hv : ∀ s i, ‖v s i‖ = 1 := fun s i => direction_unit hm0 (s i)
  let a := fun s : U => answer M direction δ s (P := q.P)
  let O := fun s : U => ({ answer := fun _ query _ => a s query.2 } :
    Oracle (Batch q.d q.m q.P) (Batch q.d q.m q.P))
  let g := fun (s : U) (w : A.Seed × (ℕ → Unit)) =>
    ‖F M (v s) (execute (O s) A (fun _ => b) w.1 w.2)‖
  have hs : (Fintype.card (Test q.d b q.P) : ℝ) *
      (2 * Real.exp (-(δ ^ 2 * q.m / 8))) ≤ 1 / 4 := by
    simp only [Test, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    simpa only [mul_assoc] using hsize
  have hl : ∀ w, (Fintype.card U : ℝ) * (3 * q.ε / 2) ≤ ∑ s, g s w := by
    intro w
    have hu : ∀ s : U, execute (O s) A (fun _ => b) w.1 w.2 =
        A.output ((fun x => A.update x (a s (A.query x).2))^[b] (A.initial w.1)) := by
      intro s
      have hw : w.2 = fun _ => () := Subsingleton.elim _ _
      rw [hw]
      exact execute_iterate (a s) A b w.1
    simp only [g, hu]
    exact average_gap M direction (fun x => (A.query x).2) A.update A.output (A.initial w.1)
      (direction_unit hm0) hμ hμL hδ.le hδ1 hP le_rfl (by omega)
      (direction_tail hm0 hδ) hs he (by rw [div_mul_cancel₀ _ hR.ne']; ring)
  obtain ⟨s, hbad⟩ := finite_failure P g he hl
  refine ⟨F M (v s), O s, ?_, hbad⟩
  refine ⟨monotone M (v s) (hv s) hμ hL.le, F_lip M (v s) (hv s) hL.le,
    ⟨encode M (v s) M.x, (root M (v s) (hv s)).1, (root M (v s) (hv s)).2.le⟩,
    G M (v s) δ, ?_, ?_, fun _ _ _ _ => rfl⟩
  · exact relative M (v s) (hv s) hL.le (ha.trans ha1).le hδ.le
      (hβ.trans ha.le) hbudget
  · exact G_lip M (v s) (hv s) hL.le (ha.trans ha1).le hδ.le hδ1

end LongTails.Proofs.RelativeParallelExecution
