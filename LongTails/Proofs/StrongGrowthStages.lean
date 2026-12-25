import LongTails.Proofs.StrongGrowthStream
import LongTails.Proofs.StrongGrowthConcentration

open MeasureTheory

noncomputable section

namespace LongTails.Proofs.StrongGrowthStages

open LongTails.Algorithms.StrongGrowthConfidence
open StrongGrowthExecution StrongGrowthProcess StrongGrowthPool StrongGrowthDescent
open StrongGrowthSections StrongGrowthConcentration StrongGrowthStream StrongGrowthSelection

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {Ω : Type} [MeasurableSpace Ω]

lemma train (s : Schedule) (hn : 2 ≤ s.n) (hε : 0 < s.ε) {w : ℝ} (hw : 1 ≤ w)
    {g : E → Ω → E} (hg : Measurable (Function.uncurry g)) (x : E)
    {L Δ fstar : ℝ} (hL : 0 < L) (hη : s.η = s.ε / (128 * L))
    (hsize : 4096 ^ 2 * L * Δ ≤ (s.n : ℝ) ^ 2 * s.ε ^ 2)
    {f : E → ℝ} (hf : ∀ y, HasGradientAt f (gradient f y) y)
    (hlip : ∀ y z, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hlow : ∀ y, fstar ≤ f y) (hgap : f x - fstar ≤ Δ)
    {p : Measure (Fin s.train → Ω)} [IsProbabilityMeasure p]
    (hp : ∀ y, p.real (errors s (gradient f) g y) ≤ Real.exp (-(2 ^ 20 * w))) :
    ((Measure.infinitePi fun _ : ℕ => p).prod (s.law : Measure s.Seed)).real
      {u | pool s g x u.1 u.2 ∈ miss s (gradient f)} ≤
        2 * Real.exp (-(s.n * w)) + Real.exp (-(s.n * w)) := by
  have hm := HighProbabilityUpperAssembly.gradient_measurable hL.le hlip
  have hd := (miss_meas s hm).preimage ((pool_meas s hg x).comp measurable_swap)
  apply combine hd (tails s hε hw hg x hm hp) (Real.exp_pos _).le
  intro z hz
  obtain ⟨h₁, h₂⟩ := not_or.mp hz
  apply pool_failure hn hε hw g x z (gradient f)
  · apply path_sum hL hε s.hn hsize hf hlip hlow (point s g x z) (value s g x z) hgap
    · intro t
      rw [← hη]
      rfl
    intro j hj
    simp only [Set.mem_iUnion, not_exists] at h₂
    have h := h₂ j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    simp only [Set.mem_ofPred_eq, StrongGrowthDrift.centered, Set.indicator, errors,
      bad, not_le] at h
    exact h.le
  · simp only [Set.mem_ofPred_eq, Set.indicator, errors, bad, not_le] at h₁
    exact h₁

omit [CompleteSpace E] in
lemma validate (s : Schedule) (hε : 0 < s.ε) {w : ℝ} (hw : 1 ≤ w)
    {g : E → Ω → E} (hg : Measurable (Function.uncurry g))
    {G : E → E} {p : Measure (Fin s.test → Ω)} [IsProbabilityMeasure p]
    (hp : ∀ y, p.real {v | (‖G y‖ + s.ε / 64) / 16 <
      ‖estimate s.ε (s.n * s.k) s.b (fun j => g y (v j)) - G y‖} ≤
        Real.exp (-(64 * s.n * w))) (y : Fin s.width → E) (hy : y ∉ miss s G) :
    (Measure.infinitePi fun _ : ℕ => p).real
      {v | ¬ ‖G (exam s g y v)‖ ≤ s.ε} ≤ Real.exp (-(s.n * w)) := by
  let A := fun i : Fin s.width => {v : Fin s.test → Ω | (‖G (y i)‖ + s.ε / 64) / 16 <
      ‖estimate s.ε (s.n * s.k) s.b (fun j => g (y i) (v j)) - G (y i)‖}
  have hA (i : Fin s.width) : MeasurableSet (A i) := by
    refine measurableSet_lt measurable_const (Measurable.norm (Measurable.sub_const ?_ _))
    exact (StrongGrowthEstimate.measurable_estimate s.ε (s.n * s.k) s.b).comp
      (Measurable.of_eval fun j => (hg.comp measurable_prodMk_left).comp (measurable_pi_apply j))
  apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (many s hw Finset.univ ?_
    (fun i : Fin s.width => (fun v : Exam s Ω => v i.val) ⁻¹' A i) ?_)
  · intro v hv
    by_contra h
    apply hv
    apply check_output s hε y _ G (not_not.mp hy)
    intro i
    exact le_of_not_gt fun hi => h (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
      ⟨Finset.mem_univ i, hi⟩⟩)
  · rw [Finset.card_univ, Fintype.card_fin, Schedule.width, Schedule.rounds, Schedule.size]
    nlinarith [s.hn]
  · intro i
    have hh := measurePreserving_eval_infinitePi (fun _ : ℕ => p) i.val
    erw [measureReal_def, hh.measure_preimage (hA i).nullMeasurableSet]
    exact hp (y i)

end LongTails.Proofs.StrongGrowthStages
