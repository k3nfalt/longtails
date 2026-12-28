import LongTails.Proofs.StrongGrowthProcess
import LongTails.Proofs.StrongGrowthPool
import LongTails.Proofs.StrongGrowthDrift

open MeasureTheory

noncomputable section

namespace LongTails.Proofs.StrongGrowthConcentration

open LongTails.Algorithms.StrongGrowthConfidence
open StrongGrowthProcess StrongGrowthExecution StrongGrowthPool StrongGrowthDrift
open StrongGrowthDescent HighProbabilityAdapted

lemma many {X I : Type} [MeasurableSpace X] {μ : Measure X}
    (s : Schedule) {w : ℝ} (hw : 1 ≤ w) (F : Finset I) (hc : F.card ≤ s.rounds + 1)
    (A : I → Set X) (h : ∀ i, μ.real (A i) ≤ Real.exp (-(64 * s.n * w))) :
    μ.real (⋃ i ∈ F, A i) ≤ Real.exp (-(s.n * w)) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (s := F) (fun i _ => h i)).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  have h₁ : (F.card : ℝ) ≤ Real.exp (4 * s.n) := by
    unfold Schedule.rounds Schedule.size at hc
    have ha : (F.card : ℝ) ≤ 2 * (s.n * (s.n : ℝ)) + 1 := by exact_mod_cast hc
    rw [show 4 * (s.n : ℝ) = 2 * s.n + 2 * s.n by ring, Real.exp_add]
    apply le_trans _ (mul_self_le_mul_self (by positivity) (Real.add_one_le_exp (2 * s.n)))
    nlinarith
  apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {Ω : Type} [MeasurableSpace Ω]

lemma tails (s : Schedule) (hε : 0 < s.ε) {w : ℝ} (hw : 1 ≤ w)
    {g : E → Ω → E} (hg : Measurable (Function.uncurry g)) (x : E)
    {G : E → E} (hG : Measurable G) {p : Measure (Fin s.train → Ω)} [IsProbabilityMeasure p]
    (hp : ∀ y, p.real (errors s G g y) ≤ Real.exp (-(2 ^ 20 * w))) :
    let A := fun y => (errors s G g y).indicator (fun _ => (1 : ℝ))
    let H := fun y => centered (errors s G g y) (weight s.n s.ε (G y))
    let P := Measure.infinitePi fun _ : ℕ => p
    P.real ({z | limit s w ≤ ∑ t ∈ Finset.range s.rounds, A (point s g x z t) (z t)} ∪
      ⋃ j ∈ Finset.range (s.rounds + 1), {z | (s.n : ℝ) / 4096 ≤
        ∑ t ∈ Finset.range j, H (point s g x z t) (z t)}) ≤ 2 * Real.exp (-(s.n * w)) := by
  intro A H P
  have hw0 : 0 < w := by linarith
  have ha : Measurable (Function.uncurry A) :=
    measurable_const.indicator (errors_meas s hg hG)
  have hh : Measurable (Function.uncurry H) :=
    ((((hG.comp measurable_fst).norm.div_const s.ε).div_const (s.n : ℝ)).min
      measurable_const).mul (ha.sub_const _)
  have hm (y : E) : MeasurableSet (errors s G g y) :=
    measurable_prodMk_left (errors_meas s hg hG)
  have h₁ (y : E) := count_mgf (hm y) hw (hp y)
  have h₂ (y : E) := drift_mgf (hm y)
    (show 0 ≤ weight s.n s.ε (G y) by unfold weight; positivity) (min_le_right _ _) hw (hp y)
  rw [two_mul]
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · apply (adapted_tail (step_meas s hg) x ha (by positivity) (fun y => (h₁ y).1)
      (fun y => (h₁ y).2) s.rounds (limit s w)).trans
    rw [Real.exp_le_exp, Schedule.rounds]
    push_cast
    have h₃ : (s.size : ℝ) * Real.exp (-(8 * w)) ≤ limit s w :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : -(8*w) ≤ -w))
        (Nat.cast_nonneg _)).trans (le_max_right _ _)
    have h₄ : (s.n : ℝ) ≤ limit s w := le_max_left _ _
    nlinarith [mul_le_mul_of_nonneg_right h₄ hw0.le]
  · apply many s hw _ (by simp)
    intro i
    apply (adapted_tail (step_meas s hg) x hh (by positivity) (fun y => (h₂ y).1)
      (fun y => (h₂ y).2) i (s.n / 4096)).trans
    rw [Real.exp_le_exp]
    linarith

end LongTails.Proofs.StrongGrowthConcentration
