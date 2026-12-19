import LongTails.Algorithms.CompressedSgd
import LongTails.Proofs.SgdExecution
import LongTails.Proofs.SgdConvex
import LongTails.Setups.CompressedSgd
import LongTails.Setups.StochasticSmoothAndConvex
import Mathlib.Probability.ProductMeasure

open MeasureTheory

namespace OracleTemplate.CompressedSgd

open LongTails.Setups.StochasticSmoothAndConvex (IsStochasticGradient)
open OracleTemplate.StochasticGradient

variable {E : Type*} {Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω]

lemma isStochasticGradient {f : E → ℝ} {bits : E → Ω → Bool} {decode : E → Bool → E}
    {p : Measure Ω} [IsProbabilityMeasure p] {σ R : ℝ}
    (hbits : Measurable (Function.uncurry bits))
    (hdec : Measurable (Function.uncurry decode))
    (hunb : ∀ x, ∫ ω, decode x (bits x ω) ∂p = gradient f x)
    (hvar : ∀ x, ∫ ω, ‖decode x (bits x ω) - gradient f x‖ ^ 2 ∂p ≤ σ ^ 2)
    (hbound : ∀ x b, ‖decode x b‖ ≤ R) :
    IsStochasticGradient E Ω p f (fun x ω => decode x (bits x ω)) σ := by
  have hg : Measurable (fun z : E × Ω => decode z.1 (bits z.1 z.2)) :=
    hdec.comp (measurable_fst.prodMk (hbits.comp (measurable_fst.prodMk measurable_snd)))
  refine ⟨hg, ?_, hunb, ?_, hvar⟩
  · intro x
    have hgx : Measurable (fun ω => decode x (bits x ω)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hgx.aestronglyMeasurable R
      (ae_of_all _ fun ω => hbound x (bits x ω))
  · intro x
    have hgx : Measurable (fun ω => decode x (bits x ω)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    have hsq : Measurable (fun ω => ‖decode x (bits x ω) - gradient f x‖ ^ 2) :=
      (hgx.sub measurable_const).norm.pow_const 2
    refine Integrable.of_bound hsq.aestronglyMeasurable
      ((R + ‖gradient f x‖) ^ 2) (ae_of_all _ fun ω => ?_)
    have h1 : ‖decode x (bits x ω)‖ ≤ R := hbound x _
    have h2 : ‖decode x (bits x ω) - gradient f x‖ ≤ R + ‖gradient f x‖ :=
      (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] in
private lemma advance_compressed (bits : E → Ω → Bool) (decode : E → Bool → E)
    (η : ℝ) (x0 : E) (ξ : ℕ → Ω) (K call count : ℕ) (x sum : E) :
    advance (fun k state => (compressedSgd decode η x0).update state
        (bits ((compressedSgd decode η x0).query state).2 (ξ k)))
      K call (count, x, sum) =
      (count + K, (run (fun x ω => decode x (bits x ω)) η K x
          (fun i => ξ (call + i))).1,
        sum + (run (fun x ω => decode x (bits x ω)) η K x (fun i => ξ (call + i))).2) := by
  dsimp only [compressedSgd]
  induction K generalizing call count x sum with
  | zero => simp [advance, run]
  | succ K ih =>
    rw [advance]
    change advance _ K (call + 1)
      (count + 1, x - η • decode x (bits x (ξ call)), sum + x) = _
    simpa [run, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, add_assoc] using
      ih (call + 1) (count + 1) (x - η • decode x (bits x (ξ call))) (sum + x)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma execute_compressedSgd (p : ProbabilityMeasure Ω)
    (bits : E → Ω → Bool) (decode : E → Bool → E) (η : ℝ) (x0 : E)
    (K : ℕ) (hK : 0 < K) (ξ : ℕ → Ω) :
    execute { Seed := fun _ => Ω
              law := ⟨Measure.infinitePi (fun _ : ℕ => (p : Measure Ω)), inferInstance⟩
              answer := fun _ (_, x) seed => bits x seed }
      (compressedSgd decode η x0) (fun _ => K) () ξ =
      (K : ℝ)⁻¹ • (run (fun x ω => decode x (bits x ω)) η K x0 (fun i => ξ i)).2 := by
  erw [execute_advance]
  change (compressedSgd decode η x0).output
      (advance (fun k state => (compressedSgd decode η x0).update state
        (bits ((compressedSgd decode η x0).query state).2 (ξ k))) K 0 (0, x0, 0)) = _
  erw [advance_compressed]
  simp [compressedSgd, hK.ne']

noncomputable abbrev witnessParams : LongTails.Setups.CompressedSgd.Params where
  E := ℝ
  Ω := Unit
  L := 1
  R := 0
  σ := 0
  ε := 1
  x0 := 0
  decode := fun _ _ => 0

noncomputable def witnessOracle : Oracle ℝ Bool where
  Seed := fun _ => Unit
  law := ⟨Measure.infinitePi (fun _ : ℕ => (Measure.dirac () : Measure Unit)),
    inferInstance⟩
  answer := fun _ _ _ => true

lemma witness_valid : LongTails.Setups.CompressedSgd.spec.valid witnessParams := by
  dsimp [LongTails.Setups.CompressedSgd.spec, witnessParams]
  norm_num

lemma witness_admissible :
    LongTails.Setups.CompressedSgd.spec.admissible witnessParams
      (fun _ : ℝ => 0) witnessOracle := by
  refine ⟨fun _ _ => true, (⟨Measure.dirac (), inferInstance⟩ : ProbabilityMeasure Unit), rfl,
    measurable_const, measurable_const, convexOn_const 0 convex_univ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa [gradient_fun_const] using hasGradientAt_const (c := (0 : ℝ)) (x := x)
  · intro x y
    simp [gradient_fun_const]
  · exact ⟨0, isMinOn_const, by simp [witnessParams]⟩
  · intro x
    simp [witnessParams, gradient_fun_const]
  · intro x
    simp [witnessParams, gradient_fun_const]
  · intro x b
    simp [witnessParams]

end OracleTemplate.CompressedSgd
