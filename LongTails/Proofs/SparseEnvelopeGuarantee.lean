import LongTails.Proofs.SparseEnvelopeConvergence
import LongTails.Proofs.SparseEnvelopeTuning

namespace LongTails.Proofs.SparseEnvelope

open OracleTemplate RecursiveEnvelopeGeometry RecursiveEnvelopeExecution
open LongTails.Algorithms.SparseEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma execute_accuracy {L R ε α : ℝ} {f : E → ℝ} {g : E → E}
    (hm : Model L f g) (hε : 0 < ε) (ha : 0 ≤ α) (ha1 : α ≤ 1 / 64)
    {u x0 : E} (hmin : ∀ x, f u ≤ f x) (hdist : ‖x0 - u‖ ≤ R)
    (O : Oracle E E) (herr : ∀ j x seed, ‖O.answer j (0, x) seed - g x‖ ≤ α * ‖g x‖)
    (seed : Unit) (ξ : (n : ℕ) → O.Seed n) :
    let T := max 2 (L * R ^ 2 / ε)
    let a := max (2048 * α ^ 2) T⁻¹
    let d := ⌈Real.log T / (-2 * Real.log a)⌉₊
    let k := 16 * T ^ (1 / (2 * (d : ℝ)))
    let B := ⌈16 * k * Real.log k⌉₊
    f (execute O (sparseEnvelopeOutput L (k ^ 2 / 256) k⁻¹ B d x0)
      (fun _ => 2 * (4 * B) ^ d) seed ξ) - f u ≤ ε := by
  intro T a d k B
  have hT : 1 < T := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  have hT0 : 0 < T := by linarith
  have hap : 0 < a := lt_of_lt_of_le (inv_pos.mpr hT0) (le_max_right _ _)
  have has : a < 1 := max_lt (by nlinarith) (inv_lt_one_of_one_lt₀ hT)
  obtain ⟨hk, hak, hscale⟩ := depth_choice hT hap has
  change 16 ≤ k at hk
  change a * k ≤ 16 at hak
  change (k ^ 2 / 256) ^ d = T at hscale
  have hk0 : 0 < k := by linarith
  have hat : 128 * α ^ 2 ≤ k⁻¹ := by
    rw [← one_div, le_div_iff₀ hk0]
    have h := mul_le_mul_of_nonneg_right (show 2048 * α ^ 2 ≤ a from le_max_left _ _) hk0.le
    nlinarith
  have hB : 1 ≤ B := by
    apply Nat.ceil_pos.mpr
    have : 0 < Real.log k := Real.log_pos (by linarith)
    positivity
  let q := k ^ 2 / 256
  let A := sparseEnvelopeOutput L q k⁻¹ B d x0
  let reply := fun n x => executeAnswerAt O A seed ξ n (0, x)
  have he : ∀ n x, ‖reply n x - g x‖ ≤ α * ‖g x‖ := fun n x => herr _ x (ξ _)
  obtain ⟨F, G, hF, hgap, _, hr⟩ :=
    level_guarantee hm hmin (tune_k hk) (by linarith) hat reply he d
  have hex := execute_plan_indexed
    (⟨MeasureTheory.Measure.dirac (), inferInstance⟩ : MeasureTheory.ProbabilityMeasure Unit)
    x0 x0 (fun _ => recoveryPlan L q k⁻¹ B d x0) O seed ξ (recovery_cost hB d)
  have hR : scale L q d * R ^ 2 ≤ ε := by
    unfold scale q
    rw [hscale, div_mul_eq_mul_div, div_le_iff₀ hT0, mul_comm ε]
    exact (div_le_iff₀ hε).mp (le_max_right _ _)
  have hD := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) hF.pos.le
  refine (congrArg (fun z => f z - f u) hex).le.trans ?_
  change f (evalAt reply (recoveryPlan L q k⁻¹ B d x0) 0) - f u ≤ ε
  change scale L (k ^ 2 / 256) d * R ^ 2 ≤ ε at hR
  linarith only [hr x0 0, hgap x0, hR, hD, hε]

end LongTails.Proofs.SparseEnvelope
