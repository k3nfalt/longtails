import LongTails.Proofs.PowerMarginPanelShift
import LongTails.Proofs.PowerMarginPanelTurn
import LongTails.Proofs.PowerMarginPanelSum

open MeasureTheory ProbabilityTheory Real Finset

namespace LongTails.Proofs.PowerMarginPanel

open PowerMarginPrefix PowerMarginErosion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

structure Experiment (E : Type) [MeasurableSpace E] (n : ℕ) where
  law : E → Trial n
  safe : ∀ G, balanced (law G)
  obs : ∀ i t o, Measurable (fun G => (law G).p i t o)

namespace Experiment

variable (T : Experiment E n)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma mass (t : Tape n) : Light (fun G => (T.law G).mass n t) := by
  refine ⟨?_,fun G => (T.law G).pos _ _,1,fun G => ?_⟩
  · simp only [Trial.mass,Fin.isLt,ite_true]
    exact Finset.measurable_fun_prod _ (fun _ _ => T.obs _ _ _)
  exact (single_le_sum (fun a _ => (T.law G).pos n a) (mem_univ t)).trans_eq
    ((T.law G).total n le_rfl)

noncomputable def diff (G : E) (s : ℝ) (i : Fin n) (t : Tape n) (W : E) :=
  8*((T.law G).p i t true-(T.law (G-s • W)).p i t true)^2

omit [FiniteDimensional ℝ E] in
lemma diff_light (G : E) (s : ℝ) (i : Fin n) (t : Tape n) :
    Light (T.diff G s i t) := by
  have hm : Measurable (fun W => (T.law (G-s • W)).p i t true) :=
    (T.obs i t true).comp (by fun_prop)
  unfold diff
  refine ⟨by fun_prop,fun _ => by positivity,8,fun W => ?_⟩
  apply le_trans _ (le_of_eq (mul_one (8:ℝ)))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sq_le_one_iff_abs_le_one,abs_le]
  constructor <;> linarith [(T.law G).sum i t,(T.law (G-s • W)).sum i t,
    T.safe G i t true,T.safe G i t false,T.safe (G-s • W) i t true,T.safe (G-s • W) i t false]

def Cost (s b : ℝ) := ∀ G i t, (∫ W, T.diff G s i t W ∂stdGaussian E) ≤ b

noncomputable def stage (s : ℝ) (G : E) (i : Fin n) (W : E) :=
  ∑ t, (T.law G).mass i t * T.diff G s i t W

omit [FiniteDimensional ℝ E] in
lemma stage_light (s : ℝ) (G : E) (i : Fin n) : Light (T.stage s G i) :=
  light_sum fun t => light_scale ((T.law G).pos i t) (T.diff_light G s i t)

lemma total_cost {s b : ℝ} (h : T.Cost s b) (G : E) :
    (∫ W, ∑ i, T.stage s G i W ∂stdGaussian E) ≤ n*b := by
  rw [integral_finsetSum _ fun i _ => (T.stage_light s G i).integrable]
  refine le_trans (b:=∑ _ : Fin n, b) (sum_le_sum fun i _ => ?_) (by simp)
  unfold stage
  rw [integral_finsetSum _ fun t _ => (T.diff_light G s i t).integrable.const_mul _]
  simp_rw [integral_const_mul]
  exact (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h G i t)
    ((T.law G).pos i t)).trans_eq (by rw [←sum_mul,(T.law G).total _ i.isLt.le,one_mul])

end Experiment

end LongTails.Proofs.PowerMarginPanel
