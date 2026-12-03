import LongTails.Setups.SeparableLogisticLossGDPublicData

open OracleTemplate
open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGDPublicData

namespace LongTails.Algorithms.SeparableLogisticPublicCertificate

structure Quadratic (E : Type*) where
  offset : ℝ
  linear : E
  curvature : ℝ

noncomputable def Quadratic.value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : Quadratic E) (w : E) : ℝ :=
  q.offset + ⟪q.linear, w⟫ - q.curvature * ‖w‖ ^ 2

noncomputable def rowBound (p : Params) : ℝ := (∑ i, ‖signed p i‖) / (p.n : ℝ)

noncomputable def next (p : Params) (η : ℝ) (w : Point p) : Point p := w - η • gradient p w

noncomputable def domain (p : Params) (k : ℕ) (b : ℝ) : Set (Point p) :=
  Metric.closedBall 0 (1 + k * b * rowBound p)

def LocalTest (p : Params) (k : ℕ) (a b : ℝ) (q : ℕ → Quadratic (Point p)) : Prop :=
  0 < a ∧ a < b ∧ 0 < (q 0).value 0 ∧
  (∀ j ≤ k, 0 ≤ (q j).curvature ∧
    ∀ w ∈ domain p k b, loss p w ≤ p.ε → (q j).value w < 0) ∧
  ∀ j < k, ∀ w ∈ domain p k b,
    (q j).value w < (q (j + 1)).value (next p a w) ∧
    (q j).value w < (q (j + 1)).value (next p b w)

def excluded (p : Params) (k : ℕ) : Set ℝ :=
  ⋃ (a : ℚ) (b : ℚ) (_ : ∃ q, LocalTest p k a b q), Set.Ioo (a : ℝ) b

def covered (p : Params) (k : ℕ) (m : ℕ+) : Prop :=
  Set.Icc (m : ℝ)⁻¹ (m : ℝ) ⊆ excluded p k

noncomputable def count (p : Params) : ℕ := sInf {k | ∃ m, ¬ covered p k m}

noncomputable def window (p : Params) : ℕ :=
  sInf {m : ℕ | ∃ hm : 0 < m, ¬ covered p (count p) ⟨m, hm⟩}

noncomputable def rate (p : Params) : ℝ :=
  sInf (Set.Icc (window p : ℝ)⁻¹ (window p : ℝ) \ excluded p (count p))

noncomputable def algorithm (p : Params) := gd p (rate p)

end LongTails.Algorithms.SeparableLogisticPublicCertificate
