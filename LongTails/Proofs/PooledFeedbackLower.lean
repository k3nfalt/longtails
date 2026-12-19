import LongTails.Proofs.PooledFeedbackCounting
import LongTails.Proofs.PooledFeedbackScale
import LongTails.Setups.ThresholdErrorFeedback

open OracleTemplate MeasureTheory
open LongTails.Setups.PooledErrorFeedback
open LongTails.Setups.ThresholdErrorFeedback (buffer)

namespace LongTails.Proofs.PooledFeedback

open FiniteSumNondualLowerAveraging FiniteSumNondualLowerComponents

lemma threshold_admissible (p : Params) (hp : valid p) (f : Point p → ℝ)
    (o : Oracle (Point p) (Point p))
    (ho : LongTails.Setups.ThresholdErrorFeedback.spec.admissible p f o) :
    spec.admissible p f o :=
  ⟨ho.1, buffer p.D (gradient f), rfl, buffer_energy hp.2.2.1 _, ho.2⟩

lemma hard (p : Params) (hp : valid p) {k m b : ℕ}
    (hk : k+1 = ⌊Real.sqrt (p.L * p.R ^ 2 / p.ε) / 128⌋₊)
    (hm : m = 1 + ⌊p.D * p.R / (64 * p.ε * Real.sqrt (k+1 : ℕ))⌋₊)
    (hsize : 2 ^ 20 * ((k+1)*m + 1) * (k+1) ^ 5 ≤ p.d) (hb : b < (k+1)*m)
    (A : Algorithm (Point p) (Point p) (Point p)) :
    ∃ (f : Point p → ℝ) (o : Oracle (Point p) (Point p)),
      LongTails.Setups.ThresholdErrorFeedback.spec.admissible p f o ∧
      ¬ LongTails.Setups.ThresholdErrorFeedback.spec.successful p f
        (fun ω => execute o A (fun _ => b) ω.1 ω.2)
        ⟨(A.law : Measure _).prod (o.law : Measure _), inferInstance⟩ := by
  obtain ⟨a,hL,hR,he,hd⟩ := choose_shape p hp hk hm
  obtain ⟨hkd,hcount⟩ := count_bound a hb hsize
  let Q := fun s => (A.query s).2
  let init := fun ω : A.Seed × (ℕ → Unit) => A.initial ω.1
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure _).prod (Measure.dirac (fun _ => ())), inferInstance⟩
  obtain ⟨w,hw⟩ := a.obstruction p.D Q A.update A.output init P p.ε he hb hd hkd hcount
  let π := coordinateEmbedding w
  let g := a.field π (k+1)
  let o := device g (buffer p.D g)
  refine ⟨a.obj π, o, ⟨⟨a.convex π,?_,?_,hiddenPoint π a.a,a.minimum π,?_⟩,?_⟩,?_⟩
  · intro x
    rw [a.gradient_eq]
    exact (a.model π _).gradient x
  · intro x y
    rw [a.gradient_eq, ← hL]
    exact (a.model π _).lip x y
  · rw [a.hidden_norm, ← hR]
    linarith [a.hR]
  · erw [a.gradient_eq π]
    rfl
  · rintro ⟨u,hmin,hi,hu⟩
    have hu' : a.obj π u = -(a.c * a.a) :=
      (le_antisymm (hmin (Set.mem_univ (hiddenPoint π a.a)))
        (a.minimum π (Set.mem_univ u))).trans (a.obj_min π)
    have hfun : (fun ω : A.Seed × (ℕ → Unit) =>
        a.obj π (execute o A (fun _ => b) ω.1 ω.2) - a.obj π u) =
        fun ω => a.loss p.D Q A.update (init ω) A.output b w := by
      funext ω
      rw [hu', sub_neg_eq_add]
      exact congrArg (fun x => a.obj π x + a.c * a.a) (threshold_run p.D g A ω.1 b ω.2)
    apply hw
    dsimp only
    rw [← hfun]
    exact ⟨hi,hu⟩

end LongTails.Proofs.PooledFeedback
