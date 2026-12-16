import LongTails.Algorithms.OnlineLongTermConstraint
import LongTails.Proofs.Execution
import LongTails.Proofs.FrankWolfeDescent
import Mathlib.Data.List.GetD
import Mathlib.Probability.ProductMeasure

namespace OracleTemplate.OnlineLongTermConstraint

open MeasureTheory
open LongTails.Setups.OnlineLongTermConstraint
open scoped RealInnerProductSpace

lemma trace_queries (p : Public)
    (O : Oracle p.K (EuclideanSpace ℝ (Fin p.d) × EuclideanSpace ℝ (Fin p.d) × ℝ))
    (seed : (algorithm p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    ((executeWithTrace O (algorithm p) (fun _ => p.T) seed ξ).2.map
        fun e => (e.1.2 : EuclideanSpace ℝ (Fin p.d))) =
      List.replicate p.T (p.x0 : EuclideanSpace ℝ (Fin p.d)) := by
  rw [executeWithTrace_indexed]
  let step := fun sc : (algorithm p).State ×
      List ((Fin 1 × p.K) × (EuclideanSpace ℝ (Fin p.d) × EuclideanSpace ℝ (Fin p.d) × ℝ)) =>
    let query := (algorithm p).query sc.1
    let reply := O.answer sc.2 query (ξ sc.2.length)
    ((algorithm p).update sc.1 reply, sc.2 ++ [(query, reply)])
  change ((step^[p.T] ((algorithm p).initial seed, [])).2.map
      fun e => (e.1.2 : EuclideanSpace ℝ (Fin p.d))) =
    List.replicate p.T (p.x0 : EuclideanSpace ℝ (Fin p.d))
  have hrep : ∀ t : ℕ,
      List.replicate t (p.x0 : EuclideanSpace ℝ (Fin p.d)) ++
          [(p.x0 : EuclideanSpace ℝ (Fin p.d))] =
        List.replicate (t + 1) (p.x0 : EuclideanSpace ℝ (Fin p.d)) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [List.replicate_succ, List.cons_append, ih]
        exact (List.replicate_succ).symm
  have h : ∀ t, ((step^[t] ((algorithm p).initial seed, [])).2.map
      fun e => (e.1.2 : EuclideanSpace ℝ (Fin p.d))) =
        List.replicate t (p.x0 : EuclideanSpace ℝ (Fin p.d)) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [Function.iterate_succ_apply', List.map_append, ih]
        simpa [algorithm] using hrep t
  exact h p.T

lemma loss_gap (p : Public) (hp : spec.valid p.toParams p.T)
    (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (hl : ∀ t, ConvexOn ℝ p.K (losses t) ∧
      ∀ x ∈ p.K, HasGradientAt (losses t) (gradient (losses t) x) x ∧
        ‖gradient (losses t) x‖ ≤ p.G)
    (t : ℕ) (u : p.K) :
    losses t (p.x0 : EuclideanSpace ℝ (Fin p.d)) -
      losses t (u : EuclideanSpace ℝ (Fin p.d)) ≤ p.G * p.D := by
  have hx0 : (p.x0 : EuclideanSpace ℝ (Fin p.d)) ∈ p.K := (p.x0).property
  have hu : (u : EuclideanSpace ℝ (Fin p.d)) ∈ p.K := u.property
  have hg := (hl t).2 p.x0 hx0
  have hs := FrankWolfe.convex_support_on (hl t).1 hx0 hu hg.1
  have hdiam := hp.2.2.2.2.2.2.2 p.x0 hx0 u hu
  have hinner : ⟪gradient (losses t) (p.x0 : EuclideanSpace ℝ (Fin p.d)),
      (p.x0 : EuclideanSpace ℝ (Fin p.d)) - u⟫ ≤ p.G * p.D := by
    calc
      ⟪gradient (losses t) (p.x0 : EuclideanSpace ℝ (Fin p.d)),
          (p.x0 : EuclideanSpace ℝ (Fin p.d)) - u⟫ ≤
          ‖gradient (losses t) (p.x0 : EuclideanSpace ℝ (Fin p.d))‖ *
            ‖(p.x0 : EuclideanSpace ℝ (Fin p.d)) - u‖ := real_inner_le_norm _ _
      _ ≤ p.G * p.D :=
        mul_le_mul hg.2 hdiam (norm_nonneg _) hp.2.2.2.2.1.le
  have hgap : losses t (p.x0 : EuclideanSpace ℝ (Fin p.d)) -
      losses t (u : EuclideanSpace ℝ (Fin p.d)) ≤
      ⟪gradient (losses t) (p.x0 : EuclideanSpace ℝ (Fin p.d)),
        (p.x0 : EuclideanSpace ℝ (Fin p.d)) - u⟫ := by
    have hneg : ⟪gradient (losses t) (p.x0 : EuclideanSpace ℝ (Fin p.d)),
        u - (p.x0 : EuclideanSpace ℝ (Fin p.d))⟫ =
        -⟪gradient (losses t) (p.x0 : EuclideanSpace ℝ (Fin p.d)),
          (p.x0 : EuclideanSpace ℝ (Fin p.d)) - u⟫ := by
      rw [inner_sub_right, inner_sub_right]
      ring
    rw [hneg] at hs
    linarith
  exact hgap.trans hinner

lemma constraint_gap (p : Public) (hp : spec.valid p.toParams p.T)
    (constraints : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (hl : ∀ t, ConvexOn ℝ p.K (constraints t) ∧
      ∀ x ∈ p.K, HasGradientAt (constraints t) (gradient (constraints t) x) x ∧
        ‖gradient (constraints t) x‖ ≤ p.H)
    (xfeas : p.K) (hxfeas : (xfeas : EuclideanSpace ℝ (Fin p.d)) ∈ p.K)
    (hc : ∀ t, constraints t (xfeas : EuclideanSpace ℝ (Fin p.d)) ≤ -p.c) (t : ℕ) :
    max (constraints t (p.x0 : EuclideanSpace ℝ (Fin p.d))) 0 ≤ p.H * p.D := by
  have hx0 : (p.x0 : EuclideanSpace ℝ (Fin p.d)) ∈ p.K := (p.x0).property
  have hg := (hl t).2 p.x0 hx0
  have hs := FrankWolfe.convex_support_on (hl t).1 hx0 hxfeas hg.1
  have hdiam := hp.2.2.2.2.2.2.2 p.x0 hx0 xfeas hxfeas
  have hinner : ⟪gradient (constraints t) (p.x0 : EuclideanSpace ℝ (Fin p.d)),
      (p.x0 : EuclideanSpace ℝ (Fin p.d)) - xfeas⟫ ≤ p.H * p.D := by
    calc
      ⟪gradient (constraints t) (p.x0 : EuclideanSpace ℝ (Fin p.d)),
          (p.x0 : EuclideanSpace ℝ (Fin p.d)) - xfeas⟫ ≤
          ‖gradient (constraints t) (p.x0 : EuclideanSpace ℝ (Fin p.d))‖ *
            ‖(p.x0 : EuclideanSpace ℝ (Fin p.d)) - xfeas‖ := real_inner_le_norm _ _
      _ ≤ p.H * p.D :=
        mul_le_mul hg.2 hdiam (norm_nonneg _) hp.2.2.2.2.2.1.le
  have hbound : constraints t (p.x0 : EuclideanSpace ℝ (Fin p.d)) ≤ p.H * p.D := by
    have hneg : ⟪gradient (constraints t) (p.x0 : EuclideanSpace ℝ (Fin p.d)),
        xfeas - (p.x0 : EuclideanSpace ℝ (Fin p.d))⟫ =
        -⟪gradient (constraints t) (p.x0 : EuclideanSpace ℝ (Fin p.d)),
          (p.x0 : EuclideanSpace ℝ (Fin p.d)) - xfeas⟫ := by
      rw [inner_sub_right, inner_sub_right]
      ring
    rw [hneg] at hs
    have hfeas := hc t
    have hcpos : 0 < p.c := hp.2.2.2.2.2.2.1
    linarith
  exact max_le hbound (mul_nonneg hp.2.2.2.2.2.1.le hp.2.2.2.1.le)

lemma execution_success (p : Public) (hp : spec.valid p.toParams p.T)
    (I : (ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ) ×
      (ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ))
    (O : Oracle p.K (EuclideanSpace ℝ (Fin p.d) × EuclideanSpace ℝ (Fin p.d) × ℝ))
    (ho : spec.admissible p.toParams p.T I O)
    (seed : (algorithm p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    let trace := (executeWithTrace O (algorithm p) (fun _ => p.T) seed ξ).2
    let xs := trace.map fun e => e.1.2
    ∀ u ∈ p.K,
      (∑ t ∈ Finset.range p.T, I.1 t (xs.getD t p.x0)) -
          ∑ t ∈ Finset.range p.T, I.1 t u ≤
            (p.D * p.G + p.D * p.H) * p.T ∧
        (∑ t ∈ Finset.range p.T, max (I.2 t (xs.getD t p.x0)) 0) ≤
          (p.D * p.G + p.D * p.H) * p.T := by
  dsimp only
  rw [trace_queries p O seed ξ]
  intro u hu
  have hT : 0 ≤ (p.T : ℝ) := by exact_mod_cast Nat.zero_le p.T
  have hD : 0 ≤ p.D := hp.2.2.2.1.le
  have hG : 0 ≤ p.G := hp.2.2.2.2.1.le
  have hH : 0 ≤ p.H := hp.2.2.2.2.2.1.le
  have hget : ∀ t ∈ Finset.range p.T,
      (List.replicate p.T (p.x0 : EuclideanSpace ℝ (Fin p.d))).getD t
          (p.x0 : EuclideanSpace ℝ (Fin p.d)) =
        (p.x0 : EuclideanSpace ℝ (Fin p.d)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    exact List.getD_replicate (p.x0 : EuclideanSpace ℝ (Fin p.d)) ht
  constructor
  · have hsum : (∑ t ∈ Finset.range p.T,
        I.1 t ((List.replicate p.T (p.x0 : EuclideanSpace ℝ (Fin p.d))).getD t
          (p.x0 : EuclideanSpace ℝ (Fin p.d)))) =
        ∑ t ∈ Finset.range p.T, I.1 t (p.x0 : EuclideanSpace ℝ (Fin p.d)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hget t ht]
    rw [hsum]
    calc
      (∑ t ∈ Finset.range p.T, I.1 t (p.x0 : EuclideanSpace ℝ (Fin p.d))) -
          ∑ t ∈ Finset.range p.T, I.1 t (u : EuclideanSpace ℝ (Fin p.d)) =
        ∑ t ∈ Finset.range p.T, (I.1 t (p.x0 : EuclideanSpace ℝ (Fin p.d)) -
          I.1 t (u : EuclideanSpace ℝ (Fin p.d))) := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ _t ∈ Finset.range p.T, p.G * p.D :=
          Finset.sum_le_sum fun t _ => loss_gap p hp I.1 ho.1 t ⟨u, hu⟩
      _ = (p.T : ℝ) * (p.G * p.D) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p.T : ℝ) * (p.D * p.G + p.D * p.H) := by
          have hle : p.G * p.D ≤ p.D * p.G + p.D * p.H := by
            have : 0 ≤ p.D * p.H := mul_nonneg hD hH
            nlinarith [mul_comm p.G p.D]
          exact mul_le_mul_of_nonneg_left hle hT
      _ = (p.D * p.G + p.D * p.H) * p.T := by ring
  · have hsum : (∑ t ∈ Finset.range p.T,
        max (I.2 t ((List.replicate p.T (p.x0 : EuclideanSpace ℝ (Fin p.d))).getD t
          (p.x0 : EuclideanSpace ℝ (Fin p.d)))) 0) =
        ∑ t ∈ Finset.range p.T, max (I.2 t (p.x0 : EuclideanSpace ℝ (Fin p.d))) 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hget t ht]
    rw [hsum]
    obtain ⟨xfeas, hxfeas, hc⟩ := ho.2.2.1
    calc
      (∑ t ∈ Finset.range p.T, max (I.2 t (p.x0 : EuclideanSpace ℝ (Fin p.d))) 0) ≤
          ∑ _t ∈ Finset.range p.T, p.H * p.D :=
        Finset.sum_le_sum fun t _ =>
          constraint_gap p hp I.2 ho.2.1 ⟨xfeas, hxfeas⟩ hxfeas hc t
      _ = (p.T : ℝ) * (p.H * p.D) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p.T : ℝ) * (p.D * p.G + p.D * p.H) := by
          have hle : p.H * p.D ≤ p.D * p.G + p.D * p.H := by
            have : 0 ≤ p.D * p.G := mul_nonneg hD hG
            nlinarith [mul_comm p.H p.D]
          exact mul_le_mul_of_nonneg_left hle hT
      _ = (p.D * p.G + p.D * p.H) * p.T := by ring

lemma constraint_free {Ω : Type} [MeasurableSpace Ω]
    (p : Public) (T : Horizon)
    (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (result : Ω → Unit × List ((Fin 1 × p.K) ×
      (EuclideanSpace ℝ (Fin p.d) × EuclideanSpace ℝ (Fin p.d) × ℝ)))
    (P : ProbabilityMeasure Ω) (bound : ℝ) (hbound : 0 ≤ bound) :
    spec.successful p.toParams T (losses, fun _ _ => 0) result P bound ↔
      ∀ ω, ∀ u ∈ p.K,
        (∑ t ∈ Finset.range T,
            losses t (((result ω).2.map fun e => e.1.2).getD t p.x0)) -
          ∑ t ∈ Finset.range T, losses t u ≤ bound := by
  dsimp only [spec]
  constructor
  · intro h ω u hu
    exact (h ω u hu).1
  · intro h ω u hu
    refine ⟨h ω u hu, ?_⟩
    simpa using hbound

noncomputable abbrev witnessParams : Params where
  d := 1
  K := Metric.closedBall 0 1
  x0 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  D := 2
  G := 1
  H := 1
  c := 1

noncomputable def witnessOracle :
    Oracle witnessParams.K (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) where
  Seed := fun _ => Unit
  law := ⟨Measure.infinitePi (fun _ : ℕ => (Measure.dirac () : Measure Unit)),
    inferInstance⟩
  answer := fun _ _ _ => (0, 0, -1)

lemma witness_valid : spec.valid witnessParams 10 := by
  refine ⟨convex_closedBall 0 1, isCompact_closedBall 0 1, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro x hx y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 1 + 1 := add_le_add hx hy
    _ = 2 := by norm_num

lemma witness_admissible :
    spec.admissible witnessParams 10
      ((fun _ : ℕ => fun _ : EuclideanSpace ℝ (Fin 1) => 0),
        (fun _ : ℕ => fun _ : EuclideanSpace ℝ (Fin 1) => -1)) witnessOracle := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨convexOn_const 0 (convex_closedBall 0 1), ?_⟩
    intro x _
    have hg : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ)) 0 x :=
      hasGradientAt_const (c := (0 : ℝ)) (x := x)
    rw [hg.gradient]
    exact ⟨hg, by simp⟩
  · intro t
    refine ⟨convexOn_const (-1) (convex_closedBall 0 1), ?_⟩
    intro x _
    have hg : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 1) => (-1 : ℝ)) 0 x :=
      hasGradientAt_const (c := (-1 : ℝ)) (x := x)
    rw [hg.gradient]
    exact ⟨hg, by simp⟩
  · refine ⟨(0 : EuclideanSpace ℝ (Fin 1)), ?_, ?_⟩
    · exact Metric.mem_closedBall_self (ε := 1) zero_le_one
    · intro t
      norm_num
  · intro history query seed
    have h1 : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ)) 0
        (query.2 : EuclideanSpace ℝ (Fin 1)) :=
      hasGradientAt_const (c := (0 : ℝ)) (x := (query.2 : EuclideanSpace ℝ (Fin 1)))
    have h2 : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 1) => (-1 : ℝ)) 0
        (query.2 : EuclideanSpace ℝ (Fin 1)) :=
      hasGradientAt_const (c := (-1 : ℝ)) (x := (query.2 : EuclideanSpace ℝ (Fin 1)))
    simp [witnessOracle, h1.gradient, h2.gradient]

end OracleTemplate.OnlineLongTermConstraint
