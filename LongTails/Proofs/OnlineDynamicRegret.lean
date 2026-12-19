import LongTails.Algorithms.OnlineDynamicRegret
import LongTails.Proofs.OnlineGradientDescent

namespace OracleTemplate.OnlineDynamicRegret

open LongTails.Setups.OnlineDynamicRegret
open scoped RealInnerProductSpace

lemma stepSize_pos (p : Public) (hp : spec.valid p.toParams p.T) : 0 < stepSize p := by
  unfold stepSize
  have hD : 0 < p.D := hp.2.2.2.1
  have hG : 0 < p.G := hp.2.2.2.2.1
  have hV : 0 ≤ p.V := hp.2.2.2.2.2.1
  have hT : 0 < (p.T : ℝ) := by exact_mod_cast hp.2.2.1
  positivity

lemma projection_distance (p : Public) (hp : spec.valid p.toParams p.T)
    (z : EuclideanSpace ℝ (Fin p.d)) (u : p.K) :
    ‖(project p z).val - u.val‖ ^ 2 ≤ ‖z - u.val‖ ^ 2 := by
  let q : LongTails.Setups.OnlineConvexBoundedGradient.Public :=
    { d := p.d, K := p.K, x0 := p.x0, D := p.D, G := p.G, T := p.T }
  simpa [project, q] using
    OnlineGradientDescent.project_distance q hp.1 hp.2.1 z u

lemma step_bound (p : Public) (hp : spec.valid p.toParams p.T)
    (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (hl : ∀ t < p.T, ConvexOn ℝ p.K (losses t) ∧
      ∀ x ∈ p.K, HasGradientAt (losses t) (gradient (losses t) x) x ∧
        ‖gradient (losses t) x‖ ≤ p.G)
    (t : ℕ) (ht : t < p.T) (u : p.K) :
    2 * stepSize p * (losses t (trajectory p losses t) - losses t u) ≤
      ‖(trajectory p losses t).val - u.val‖ ^ 2 -
        ‖(trajectory p losses (t + 1)).val - u.val‖ ^ 2 + stepSize p ^ 2 * p.G ^ 2 := by
  have hη : 0 < stepSize p := stepSize_pos p hp
  have hs := FrankWolfe.convex_support_on (hl t ht).1
    (trajectory p losses t).property u.property ((hl t ht).2 _ (trajectory p losses t).property).1
  rw [show u.val - (trajectory p losses t).val = -((trajectory p losses t).val - u.val) by module,
    inner_neg_right] at hs
  have hsη := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * stepSize p)
  have hg := pow_le_pow_left₀ (norm_nonneg _) ((hl t ht).2 _ (trajectory p losses t).property).2 2
  have hd := projection_distance p hp
    ((trajectory p losses t).val - stepSize p • gradient (losses t) (trajectory p losses t)) u
  change ‖(trajectory p losses (t + 1)).val - u.val‖ ^ 2 ≤ _ at hd
  have he : (trajectory p losses t).val - stepSize p • gradient (losses t) (trajectory p losses t) - u.val =
      ((trajectory p losses t).val - u.val) - stepSize p • gradient (losses t) (trajectory p losses t) := by module
  rw [he, norm_sub_sq_real ((trajectory p losses t).val - u.val)
    (stepSize p • gradient (losses t) (trajectory p losses t)),
    real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
    abs_of_pos hη, mul_pow] at hd
  nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (stepSize p))]

lemma sq_diff_comparator (p : Public) (hp : spec.valid p.toParams p.T)
    (x u v : p.K) :
    ‖x.val - u.val‖ ^ 2 - ‖x.val - v.val‖ ^ 2 ≤ 2 * p.D * ‖u.val - v.val‖ := by
  have h1 : ‖x.val - u.val‖ ≤ p.D := hp.2.2.2.2.2.2 _ x.property _ u.property
  have h2 : ‖x.val - v.val‖ ≤ p.D := hp.2.2.2.2.2.2 _ x.property _ v.property
  have htr : ‖x.val - u.val‖ ≤ ‖x.val - v.val‖ + ‖v.val - u.val‖ := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      norm_add_le (x.val - v.val) (v.val - u.val)
  have hrev : ‖v.val - u.val‖ = ‖u.val - v.val‖ := norm_sub_rev _ _
  rw [hrev] at htr
  have hsub : ‖x.val - u.val‖ - ‖x.val - v.val‖ ≤ ‖u.val - v.val‖ := by linarith
  have hadd : ‖x.val - u.val‖ + ‖x.val - v.val‖ ≤ 2 * p.D := by linarith
  have hnn : 0 ≤ ‖x.val - u.val‖ + ‖x.val - v.val‖ := by positivity
  have hmul : (‖x.val - u.val‖ - ‖x.val - v.val‖) * (‖x.val - u.val‖ + ‖x.val - v.val‖) ≤
      ‖u.val - v.val‖ * (2 * p.D) := by
    nlinarith [norm_nonneg (u.val - v.val)]
  linarith

lemma regret_bound (p : Public) (hp : spec.valid p.toParams p.T)
    (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (hl : ∀ t < p.T, ConvexOn ℝ p.K (losses t) ∧
      ∀ x ∈ p.K, HasGradientAt (losses t) (gradient (losses t) x) x ∧
        ‖gradient (losses t) x‖ ≤ p.G) (u : ℕ → p.K)
    (hu : (∑ t ∈ Finset.range (p.T - 1), ‖(u (t + 1)).val - (u t).val‖) ≤ p.V) :
    (∑ t ∈ Finset.range p.T, losses t (trajectory p losses t)) -
      ∑ t ∈ Finset.range p.T, losses t (u t).val ≤
        p.G * Real.sqrt (p.D * (p.D + 2 * p.V) * p.T) := by
  have hsum : ∀ n, 1 ≤ n → n ≤ p.T →
      2 * stepSize p * (∑ t ∈ Finset.range n,
        (losses t (trajectory p losses t) - losses t (u t).val)) ≤
      p.D ^ 2 - ‖(trajectory p losses n).val - (u (n - 1)).val‖ ^ 2 +
        n * stepSize p ^ 2 * p.G ^ 2 +
        2 * p.D * ∑ t ∈ Finset.range (n - 1), ‖(u (t + 1)).val - (u t).val‖ := by
    intro n
    induction n with
    | zero => intro h0; exact absurd h0 (by decide)
    | succ n ih =>
      intro _ hn
      have hnT : n < p.T := Nat.lt_of_succ_le hn
      by_cases hn0 : n = 0
      · subst hn0
        have hs := step_bound p hp losses hl 0 hnT (u 0)
        have hD0 : ‖(trajectory p losses 0).val - (u 0).val‖ ^ 2 ≤ p.D ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hp.2.2.2.2.2.2 _ (trajectory p losses 0).property _ (u 0).property) 2
        simp only [Nat.succ_eq_add_one, zero_add, Nat.sub_self, Finset.sum_range_one,
          Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, Nat.cast_one, one_mul]
        linarith
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hi := ih hn1 (Nat.le_of_succ_le hn)
        have hs := step_bound p hp losses hl n hnT (u n)
        have hcomp := sq_diff_comparator p hp (trajectory p losses n) (u n) (u (n - 1))
        have hpred : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
        have hsum_split : (∑ t ∈ Finset.range n, ‖(u (t + 1)).val - (u t).val‖) =
            (∑ t ∈ Finset.range (n - 1), ‖(u (t + 1)).val - (u t).val‖) +
              ‖(u n).val - (u (n - 1)).val‖ := by
          conv_lhs => rw [← hpred, Finset.sum_range_succ, hpred]
        change 2 * stepSize p * (∑ t ∈ Finset.range (n + 1),
            (losses t (trajectory p losses t) - losses t (u t).val)) ≤
          p.D ^ 2 - ‖(trajectory p losses (n + 1)).val - (u n).val‖ ^ 2 +
            ((n + 1 : ℕ) : ℝ) * stepSize p ^ 2 * p.G ^ 2 +
            2 * p.D * ∑ t ∈ Finset.range n, ‖(u (t + 1)).val - (u t).val‖
        rw [Finset.sum_range_succ, hsum_split]
        push_cast
        linarith
  have hs := hsum p.T (Nat.succ_le_iff.mpr hp.2.2.1) le_rfl
  have hD : 0 < p.D := hp.2.2.2.1
  have hG : 0 < p.G := hp.2.2.2.2.1
  have hV : 0 ≤ p.V := hp.2.2.2.2.2.1
  have hT : 0 < (p.T : ℝ) := by exact_mod_cast hp.2.2.1
  have hη : 0 < stepSize p := stepSize_pos p hp
  have hVmul : 2 * p.D * ∑ t ∈ Finset.range (p.T - 1), ‖(u (t + 1)).val - (u t).val‖ ≤
      2 * p.D * p.V := by
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hnorm : 0 ≤ ‖(trajectory p losses p.T).val - (u (p.T - 1)).val‖ ^ 2 := sq_nonneg _
  have hA : 0 < p.D * (p.D + 2 * p.V) := by positivity
  have htune : p.D ^ 2 + (p.T : ℝ) * stepSize p ^ 2 * p.G ^ 2 + 2 * p.D * p.V =
      2 * stepSize p * (p.G * Real.sqrt (p.D * (p.D + 2 * p.V) * p.T)) := by
    unfold stepSize
    have hsqA : Real.sqrt (p.D * (p.D + 2 * p.V)) ^ 2 = p.D * (p.D + 2 * p.V) :=
      Real.sq_sqrt hA.le
    have hsqT : Real.sqrt (p.T : ℝ) ^ 2 = (p.T : ℝ) := Real.sq_sqrt hT.le
    have hmul_sqrt : Real.sqrt (p.D * (p.D + 2 * p.V) * p.T) =
        Real.sqrt (p.D * (p.D + 2 * p.V)) * Real.sqrt p.T :=
      Real.sqrt_mul hA.le (p.T : ℝ)
    have hrt : Real.sqrt (p.T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    rw [hmul_sqrt]
    field_simp [hG.ne', hrt]
    nlinarith [hsqA, hsqT]
  rw [Finset.sum_sub_distrib] at hs
  nlinarith

lemma execution_trace (p : Public) (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (O : Oracle p.K (EuclideanSpace ℝ (Fin p.d)))
    (ho : ∀ history, history.length < p.T → ∀ query seed,
      O.answer history query seed = gradient (losses history.length) query.2)
    (seed : (algorithm p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    (executeWithTrace O (algorithm p) (fun _ => p.T) seed ξ).2 =
      (List.range p.T).map (fun t =>
        ((0, trajectory p losses t), gradient (losses t) (trajectory p losses t))) := by
  let entry := fun t =>
    (((0 : Fin 1), trajectory p losses t), gradient (losses t) (trajectory p losses t))
  let advance := fun sc : (algorithm p).State × List ((Fin 1 × p.K) × EuclideanSpace ℝ (Fin p.d)) =>
    let query := (algorithm p).query sc.1
    let reply := O.answer sc.2 query (ξ sc.2.length)
    ((algorithm p).update sc.1 reply, sc.2 ++ [(query, reply)])
  have hi : ∀ t ≤ p.T, advance^[t] ((algorithm p).initial seed, []) =
      (trajectory p losses t, (List.range t).map entry) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
      dsimp only [advance]
      rw [ho _ (by simpa using Nat.lt_of_succ_le ht)]
      simp only [List.length_map, List.length_range]
      simp [algorithm, trajectory, List.range_succ, List.map_append, entry]
  rw [executeWithTrace_indexed]
  change (advance^[p.T] ((algorithm p).initial seed, [])).2 = _
  rw [hi _ le_rfl]

lemma execution_success (p : Public) (hp : spec.valid p.toParams p.T)
    (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (O : Oracle p.K (EuclideanSpace ℝ (Fin p.d))) (ho : spec.admissible p.toParams p.T losses O)
    (seed : (algorithm p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    let trace := (executeWithTrace O (algorithm p) (fun _ => p.T) seed ξ).2
    let xs := trace.map fun e => e.1.2
    ∀ u : ℕ → p.K,
      (∑ t ∈ Finset.range (p.T - 1), ‖(u (t + 1)).1 - (u t).1‖) ≤ p.V →
      (∑ t ∈ Finset.range p.T, losses t (xs.getD t p.x0)) -
        ∑ t ∈ Finset.range p.T, losses t (u t).1 ≤
          p.G * Real.sqrt (p.D * (p.D + 2 * p.V) * p.T) := by
  dsimp only
  rw [execution_trace p losses O (fun t _ query seed => ho.2 t query seed)]
  intro u hu
  have hmap : ((List.range p.T).map (fun t =>
      (((0 : Fin 1), trajectory p losses t), gradient (losses t) (trajectory p losses t)))).map
      (fun e => e.1.2.val) = (List.range p.T).map (fun t => (trajectory p losses t).val) := by
    simp
  rw [hmap]
  have hsum_eq : ∑ t ∈ Finset.range p.T,
      losses t (((List.range p.T).map (fun t => (trajectory p losses t).val)).getD t p.x0) =
      ∑ t ∈ Finset.range p.T, losses t (trajectory p losses t) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    simp [List.getD, ht]
  rw [hsum_eq]
  exact regret_bound p hp losses (fun t _ => ho.1 t) u hu

lemma bound_zero_path (p : Params) (hD : 0 ≤ p.D) (hV : p.V = 0) (T : Horizon) :
    p.G * Real.sqrt (p.D * (p.D + 2 * p.V) * T) = p.D * p.G * Real.sqrt T := by
  rw [hV, mul_zero, add_zero, ← sq, Real.sqrt_mul (sq_nonneg p.D), Real.sqrt_sq hD]
  ring

lemma valid_witness :
    let p : Params :=
      { d := 1
        K := Metric.closedBall 0 1
        x0 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
        D := 2
        G := 1
        V := 0 }
    spec.valid p 10 := by
  refine ⟨convex_closedBall 0 1, isCompact_closedBall 0 1, by norm_num, by norm_num,
    by norm_num, le_rfl, ?_⟩
  intro x hx y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 1 + 1 := add_le_add hx hy
    _ = 2 := by norm_num

lemma admissible_witness :
    let p : Params :=
      { d := 1
        K := Metric.closedBall 0 1
        x0 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
        D := 2
        G := 1
        V := 0 }
    let losses : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ => 0
    let O : OracleTemplate.Oracle p.K (EuclideanSpace ℝ (Fin 1)) :=
      { Seed := fun _ => Unit
        law := ⟨MeasureTheory.Measure.dirac (fun _ => ()), inferInstance⟩
        answer := fun _ _ _ => 0 }
    spec.admissible p 10 losses O := by
  refine ⟨?_, ?_⟩
  · intro t
    refine ⟨convexOn_const 0 (convex_closedBall 0 1), ?_⟩
    intro x _
    have hg : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ)) 0 x :=
      hasGradientAt_const x 0
    rw [hg.gradient]
    exact ⟨hg, by simp⟩
  · intro history query seed
    have hg : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ)) 0
        (query.2 : EuclideanSpace ℝ (Fin 1)) :=
      hasGradientAt_const (query.2 : EuclideanSpace ℝ (Fin 1)) 0
    exact hg.gradient.symm

end OracleTemplate.OnlineDynamicRegret
