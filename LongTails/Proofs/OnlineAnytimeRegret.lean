import LongTails.Algorithms.OnlineAnytimeRegret
import LongTails.Proofs.Execution
import LongTails.Proofs.FrankWolfeDescent
import LongTails.Proofs.TerminalClippingEnergy

namespace OracleTemplate.OnlineAnytimeRegret

open LongTails.Setups.OnlineAnytimeRegret
open scoped RealInnerProductSpace

lemma stepSize_pos (p : Public) (hD : 0 < p.D) (hG : 0 < p.G) (t : ℕ) :
    0 < stepSize p t := by
  unfold stepSize
  positivity

lemma stepSize_antitone (p : Public) (hD : 0 < p.D) (hG : 0 < p.G) (t : ℕ) :
    stepSize p (t + 1) ≤ stepSize p t := by
  unfold stepSize
  have hden : 0 < p.G * Real.sqrt (((t + 1 : ℕ) : ℝ)) := by positivity
  have hle : p.G * Real.sqrt (((t + 1 : ℕ) : ℝ)) ≤
      p.G * Real.sqrt (((t + 1 + 1 : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hG.le
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  exact div_le_div_of_nonneg_left hD.le hden hle

lemma project_distance (p : Public) (hc : Convex ℝ p.K) (hk : IsCompact p.K)
    (z : EuclideanSpace ℝ (Fin p.d)) (u : p.K) :
    ‖(project p z).val - u.val‖ ^ 2 ≤ ‖z - u.val‖ ^ 2 := by
  have hm : ‖z - (project p z).val‖ = ⨅ w : p.K, ‖z - w.val‖ := by
    classical
    simp only [project, dite_eq_left (And.intro hk hc)]
    exact (exists_norm_eq_iInf_of_complete_convex ⟨p.x0.val, p.x0.property⟩
      hk.isComplete hc z).choose_spec.2
  exact TerminalClipping.projection_distance
    ((norm_eq_iInf_iff_real_inner_le_zero hc (project p z).property).mp hm u u.property)

lemma step_bound (p : Public) (hc : Convex ℝ p.K) (hk : IsCompact p.K)
    (hD : 0 < p.D) (hG : 0 < p.G)
    (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (hl : ∀ t, ConvexOn ℝ p.K (losses t) ∧
      ∀ x ∈ p.K, HasGradientAt (losses t) (gradient (losses t) x) x ∧
        ‖gradient (losses t) x‖ ≤ p.G)
    (t : ℕ) (u : p.K) :
    2 * stepSize p t * (losses t (trajectory p losses t) - losses t u) ≤
      ‖(trajectory p losses t).val - u.val‖ ^ 2 -
        ‖(trajectory p losses (t + 1)).val - u.val‖ ^ 2 + stepSize p t ^ 2 * p.G ^ 2 := by
  have hη : 0 < stepSize p t := stepSize_pos p hD hG t
  have hs := FrankWolfe.convex_support_on (hl t).1
    (trajectory p losses t).property u.property ((hl t).2 _ (trajectory p losses t).property).1
  rw [show u.val - (trajectory p losses t).val = -((trajectory p losses t).val - u.val) by module,
    inner_neg_right] at hs
  have hsη := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * stepSize p t)
  have hg := pow_le_pow_left₀ (norm_nonneg _) ((hl t).2 _ (trajectory p losses t).property).2 2
  have hd := project_distance p hc hk
    ((trajectory p losses t).val - stepSize p t • gradient (losses t) (trajectory p losses t)) u
  change ‖(trajectory p losses (t + 1)).val - u.val‖ ^ 2 ≤ _ at hd
  have he : (trajectory p losses t).val - stepSize p t • gradient (losses t) (trajectory p losses t) - u.val =
      ((trajectory p losses t).val - u.val) - stepSize p t • gradient (losses t) (trajectory p losses t) := by module
  rw [he, norm_sub_sq_real ((trajectory p losses t).val - u.val)
    (stepSize p t • gradient (losses t) (trajectory p losses t)),
    real_inner_smul_right, real_inner_comm,
    norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow] at hd
  nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (stepSize p t))]

lemma inv_sqrt_sum (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt (((t + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    have ha : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    have hb : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hc : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hd : 0 < Real.sqrt ((k : ℝ) + 1) := by positivity
    have hstep : 1 / Real.sqrt ((k : ℝ) + 1) ≤
        2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
      rw [div_le_iff₀ hd]
      nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))]
    calc
      ∑ x ∈ Finset.range k, 1 / Real.sqrt ((x : ℝ) + 1) +
          1 / Real.sqrt ((k : ℝ) + 1) ≤
        2 * Real.sqrt (k : ℝ) + 1 / Real.sqrt ((k : ℝ) + 1) :=
          add_le_add_left ih _
      _ ≤ 2 * Real.sqrt (k : ℝ) +
          2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
          linarith
      _ = 2 * Real.sqrt ((k : ℝ) + 1) := by ring

lemma sum_by_parts (a b : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, b t * (a t - a (t + 1)) =
      b 0 * a 0 - b (n - 1) * a n +
        ∑ t ∈ Finset.range (n - 1), a (t + 1) * (b (t + 1) - b t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hn : n = 0
    · subst hn
      simp
      ring
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hrange : n + 1 - 1 = n := by omega
      rw [hrange]
      have hsum : (∑ t ∈ Finset.range n, a (t + 1) * (b (t + 1) - b t)) =
          (∑ t ∈ Finset.range (n - 1), a (t + 1) * (b (t + 1) - b t)) +
            a n * (b n - b (n - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hnpos, Finset.sum_range_succ]
        simp only [Nat.sub_add_cancel hnpos]
      rw [hsum]
      ring

lemma weighted_telescope (a η : ℕ → ℝ) (D : ℝ) (n : ℕ)
    (hη : ∀ t, 0 < η t) (hanti : ∀ t, η (t + 1) ≤ η t)
    (ha0 : ∀ t, 0 ≤ a t) (ha : ∀ t, a t ≤ D ^ 2) (_hn : 1 ≤ n) :
    ∑ t ∈ Finset.range n, (a t - a (t + 1)) / (2 * η t) ≤
      D ^ 2 / (2 * η (n - 1)) := by
  let b : ℕ → ℝ := fun t => 1 / (2 * η t)
  have hbpos : ∀ t, 0 ≤ b t := by
    intro t
    dsimp [b]
    have h : 0 < 2 * η t := by linarith [hη t]
    exact div_nonneg zero_le_one h.le
  have hbanti : ∀ t, b t ≤ b (t + 1) := by
    intro t
    dsimp [b]
    have h1 : 0 < 2 * η (t + 1) := by linarith [hη (t + 1)]
    have h2 : 2 * η (t + 1) ≤ 2 * η t := by linarith [hanti t]
    exact one_div_le_one_div_of_le h1 h2
  have hterm : ∀ t, (a t - a (t + 1)) / (2 * η t) = b t * (a t - a (t + 1)) := by
    intro t
    dsimp [b]
    ring
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  rw [sum_by_parts a b n]
  have htel : ∀ m, ∑ t ∈ Finset.range m, (b (t + 1) - b t) = b m - b 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have h1 : b 0 * a 0 ≤ b 0 * D ^ 2 :=
    mul_le_mul_of_nonneg_left (ha 0) (hbpos 0)
  have h2 : (∑ t ∈ Finset.range (n - 1), a (t + 1) * (b (t + 1) - b t)) ≤
      ∑ t ∈ Finset.range (n - 1), D ^ 2 * (b (t + 1) - b t) := by
    apply Finset.sum_le_sum
    intro t ht
    exact mul_le_mul_of_nonneg_right (ha (t + 1)) (sub_nonneg.mpr (hbanti t))
  calc
    b 0 * a 0 - b (n - 1) * a n +
        ∑ t ∈ Finset.range (n - 1), a (t + 1) * (b (t + 1) - b t) ≤
      b 0 * D ^ 2 - b (n - 1) * a n +
        ∑ t ∈ Finset.range (n - 1), D ^ 2 * (b (t + 1) - b t) := by linarith
    _ = b 0 * D ^ 2 - b (n - 1) * a n +
        D ^ 2 * ∑ t ∈ Finset.range (n - 1), (b (t + 1) - b t) := by
      rw [Finset.mul_sum]
    _ = b 0 * D ^ 2 - b (n - 1) * a n +
        D ^ 2 * (b (n - 1) - b 0) := by rw [htel]
    _ = D ^ 2 * b (n - 1) - b (n - 1) * a n := by ring
    _ ≤ D ^ 2 * b (n - 1) := by
      nlinarith [hbpos (n - 1), ha0 n]
    _ = D ^ 2 / (2 * η (n - 1)) := by
      dsimp [b]
      ring

lemma regret_bound (p : Public) (T : Horizon) (hp : spec.valid p.toParams T)
    (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (hl : ∀ t, ConvexOn ℝ p.K (losses t) ∧
      ∀ x ∈ p.K, HasGradientAt (losses t) (gradient (losses t) x) x ∧
        ‖gradient (losses t) x‖ ≤ p.G) (u : p.K) :
    (∑ t ∈ Finset.range T, losses t (trajectory p losses t)) -
      ∑ t ∈ Finset.range T, losses t u ≤ 2 * p.D * p.G * Real.sqrt T := by
  have hD : 0 < p.D := hp.2.2.2.1
  have hG : 0 < p.G := hp.2.2.2.2.1
  have hT : 0 < T := hp.2.2.1
  let a : ℕ → ℝ := fun t => ‖(trajectory p losses t).val - u.val‖ ^ 2
  have ha0 : ∀ t, 0 ≤ a t := by
    intro t
    dsimp [a]
    exact sq_nonneg _
  have ha : ∀ t, a t ≤ p.D ^ 2 := by
    intro t
    dsimp [a]
    have h := hp.2.2.2.2.2 _ (trajectory p losses t).property _ u.property
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hstep (t : ℕ) :
      losses t (trajectory p losses t) - losses t u ≤
        (a t - a (t + 1)) / (2 * stepSize p t) + stepSize p t * p.G ^ 2 / 2 := by
    have hη : 0 < stepSize p t := stepSize_pos p hD hG t
    have h := step_bound p hp.1 hp.2.1 hD hG losses hl t u
    have h' : losses t (trajectory p losses t) - losses t u ≤
        ((a t - a (t + 1)) + stepSize p t ^ 2 * p.G ^ 2) / (2 * stepSize p t) := by
      rw [le_div_iff₀ (by positivity)]
      dsimp [a]
      linarith
    calc
      losses t (trajectory p losses t) - losses t u ≤
          ((a t - a (t + 1)) + stepSize p t ^ 2 * p.G ^ 2) / (2 * stepSize p t) := h'
      _ = (a t - a (t + 1)) / (2 * stepSize p t) + stepSize p t * p.G ^ 2 / 2 := by
        field_simp [hη.ne']
  have hsum : (∑ t ∈ Finset.range T, losses t (trajectory p losses t)) -
      ∑ t ∈ Finset.range T, losses t u ≤
        ∑ t ∈ Finset.range T,
          ((a t - a (t + 1)) / (2 * stepSize p t) + stepSize p t * p.G ^ 2 / 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun t _ => hstep t
  rw [Finset.sum_add_distrib] at hsum
  have hfirst : (∑ t ∈ Finset.range T, (a t - a (t + 1)) / (2 * stepSize p t)) ≤
      p.D * p.G / 2 * Real.sqrt T := by
    have h := weighted_telescope a (stepSize p) p.D T
      (fun t => stepSize_pos p hD hG t)
      (fun t => stepSize_antitone p hD hG t)
      ha0 ha (Nat.succ_le_iff.mpr hT)
    calc
      _ ≤ p.D ^ 2 / (2 * stepSize p (T - 1)) := h
      _ = p.D * p.G / 2 * Real.sqrt T := by
        have hnat : T - 1 + 1 = T := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hT)
        have hTsub : (((T - 1 + 1 : ℕ) : ℝ)) = (T : ℝ) := by exact_mod_cast hnat
        unfold stepSize
        rw [hTsub]
        have hsqrtT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hT)
        field_simp [hD.ne', hG.ne', hsqrtT.ne']
  have hsecond : (∑ t ∈ Finset.range T, stepSize p t * p.G ^ 2 / 2) ≤
      p.D * p.G * Real.sqrt T := by
    have h := inv_sqrt_sum T
    calc
      _ = (p.D * p.G / 2) * ∑ t ∈ Finset.range T,
            (1 : ℝ) / Real.sqrt (((t + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        unfold stepSize
        have hs : Real.sqrt (((t + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [hG.ne', hs]
      _ ≤ (p.D * p.G / 2) * (2 * Real.sqrt T) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = p.D * p.G * Real.sqrt T := by ring
  have hthree : (∑ t ∈ Finset.range T,
        ((a t - a (t + 1)) / (2 * stepSize p t) + stepSize p t * p.G ^ 2 / 2)) ≤
      p.D * p.G / 2 * Real.sqrt T + p.D * p.G * Real.sqrt T := by
    rw [Finset.sum_add_distrib]
    linarith
  have hfinal : p.D * p.G / 2 * Real.sqrt T + p.D * p.G * Real.sqrt T ≤
      2 * p.D * p.G * Real.sqrt T := by
    have hnonneg : 0 ≤ p.D * p.G * Real.sqrt T := by positivity
    nlinarith
  linarith

lemma execution_trace (p : Public) (T : Horizon)
    (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (O : Oracle p.K (EuclideanSpace ℝ (Fin p.d)))
    (ho : ∀ history query seed,
      O.answer history query seed = gradient (losses history.length) query.2)
    (seed : (algorithm p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    (executeWithTrace O (algorithm p) (fun _ => T) seed ξ).2 =
      (List.range T).map (fun t =>
        ((0, trajectory p losses t), gradient (losses t) (trajectory p losses t))) := by
  let entry := fun t =>
    (((0 : Fin 1), trajectory p losses t), gradient (losses t) (trajectory p losses t))
  let advance := fun sc : (algorithm p).State × List ((Fin 1 × p.K) × EuclideanSpace ℝ (Fin p.d)) =>
    let query := (algorithm p).query sc.1
    let reply := O.answer sc.2 query (ξ sc.2.length)
    ((algorithm p).update sc.1 reply, sc.2 ++ [(query, reply)])
  have hi : ∀ t ≤ T, advance^[t] ((algorithm p).initial seed, []) =
      ((t, trajectory p losses t), (List.range t).map entry) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
      dsimp only [advance]
      rw [ho _ _ _]
      simp only [List.length_map, List.length_range]
      simp [algorithm, trajectory, List.range_succ, List.map_append, entry]
  rw [executeWithTrace_indexed]
  change (advance^[T] ((algorithm p).initial seed, [])).2 = _
  rw [hi _ le_rfl]

lemma execution_success (p : Public) (T : Horizon) (hp : spec.valid p.toParams T)
    (losses : ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
    (O : Oracle p.K (EuclideanSpace ℝ (Fin p.d))) (ho : spec.admissible p.toParams T losses O)
    (seed : (algorithm p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    let trace := (executeWithTrace O (algorithm p) (fun _ => T) seed ξ).2
    let xs := trace.map fun e => e.1.2
    ∀ u ∈ p.K,
      (∑ t ∈ Finset.range T, losses t (xs.getD t p.x0)) -
        ∑ t ∈ Finset.range T, losses t u ≤ 2 * p.D * p.G * Real.sqrt T := by
  dsimp only
  rw [execution_trace p T losses O (fun history query seed => ho.2 history query seed)]
  intro u hu
  have hmap : ((List.range T).map (fun t =>
        (((0 : Fin 1), trajectory p losses t), gradient (losses t) (trajectory p losses t)))).map
        (fun e => e.1.2.val) =
      (List.range T).map (fun t => (trajectory p losses t).val) := by
    simp
  rw [hmap]
  have hsum_eq : ∑ t ∈ Finset.range T,
      losses t (((List.range T).map (fun t => (trajectory p losses t).val)).getD t p.x0) =
      ∑ t ∈ Finset.range T, losses t (trajectory p losses t) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    simp [List.getD, ht]
  rw [hsum_eq]
  simpa using regret_bound p T hp losses (fun t => ho.1 t) ⟨u, hu⟩

lemma regret_mono (p : Params) (hD : 0 ≤ p.D) (hG : 0 ≤ p.G) {T T' : Horizon}
    (h : T ≤ T') :
    2 * p.D * p.G * Real.sqrt T ≤ 2 * p.D * p.G * Real.sqrt T' := by
  have hs : Real.sqrt (T : ℝ) ≤ Real.sqrt (T' : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast h)
  have hc : 0 ≤ 2 * p.D * p.G := by positivity
  exact mul_le_mul_of_nonneg_left hs hc

lemma valid_witness :
    let p : Params :=
      { d := 1
        K := Metric.closedBall 0 1
        x0 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
        D := 2
        G := 1 }
    spec.valid p 10 := by
  refine ⟨convex_closedBall 0 1, isCompact_closedBall 0 1, by norm_num, by norm_num,
    by norm_num, ?_⟩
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
        G := 1 }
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

end OracleTemplate.OnlineAnytimeRegret
