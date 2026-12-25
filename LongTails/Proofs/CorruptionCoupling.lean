import LongTails.Proofs.CorruptionTranscript
import LongTails.Proofs.StationaritySearch
import LongTails.Proofs.AbcSgdRate

open MeasureTheory ProbabilityTheory OracleTemplate

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

open LongTails.Proofs.AbcHardOracle (unif)
open LongTails.Proofs.AbcLowerMeasure
open LongTails.Proofs.StationaritySearch

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

variable {E : Type}

def discrepancies (u : E → E) (h : List ((Fin 1 × E) × E)) : ℕ := by
  classical
  exact (h.map fun z => if z.2 = u z.1.2 then (0 : ℕ) else 1).sum

def forge (u : E → E) (b : E → ℝ → E) (k : ℕ) : Oracle E E where
  Seed := fun _ => ℝ
  law := ⟨stream, inferInstance⟩
  answer := fun h q ω => if discrepancies u h < k then b q.2 ω else u q.2

lemma discrepancies_eq (u : E → E) (x y : ℕ → E) (n : ℕ) :
    discrepancies u (history x y n) = changes (fun a _ => u a) (fun _ => 0) x y n := by
  classical
  induction n with
  | zero => simp [discrepancies, history, changes]
  | succ n ih =>
    rw [history_succ]
    unfold discrepancies changes at *
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Finset.sum_range_succ, ih]

lemma forge_reply (u : E → E) (b : E → ℝ → E) (k : ℕ) (w : ℕ → ℝ) (x y : ℕ → E) (n : ℕ) :
    reply (forge u b k) w x y n =
      if changes (fun a _ => u a) (fun _ => 0) x y n < k then b (x n) (w n) else u (x n) := by
  simp [reply, forge, discrepancies_eq, show (history x y n).length = n by simp [history]]

lemma forge_cap (u : E → E) (b : E → ℝ → E) (k : ℕ) (w : ℕ → ℝ)
    (x y : ℕ → E) (n : ℕ) (h : ∀ i < n, y i = reply (forge u b k) w x y i) :
    changes (fun a _ => u a) w x y n ≤ k := by
  classical
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    specialize ih fun i hi => h i (by omega)
    have he := h n (by omega)
    rw [forge_reply] at he
    unfold changes at *
    rw [Finset.sum_range_succ]
    dsimp only at he ih ⊢
    split_ifs at he ⊢ <;> first | omega | contradiction

lemma forged_execution (u : E → E) (b : E → ℝ → E) (k : ℕ) (A : Algorithm E E E)
    (s : A.Seed) (w : ℕ → ℝ) (N : ℕ) (X : ℕ → A.State) (h0 : X 0 = A.initial s)
    (hx : ∀ i, X (i+1) = A.update (X i) (b (A.query (X i)).2 (w i)))
    (hk : changes (fun a _ => u a) w (fun i => (A.query (X i)).2)
      (fun i => b (A.query (X i)).2 (w i)) N ≤ k) :
    execute (forge u b k) A (fun _ => N) s w = A.output (X N) := by
  classical
  refine execute_transcript _ _ _ _ _ X _ (fun i => b (A.query (X i)).2 (w i)) h0
    (fun i _ => rfl) ?_ (fun i _ => hx i)
  intro i hi
  rw [forge_reply]
  split_ifs with h
  · rfl
  by_contra hn
  have hsub := Finset.range_mono (show i+1 ≤ N from hi)
  unfold changes at *
  have hh := (Finset.sum_le_sum_of_subset hsub).trans hk
  rw [Finset.sum_range_succ, ite_eq_right hn] at hh
  dsimp only at h hh
  omega

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [InnerProductSpace ℝ E] in
lemma forge_stream (u : E → E) (b : E → ℝ → E) (k : ℕ)
    (hu : Measurable u) (hb : Measurable (Function.uncurry b)) :
    Stream (forge u b k) (fun x _ => u x) unif (fun n w => w n) k := by
  classical
  refine ⟨stream_iid, stream_iid.prefix_tail_independent, ?_,
    Filter.Eventually.of_forall fun w x y n => forge_cap u b k w x y n⟩
  intro n
  change Measurable (fun z : (ℕ → ℝ) × (ℕ → E) × (ℕ → E) =>
    reply (forge u b k) z.1 z.2.1 z.2.2 n)
  simp_rw [forge_reply]
  have hm : Measurable (fun z : (ℕ → ℝ) × (ℕ → E) × (ℕ → E) =>
      changes (fun a _ => u a) (fun _ => 0) z.2.1 z.2.2 n) := by
    unfold changes
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) (hu.comp (by fun_prop)))
      measurable_const measurable_const
  exact Measurable.ite (measurableSet_lt hm measurable_const)
    (hb.comp (show Measurable (fun z : (ℕ → ℝ) × (ℕ → E) × (ℕ → E) =>
      (z.2.1 n,z.1 n)) by fun_prop))
    (hu.comp (show Measurable (fun z : (ℕ → ℝ) × (ℕ → E) × (ℕ → E) => z.2.1 n) by fun_prop))

lemma forged_admissible (q : Params) (f : Space q.d → ℝ) (b : Space q.d → ℝ → Space q.d)
    (hg : ∀ x, HasGradientAt f (gradient f x) x)
    (hl : ∀ x y, ‖gradient f x - gradient f y‖ ≤ q.L * ‖x - y‖)
    (a : ℝ) (ha : ∀ x, a ≤ f x) (hΔ : f q.x0 - a ≤ q.Δ)
    (hb : Measurable (Function.uncurry b)) :
    spec.admissible {q with σ := 0} f (forge (gradient f) b q.k) := by
  have hu := (LongTails.Proofs.AbcSgdRate.gradient_continuous hl).measurable
  refine ⟨fun x _ => gradient f x, ⟨unif, inferInstanceAs (IsProbabilityMeasure unif)⟩,
    fun n w => w n, a, forge_stream _ _ _ hu hb, hg, hl, ha, hΔ,
    hu.comp measurable_fst, fun _ => integrable_const (μ := unif) _, ?_, ?_, ?_⟩
  all_goals simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
lemma clean_stream (g : E → ℝ → E) (hg : Measurable (Function.uncurry g)) :
    Stream (masked g) g unif (fun n w => w n) 0 := by
  classical
  have hr (w : ℕ → ℝ) (x y : ℕ → E) (n : ℕ) :
      reply (masked g) w x y n = g (x n) (w n) := by simp [reply, masked, history]
  refine ⟨stream_iid, stream_iid.prefix_tail_independent, ?_, ?_⟩
  · intro n
    change Measurable (fun z : (ℕ → ℝ) × (ℕ → E) × (ℕ → E) =>
      reply (masked g) z.1 z.2.1 z.2.2 n)
    simp_rw [hr]
    exact hg.comp (show Measurable (fun z : (ℕ → ℝ) × (ℕ → E) × (ℕ → E) =>
      (z.2.1 n,z.1 n)) by fun_prop)
  · apply Filter.Eventually.of_forall
    intro (w : ℕ → ℝ) x y n h
    simp_rw [hr] at h
    unfold changes
    exact le_of_eq (Finset.sum_eq_zero fun i hi => ite_eq_left (h i (Finset.mem_range.mp hi)))

end

end LongTails.Proofs.CorruptionClippedSearch
