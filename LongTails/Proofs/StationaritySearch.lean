import LongTails.Proofs.HighProbabilityTwoPointFailure

open MeasureTheory OracleTemplate

namespace LongTails.Proofs.StationaritySearch

open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcLowerMeasure
open LongTails.Proofs.HighProbabilityTwoPointFailure

noncomputable section

variable {E : Type} {M : ℕ}

def masked (g : E → ℝ → E) : Oracle E E where
  Seed := fun _ => ℝ
  law := ⟨stream, inferInstanceAs (IsProbabilityMeasure stream)⟩
  answer := fun _ z ω => g z.2 ω

def path (A : Algorithm E E E) (s : A.Seed) (v : E) (n : ℕ) : A.State :=
  (fun y => A.update y v)^[n] (A.initial s)

def visits (A : Algorithm E E E) (s : A.Seed) (v : E) (H : E → Prop) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun k => H (A.query (path A s v k)).2

lemma simulate (A : Algorithm E E E) (s : A.Seed) (v : E) (H : E → Prop) (N : ℕ)
    (g : E → ℝ → E) (p : ℝ) (hg : ∀ x ω, (¬ H x ∨ p < ω) → g x ω = v)
    (ξ : ℕ → ℝ) (hξ : ∀ k ∈ visits A s v H N, p < ξ k) :
    execute (masked g) A (fun _ => N) s ξ = A.output (path A s v N) := by
  classical
  let F := fun sc : A.State × ℕ => (A.update sc.1 (g (A.query sc.1).2 (ξ sc.2)), sc.2 + 1)
  have he (n : ℕ) (hn : n ≤ N) : F^[n] (A.initial s, 0) = (path A s v n, n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hv : g (A.query (path A s v n)).2 (ξ n) = v := by
        apply hg
        by_cases hh : H (A.query (path A s v n)).2
        · exact Or.inr (hξ n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hh⟩))
        exact Or.inl hh
      simp only [F, hv, Prod.mk.injEq, and_true]
      exact (Function.iterate_succ_apply' (fun y => A.update y v) n (A.initial s)).symm
  rw [execute_indexed_of_answer (masked g) A N s ξ
    (fun k z => g z.2 (ξ k)) (fun _ _ => rfl)]
  exact congrArg (fun sc : A.State × ℕ => A.output sc.1) (he N le_rfl)

lemma no_hit {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (S : Finset ℕ) :
    stream.real {ξ : ℕ → ℝ | ∀ k ∈ S, p < ξ k} = (1 - p) ^ S.card := by
  have hset : {ξ : ℕ → ℝ | ∀ k ∈ S, p < ξ k} = Set.pi (↑S) (fun _ => Set.Ioi p) := by
    ext ξ
    simp [Set.mem_pi]
  rw [hset, measureReal_def, stream, Measure.infinitePi_pi (μ := fun _ : ℕ => unif)
    (fun _ _ => measurableSet_Ioi)]
  simp only [unif_Ioi hp, Finset.prod_const, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (sub_nonneg.mpr hp')]

lemma exclusive (H : Fin M → E → Prop) [∀ i, DecidablePred (H i)]
    (hu : ∀ i j x, H i x → H j x → i = j) (x : E) :
    (∑ i : Fin M, if H i x then (1 : ℝ) else 0) ≤ 1 := by
  by_cases h : ∃ i, H i x
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      exact ite_eq_right (fun hj => hji (hu j i x hj hi))
    · simp
  push Not at h
  simp [h]

lemma total_visits (A : Algorithm E E E) (s : A.Seed) (v : E) (H : Fin M → E → Prop)
    (hu : ∀ i j x, H i x → H j x → i = j) (N : ℕ) :
    (∑ i : Fin M, ((visits A s v (H i) N).card : ℝ)) ≤ N := by
  classical
  have h (i : Fin M) : ((visits A s v (H i) N).card : ℝ) =
      ∑ k ∈ Finset.range N, if H i (A.query (path A s v k)).2 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [visits]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun k _ => exclusive H hu (A.query (path A s v k)).2)).trans
    (by simp)

lemma average_failure {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (D : Fin M → Set (α × (ℕ → ℝ))) (hm : ∀ i, MeasurableSet (D i)) (δ : ℝ)
    (hd : ∀ i, (μ.prod stream).real (D i) ≤ δ)
    (hpos : 0 < (M : ℝ) * δ) (h : ∀ a, 2 * (M * δ) ≤ ∑ i, stream.real (Prod.mk a ⁻¹' D i)) : False := by
  let F := fun z => ∑ i, (D i).indicator (fun _ => (1 : ℝ)) z
  have hi (i) : Integrable ((D i).indicator (fun _ => (1 : ℝ))) (μ.prod stream) :=
    (integrable_const _).indicator (hm i)
  have hiF : Integrable F (μ.prod stream) := integrable_finsetSum _ (fun i _ => hi i)
  have hub : ∫ z, F z ∂(μ.prod stream) ≤ M * δ := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [integral_indicator_const (1 : ℝ) (hm _), smul_eq_mul, mul_one]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  rw [integral_prod _ hiF] at hub
  have hlo : ∫ _a, 2 * (M * δ) ∂μ ≤ ∫ a, ∫ ξ, F (a, ξ) ∂stream ∂μ := by
    apply integral_mono_ae (integrable_const _) hiF.integral_prod_left
    filter_upwards with a
    have hh (i) : MeasurableSet (Prod.mk a ⁻¹' D i) := measurable_prodMk_left (hm i)
    have he : (fun ξ => F (a, ξ)) = fun ξ =>
        ∑ i, (Prod.mk a ⁻¹' D i).indicator (fun _ => (1 : ℝ)) ξ := by
      funext ξ
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hmem : (a, ξ) ∈ D i
      · exact (Set.indicator_of_mem hmem _).trans (Set.indicator_of_mem (show ξ ∈ Prod.mk a ⁻¹' D i from hmem) (fun _ => (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem hmem _).trans (Set.indicator_of_notMem (show ξ ∉ Prod.mk a ⁻¹' D i from hmem) (fun _ => (1 : ℝ))).symm
    rw [he, integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hh i))]
    simp_rw [integral_indicator_const (1 : ℝ) (hh _), smul_eq_mul, mul_one]
    exact h a
  simp only [integral_const, probReal_univ, one_smul] at hlo
  linarith

lemma search_bound (A : Algorithm E E E) (N : ℕ) (v : E) (H : Fin M → E → Prop)
    (hu : ∀ i j x, H i x → H j x → i = j) (g : Fin M → E → ℝ → E)
    {p δ : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hg : ∀ i x ω, (¬ H i x ∨ p < ω) → g i x ω = v) (hM : 4 ≤ M)
    (hN : 4 * N * Real.log (1 / (1 - p)) ≤ M * Real.log (1 / (4 * δ)))
    (D : Fin M → Set (A.Seed × (ℕ → ℝ))) (hm : ∀ i, MeasurableSet (D i))
    (hd : ∀ i, ((A.law : Measure _).prod stream).real (D i) ≤ δ)
    (hf : ∀ i s ξ, ¬ H i (execute (masked (g i)) A (fun _ => N) s ξ) → (s, ξ) ∈ D i) :
    False := by
  classical
  have hMr : 4 ≤ (M : ℝ) := by exact_mod_cast hM
  have ha : 0 < 1 - p := by linarith
  let a := Real.log (1 / (1 - p))
  let b := Real.log (1 / (4 * δ))
  have hb : 0 < b := Real.log_pos (by rw [one_div, one_lt_inv₀ (by positivity)]; linarith)
  have ha' : 0 ≤ a := Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  change 4 * N * a ≤ M * b at hN
  apply average_failure (A.law : Measure _) D hm δ hd (mul_pos (by linarith) hδ)
  intro s
  let y := A.output (path A s v N)
  let k (i : Fin M) := ((visits A s v (H i) N).card : ℝ)
  have ht (i : Fin M) :
      4 * δ * (1 - (if H i y then (1 : ℝ) else 0) - a / b * k i) ≤
        stream.real (Prod.mk s ⁻¹' D i) := by
    have h0 : 0 ≤ a / b * k i := mul_nonneg (div_nonneg ha' hb.le) (Nat.cast_nonneg _)
    by_cases hy : H i y
    · rw [ite_eq_left hy]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans measureReal_nonneg
    rw [ite_eq_right hy, sub_zero]
    by_cases hk : 1 ≤ a / b * k i
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans measureReal_nonneg
    have hkb : a * k i < b := by
      rw [div_mul_eq_mul_div, not_le, div_lt_iff₀ hb, one_mul] at hk
      exact hk
    have hprob : 4 * δ ≤ (1 - p) ^ (visits A s v (H i) N).card := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow]
      unfold a b at hkb
      rw [one_div, one_div, Real.log_inv, Real.log_inv] at hkb
      change Real.log (4 * δ) ≤ k i * Real.log (1 - p)
      nlinarith
    refine (mul_le_of_le_one_right (by positivity) (by linarith : 1 - a / b * k i ≤ 1)).trans
      (hprob.trans ?_)
    rw [← no_hit hp hp'.le]
    refine measureReal_mono ?_
    intro ξ hξ
    apply hf
    rw [simulate A s v (H i) N (g i) p (hg i) ξ hξ]
    exact hy
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hsum : (∑ i, k i) ≤ N := total_visits A s v H hu N
  have hs : a / b * ∑ i, k i ≤ (M : ℝ) / 4 := by
    refine (mul_le_mul_of_nonneg_left hsum (div_nonneg ha' hb.le)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    nlinarith
  have hx := exclusive H hu y
  nlinarith [mul_le_mul_of_nonneg_left hs hδ.le, mul_le_mul_of_nonneg_left hx hδ.le]

end

end LongTails.Proofs.StationaritySearch
