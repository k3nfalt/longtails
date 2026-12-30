import LongTails.Proofs.MeanLogisticList

open LongTails.Setups.SeparableLogisticLossGDExpectation MeasureTheory OracleTemplate

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {T : ℕ}

abbrev Trial (N : ℕ) := Test N ⊕ (Bool × Fin N)

lemma trials (N : ℕ) : Fintype.card (Trial N) = 770*N := by
  rw [Fintype.card_sum, count]
  simp
  ring

namespace Plan

variable (P : Plan p) (hp : spec.valid p)

def trial (i : Trial (size p)) : Instance p :=
  let f := frame hp.2 (0,false,fun _ => false)
  match i with
  | .inl j => P.sample hp j
  | .inr (false, _) => P.base hp f
  | .inr (true, _) => P.base hp (flip f)

lemma misses (ht : T < depth p) (s : Seed p) :
    ∃ F : Fin (size p) → Trial (size p), Function.Injective F ∧
      ∀ i, s ∈ failure (P.trial hp (F i)).val T := by
  let B := s.1.val*p.R^2
  by_cases high : p.ε < charge p T B
  · obtain ⟨F,inj,h⟩ := P.many hp ht s
    exact ⟨fun i => .inl (F i), fun _ _ e => inj (Sum.inl.inj e), fun i => high.trans_le (h i)⟩
  let f := frame hp.2 (0,false,fun _ => false)
  have pair := P.sum_bound hp f T s
  have dp := sub_pos.mpr hp.1.2.2.2.1
  have slow : (T:ℝ)*B*(p.γ/p.R)^2 ≤ Real.log 2-p.ε := by
    by_cases zero : T = 0
    · rw [zero]
      simpa using dp.le
    have coarse : 1/2^23 < p.ε := by
      by_contra! fine
      rw [charge, ite_eq_right zero, ite_eq_left fine] at high
      linarith [hp.1.2.2.1]
    have h := compensation hp ht coarse s
    have ep : p.ε < 1 := by linarith [hp.1.2.2.2.1,Real.log_two_lt_d9]
    have small := mul_le_mul_of_nonneg_left ((le_of_not_gt high).trans ep.le) dp.le
    dsimp only [B] at *
    linarith only [h,small,dp]
  by_cases bad : p.ε < risk (P.base hp f).val T s
  · exact ⟨fun i => .inr (false,i), by intro i j e; simpa using e, fun _ => bad⟩
  have other : p.ε < risk (P.base hp (flip f)).val T s := by
    unfold B at slow
    linarith only [pair,slow,dp,bad]
  exact ⟨fun i => .inr (true,i), by intro i j e; simpa using e, fun _ => other⟩

include P in
lemma hard {δ : ℝ} (hδ : 0 < δ ∧ δ < 1/1024) (ht : T < depth p) (μ : ProbabilityMeasure (Seed p)) (hp : spec.valid p) :
    ∃ I : Instance p, ENNReal.ofReal δ ≤ (μ : Measure _) (failure I.val T) := by
  classical
  by_contra! good
  let E (a : Trial (size p)) := failure (P.trial hp a).val T
  let φ (a : Trial (size p)) := (E a).indicator (fun _ => (1:ℝ))
  have he (a) : MeasurableSet (E a) := failure_measurable _ _
  have hi (a) : Integrable (φ a) (μ : Measure _) := (integrable_const _).indicator (he a)
  have low (s : Seed p) : (size p:ℝ) ≤ ∑ a, φ a s := by
    obtain ⟨F,inj,h⟩ := P.misses hp ht s
    rw [show (size p:ℝ) = ∑ _i : Fin (size p), (1:ℝ) by simp]
    apply Finset.sum_le_sum_of_injOn F
    · exact inj.injOn
    · exact Finset.subset_univ _
    · intro i _
      exact le_of_eq (Set.indicator_of_mem (show s ∈ E (F i) from h i) (fun _ => (1:ℝ))).symm
    · intro i _ _
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have upper (a) : (∫ s, φ a s ∂(μ : Measure _)) ≤ δ := by
    have eq : φ a = (E a).indicator (1 : Seed p → ℝ) := rfl
    rw [eq, integral_indicator_one (he a), measureReal_def]
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (good (P.trial hp a)).le).trans
    rw [ENNReal.toReal_ofReal hδ.1.le]
  have avg := integral_mono (integrable_const _) (integrable_finsetSum _ fun a _ => hi a) low
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun a _ => hi a] at avg
  have bad := avg.trans (Finset.sum_le_sum fun a _ => upper a)
  rw [Finset.sum_const, Finset.card_univ, trials, nsmul_eq_mul, Nat.cast_mul] at bad
  have np : (0:ℝ) < size p := by exact_mod_cast size_pos hp
  norm_num at bad
  linarith only [bad,np,mul_lt_mul_of_pos_left hδ.2 np]

end Plan

lemma probability_lower (hp : spec.valid p) {δ : ℝ} (hδ : 0 < δ ∧ δ < 1/1024)
    (μ : ProbabilityMeasure (Seed p)) (b : Fin 1 → ℕ)
    (hb : b 0 < depth p) :
    ∃ (I : Instance p) (O : Oracle (Point p) (Point p × Bool)),
      spec.admissible p I O ∧
      let A := gd p μ
      let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
      ¬ ((A.law : Measure _).prod (O.law : Measure _)) {ω | p.ε < loss I.val (out ω)} <
        ENNReal.ofReal δ := by
  obtain ⟨P⟩ := plan_exists hp
  obtain ⟨I,hi⟩ := P.hard hδ hb μ hp
  let O : Oracle (Point p) (Point p × Bool) := { answer := fun _ q _ => answer I.val q.2 }
  have ho : spec.admissible p I O := fun _ _ _ => rfl
  exact ⟨I,O,ho,fun h => hi.not_gt ((failure_run δ I μ O ho b).mp h)⟩

end

end LongTails.Proofs.MeanLogistic
