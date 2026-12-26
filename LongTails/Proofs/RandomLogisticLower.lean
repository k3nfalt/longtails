import LongTails.Proofs.RandomLogisticCover
import LongTails.TemplateLowerBound
import Mathlib.MeasureTheory.Integral.Bochner.Set

open LongTails.Setups.RandomStartLogistic MeasureTheory OracleTemplate

namespace LongTails.Proofs.RandomLogistic

noncomputable section

variable {p : Params} {N T : ℕ}

abbrev Test (N : ℕ) := Pose × (((Unit ⊕ Bool) × Fin N) ⊕ (Bool × Fin (2*N)))

lemma count (N : ℕ) : Fintype.card (Test N) = 896*N := by
  rw [Fintype.card_prod, poses]
  simp
  ring

namespace Plan

variable (P : Plan p) (hp : spec.valid p)

def sample (i : Test (size p)) : Instance p :=
  let f := frame hp i.1
  let h := data_bounds hp
  match i.2 with
  | .inl (.inl _, _) => ⟨P.balanced f, P.balanced_valid f hp⟩
  | .inl (.inr b, _) => ⟨(P.tiny f b).rows, (P.tiny f b).valid h.1 h.2.1⟩
  | .inr (_, j) => ⟨(P.mid f j).rows, (P.mid f j).valid h.1 h.2.1⟩

lemma many (ht : T < depth p) (s : Seed p) :
    ∃ F : Fin (size p) → Test (size p), Function.Injective F ∧
      ∀ i, s ∈ failure (P.sample hp (F i)).val T := by
  classical
  obtain ⟨a,ha⟩ := orient hp s.2
  rcases P.cover (frame hp a) hp ha s.1.property ht with h|⟨b,h⟩|⟨k,hk,h⟩
  · exact ⟨fun i => (a, .inl (.inl (),i)), by intro i j e; simpa using e, fun _ => h⟩
  · exact ⟨fun i => (a, .inl (.inr b,i)), by intro i j e; simpa using e, fun _ => h⟩
  let bad (i : Fin (size p)) :=
    s.2 ∈ miss (P.mid (frame hp a) (leftIndex i)).rows s.1.val T
  let F := fun i => if bad i then (false,leftIndex i) else (true,rightIndex k hk i)
  refine ⟨fun i => (a, .inr (F i)), ?_, ?_⟩
  · intro i j hij
    have e : F i = F j := Sum.inr.inj (congrArg Prod.snd hij)
    unfold F at e
    split_ifs at e <;> simp [leftIndex,rightIndex] at e <;> exact Fin.ext e
  · intro i
    change s ∈ failure (P.sample hp (a, .inr (F i))).val T
    by_cases hb : bad i
    · rw [show F i = (false,leftIndex i) from ite_eq_left hb]
      exact hb
    · rw [show F i = (true,rightIndex k hk i) from ite_eq_right hb]
      exact (h i).resolve_left hb

include P in
lemma hard (ht : T < depth p) (μ : ProbabilityMeasure (Seed p)) (hp : spec.valid p) :
    ∃ I : Instance p, ENNReal.ofReal p.δ ≤ (μ : Measure _) (failure I.val T) := by
  classical
  by_contra! good
  let E (a : Test (size p)) := failure (P.sample hp a).val T
  let φ (a : Test (size p)) := (E a).indicator (fun _ => (1:ℝ))
  have he (a) : MeasurableSet (E a) := failure_measurable _ _
  have hi (a) : Integrable (φ a) (μ : Measure _) := (integrable_const _).indicator (he a)
  have low (s : Seed p) : (size p:ℝ) ≤ ∑ a, φ a s := by
    obtain ⟨F,inj,h⟩ := P.many hp ht s
    rw [show (size p:ℝ) = ∑ _i : Fin (size p), (1:ℝ) by simp]
    apply Finset.sum_le_sum_of_injOn F
    · exact inj.injOn
    · exact Finset.subset_univ _
    · intro i _
      exact le_of_eq (Set.indicator_of_mem (show s ∈ E (F i) from h i) (fun _ => (1:ℝ))).symm
    · intro i _ _
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have upper (a) : (∫ s, φ a s ∂(μ : Measure _)) ≤ p.δ := by
    have eq : φ a = (E a).indicator (1 : Seed p → ℝ) := rfl
    rw [eq, integral_indicator_one (he a), measureReal_def]
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (good (P.sample hp a)).le).trans
    rw [ENNReal.toReal_ofReal hp.2.2.1.le]
  have avg := integral_mono (integrable_const _) (integrable_finsetSum _ fun a _ => hi a) low
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun a _ => hi a] at avg
  have bad := avg.trans (Finset.sum_le_sum fun a _ => upper a)
  rw [Finset.sum_const, Finset.card_univ, count, nsmul_eq_mul, Nat.cast_mul] at bad
  have np : (0:ℝ) < size p := by exact_mod_cast size_pos hp
  norm_num at bad
  linarith only [bad,np,mul_lt_mul_of_pos_left hp.2.2.2 np]

end Plan

lemma lower (hp : spec.valid p) (μ : ProbabilityMeasure (Seed p)) (b : Fin 1 → ℕ)
    (hb : b 0 < depth p) :
    ∃ (I : Instance p) (O : Oracle (Point p) (Point p × Bool)),
      spec.admissible p I O ∧
      let A := gd p μ
      let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
      ¬ spec.successful p I out ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨P⟩ := plan_exists hp
  obtain ⟨I,hi⟩ := P.hard hb μ hp
  let O : Oracle (Point p) (Point p × Bool) := { answer := fun _ q _ => answer I.val q.2 }
  have ho : spec.admissible p I O := fun _ _ _ => rfl
  exact ⟨I,O,ho,fun h => hi.not_gt ((run I μ O ho b).mp h)⟩

end

end LongTails.Proofs.RandomLogistic
