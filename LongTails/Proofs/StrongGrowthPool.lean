import LongTails.Proofs.StrongGrowthSelection
import LongTails.Proofs.StrongGrowthExecution
import LongTails.Proofs.StrongGrowthDescent
import LongTails.Proofs.HighProbabilityUpperAssembly

open MeasureTheory

noncomputable section

namespace LongTails.Proofs.StrongGrowthPool

open LongTails.Algorithms.StrongGrowthConfidence
open StrongGrowthExecution StrongGrowthDescent StrongGrowthSelection HighProbabilityUpperAssembly

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Type}

def limit (s : Schedule) (w : ℝ) := max (s.n : ℝ) (s.size * Real.exp (-w))

omit [InnerProductSpace ℝ E] in
lemma supply {s : Schedule} (hn : 2 ≤ s.n) (hε : 0 < s.ε) {w : ℝ} (hw : 1 ≤ w)
    (G : ℕ → E) (v : ℕ → E)
    (hs : ∑ t ∈ Finset.range s.rounds, ‖G t‖ / s.ε ≤ (s.n : ℝ) ^ 2 / 16)
    (hb : ∑ t ∈ Finset.range s.rounds,
      (if (‖G t‖ + s.ε / 64) / 16 < ‖v t - G t‖ then (1 : ℝ) else 0) < limit s w) :
    s.size ≤ (Finset.univ.filter (fun i : Fin s.rounds => decide (‖v i‖ ≤ s.ε / 4) = true)).card ∧
    ((Finset.univ.filter (fun i : Fin s.rounds =>
      (‖G i‖ + s.ε / 64) / 16 < ‖v i - G i‖)).card : ℝ) < limit s w := by
  let a := fun t => ‖G t‖ / s.ε
  let U := Finset.univ.filter (fun i : Fin s.rounds => 1 / 8 < a i)
  let V := Finset.univ.filter (fun i : Fin s.rounds =>
    (‖G i‖ + s.ε / 64) / 16 < ‖v i - G i‖)
  let W := Finset.univ.filter (fun i : Fin s.rounds => decide (‖v i‖ ≤ s.ε / 4) = true)
  have hv : (V.card : ℝ) < limit s w := by
    unfold V
    rw [card_fin_filter s.rounds (fun t => (‖G t‖ + s.ε / 64) / 16 < ‖v t - G t‖)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hb
    exact hb
  refine ⟨?_, hv⟩
  have hu : 2 * U.card ≤ s.size := by
    have h := (HighProbabilityDescent.count_large a (fun _ => by unfold a; positivity)
      (1 / 8) s.rounds).trans hs
    rw [← card_fin_filter] at h
    change 1 / 8 * (U.card : ℝ) ≤ _ at h
    unfold Schedule.size
    exact_mod_cast (show 2 * (U.card : ℝ) ≤ (s.n : ℝ) * s.n by nlinarith)
  have hv' : 2 * V.card ≤ s.size := by
    have hh : Real.exp (-w) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp w])
    have hl : limit s w ≤ s.size / (2 : ℝ) := by
      apply max_le
      · unfold Schedule.size
        push_cast
        nlinarith [show (2 : ℝ) ≤ s.n by exact_mod_cast hn]
      · linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg s.size)]
    exact_mod_cast (show 2 * (V.card : ℝ) ≤ s.size by linarith)
  have hsub : Finset.univ ⊆ W ∪ (U ∪ V) := by
    intro i hi
    by_cases hh : i ∈ U ∪ V
    · exact Finset.mem_union_right _ hh
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, decide_eq_true ?_⟩)
    simp only [U, V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt, a] at hh
    have h₁ := (div_le_iff₀ hε).mp hh.1
    linarith [hh.2, norm_le_norm_sub_add (v i) (G i)]
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  change 2 * s.size ≤ W.card + (U ∪ V).card at h
  have := Finset.card_union_le U V
  change s.size ≤ W.card
  omega

lemma pool_failure {s : Schedule} (hn : 2 ≤ s.n) (hε : 0 < s.ε) {w : ℝ} (hw : 1 ≤ w)
    (g : E → Ω → E) (x : E) (z : Train s Ω) (G : E → E)
    (hs : ∑ t ∈ Finset.range s.rounds, ‖G (point s g x z t)‖ / s.ε ≤ (s.n : ℝ) ^ 2 / 16)
    (hb : ∑ t ∈ Finset.range s.rounds,
      (if (‖G (point s g x z t)‖ + s.ε / 64) / 16 <
        ‖value s g x z t - G (point s g x z t)‖ then (1 : ℝ) else 0) < limit s w) :
    (s.law : Measure s.Seed).real {τ | ¬ ∃ i, ‖G (pool s g x z τ i)‖ ≤ s.ε / 2} ≤
      Real.exp (-(s.n * w)) := by
  let u := fun t => G (point s g x z t)
  let v := value s g x z
  obtain ⟨ha, hc⟩ := supply hn hε hw u v hs hb
  let B := fun i : Fin s.rounds => (‖u i‖ + s.ε / 64) / 16 < ‖v i - u i‖
  refine le_trans (measureReal_mono ?_) (missed s (a := flags s g x z) ha B w hc)
  intro τ hτ i
  let j := s.slot (flags s g x z) (s.rank τ i)
  have h₁ : ‖v j‖ ≤ s.ε / 4 := of_decide_eq_true
    ((slots s (a := flags s g x z) ha).2 (s.rank τ i))
  by_contra! hh
  change ¬ (‖u j‖ + s.ε / 64) / 16 < ‖v j - u j‖ at hh
  refine hτ ⟨i, ?_⟩
  change ‖u j‖ ≤ _
  have h := norm_le_norm_sub_add (u j) (v j)
  rw [norm_sub_rev] at h
  linarith

end LongTails.Proofs.StrongGrowthPool
