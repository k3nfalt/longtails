import LongTails.Proofs.PowerMarginPanelPast
import LongTails.Proofs.PowerMarginPanelWeights

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginErosion

variable {Ω : Type} [MeasurableSpace Ω]

lemma light_sum {ι : Type} [Fintype ι] {f : ι → Ω → ℝ} (h : ∀ i, Light (f i)) :
    Light (fun p => ∑ i, f i p) := by
  choose C hc using fun i => (h i).bound
  exact ⟨Finset.measurable_fun_sum _ (fun i _ => (h i).meas),
    fun p => sum_nonneg fun i _ => (h i).pos p,∑ i, C i,fun p => sum_le_sum fun i _ => hc i p⟩

lemma light_scale {c : ℝ} {f : Ω → ℝ} (hc : 0 ≤ c) (hf : Light f) :
    Light (fun p => c*f p) := by
  obtain ⟨C,h⟩ := hf.bound
  exact ⟨hf.meas.const_mul _,fun p => mul_nonneg hc (hf.pos p),c*C,
    fun p => mul_le_mul_of_nonneg_left (h p) hc⟩

lemma light_times {f g : Ω → ℝ} (hf : Light f) (hg : Light g) :
    Light (fun p => f p*g p) := by
  obtain ⟨C,h⟩ := hf.bound
  obtain ⟨E,e⟩ := hg.bound
  exact ⟨hf.meas.mul hg.meas,fun p => mul_nonneg (hf.pos p) (hg.pos p),C*E,
    fun p => mul_le_mul (h p) (e p) (hg.pos p) ((hf.pos p).trans (h p))⟩

variable (D : Decoder k d) (L δ r : ℝ)

noncomputable def tally :
    List (Point d) → Memory k d → Grid k d × Grid k d → ℝ
  | [], _, _ => 1
  | x::xs, P, p =>
    ∑ U : Finset (Fin k), penalty L U *
      ∑ J : Finset (Fin k), weight δ J *
        (permit D (store P x U) x J r).indicator
          (tally xs (store (store P x U) x J)) p

lemma tally_light (xs : List (Point d)) (P : Memory k d) : Light (tally D L δ r xs P) := by
  induction xs generalizing P with
  | nil =>
    simp only [tally]
    exact ⟨measurable_const,fun _ => zero_le_one,1,fun _ => le_rfl⟩
  | cons x xs ih =>
    simp only [tally]
    exact light_sum fun U => light_scale (by unfold penalty; positivity)
      (light_sum fun J => light_scale (weight_nn _ J)
        (mask (ih _) (permit_meas _ _ _ _ _)))

lemma tally_one (xs : List (Point d)) (P : Memory k d) (p : Grid k d × Grid k d) :
    1 ≤ tally D L δ r xs P p := by
  induction xs generalizing P with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [tally]
    have h (Q : Memory k d) (J : Finset (Fin k)) :
        0 ≤ weight δ J * (permit D Q x J r).indicator
          (tally D L δ r xs (store Q x J)) p :=
      mul_nonneg (weight_nn _ _) (Set.indicator_nonneg (fun q _ => (tally_light _ _ _ _ _ _).pos q) _)
    refine le_trans ?_ (single_le_sum (fun U _ =>
      mul_nonneg (by unfold penalty; positivity) (sum_nonneg fun J _ => h _ J)) (mem_univ ∅))
    rw [show penalty L (∅ : Finset (Fin k)) = 1 by simp [penalty],one_mul]
    refine le_trans ?_ (single_le_sum (fun J _ => h _ J) (mem_univ ∅))
    rw [Set.indicator_of_mem (by simp [permit,pool,cluster]),weight,ite_eq_left rfl,one_mul]
    exact ih _

end LongTails.Proofs.PowerMarginPanel
