import LongTails.Proofs.PowerMarginLabels

open MeasureTheory OracleTemplate
open scoped unitInterval RealInnerProductSpace
open LongTails.Proofs.HeavyTailedProductProcess

namespace LongTails.Proofs.PowerMarginPayout

open DuelingBinaryTesting DuelingTestingExecution

variable {S : Type}

noncomputable def payoff (step : S → Bool → S) (p : S → ℝ) (g : S → ℝ) : ℕ → S → ℝ
  | 0,s => g s
  | n+1,s => mix (p s) (payoff step p g n (step s true)) (payoff step p g n (step s false))

lemma small (step : S → Bool → S) (p : S → ℝ) (g : S → ℝ) {b : ℝ}
    (hp : ∀ t, p t ∈ Set.Icc 0 1) (hg : ∀ t, |g t| ≤ b)
    (n : ℕ) (s : S) : |payoff step p g n s| ≤ b := by
  induction n generalizing s with
  | zero => exact hg _
  | succ n ih =>
    rw [payoff,mix]
    apply (abs_add_le _ _).trans
    have h := sub_nonneg.mpr (hp s).2
    rw [abs_mul,abs_mul,abs_of_nonneg (hp s).1,abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_left (ih (step s true)) (hp s).1,
      mul_le_mul_of_nonneg_left (ih (step s false)) h]

noncomputable def path (step : S → Bool → S) (p : S → I) (g : S → ℝ) :
    ℕ → S → (ℕ → I) → ℝ
  | 0, s, _ => g s
  | n+1, s, ξ => path step p g n (step s (bit (p s) (ξ 0))) (fun k => ξ (k+1))

lemma path_bound (step : S → Bool → S) (p : S → I) (g : S → ℝ) {b : ℝ}
    (hg : ∀ t, |g t| ≤ b) (n : ℕ) (s : S) :
    (∀ ξ, |path step p g n s ξ| ≤ b) ∧ Measurable (path step p g n s) ∧
    (∫ ξ, path step p g n s ξ ∂(uniforms : Measure _)) =
      payoff step (fun t => (p t : ℝ)) g n s := by
  classical
  induction n generalizing s with
  | zero => exact ⟨fun _ => hg _,measurable_const,by simp [path,payoff]⟩
  | succ n ih =>
    let F := fun (z : I × (ℕ → I)) => path step p g n (step s (bit (p s) z.1)) z.2
    have hF : Measurable F := by
      convert ((ih (step s true)).2.1.comp measurable_snd).ite
        (measurableSet_le measurable_fst (measurable_const (a := p s)))
        ((ih (step s false)).2.1.comp measurable_snd) using 1
      funext z
      by_cases h : z.1 ≤ p s <;> simp [F, bit, h]
      all_goals infer_instance
    have hi : Integrable F ((volume : Measure I).prod (uniforms : Measure _)) :=
      Integrable.of_bound hF.aestronglyMeasurable b (Filter.Eventually.of_forall fun z =>
        (ih (step s (bit (p s) z.1))).1 z.2)
    have hsplit : MeasurePreserving (fun ξ : ℕ → I => (ξ 0,fun k => ξ (k+1)))
        (uniforms : Measure _) ((volume : Measure I).prod (uniforms : Measure _)) :=
      head_tail_preserving (volume : Measure I)
    refine ⟨fun ξ => (ih (step s (bit (p s) (ξ 0)))).1 (fun k => ξ (k+1)),hF.comp hsplit.measurable,?_⟩
    have he := integral_map (μ := (uniforms : Measure _)) hsplit.measurable.aemeasurable hF.aestronglyMeasurable
    rw [hsplit.map_eq] at he
    change (∫ ξ : ℕ → I, F (ξ 0, fun k => ξ (k+1)) ∂(uniforms : Measure (ℕ → I))) = _
    rw [← he, integral_prod _ hi,payoff,← integral_bit]
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [F]
    rw [(ih _).2.2]
    cases bit (p s) v <;> rfl

lemma payment {Q Y : Type} (A : Algorithm Q Bool Y) (p : Q → I) (g : Y → ℝ)
    {b : ℝ} (hg : ∀ t, |g t| ≤ b) (n : ℕ) (seed : A.Seed) :
    (∫ ξ : ℕ → I, g (execute (oracle p) A (fun _ => n) seed ξ) ∂(uniforms : Measure _)) =
    payoff A.update (fun s => (p (A.query s).2 : ℝ)) (fun s => g (A.output s)) n (A.initial seed) := by
  rw [← (path_bound A.update (fun s => p (A.query s).2) _ (fun s => hg (A.output s)) n (A.initial seed)).2.2]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [execute_indexed_of_answer (oracle p) A n seed ξ
    (fun k q => bit (p q.2) (ξ k)) (by intros; rfl)]
  let advance := fun sc : A.State × ℕ => (A.update sc.1 (bit (p (A.query sc.1).2) (ξ sc.2)), sc.2+1)
  have he (N : ℕ) (s : A.State) (i : ℕ) :
      g (A.output ((advance^[N]) (s,i)).1) =
      path A.update (fun s => p (A.query s).2) (fun s => g (A.output s)) N s (fun k => ξ (k+i)) := by
    induction N generalizing s i with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply,path]
      simpa [advance,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (advance (s,i)).1 (i+1)
  simpa using he n (A.initial seed) 0

end LongTails.Proofs.PowerMarginPayout
