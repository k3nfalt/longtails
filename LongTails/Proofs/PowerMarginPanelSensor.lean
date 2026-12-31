import LongTails.Proofs.PowerMarginPanelReady

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

variable [NeZero k] [Fintype α] [Nonempty α] (S : Session k d α)
    {P : Memory k d} {x : Point d} {X : Set (Fin k → α)}
    {m : ℕ} {B : ℝ} {f : (Fin k → α) → ℝ}
    {g : Memory k d → (Fin k → α) → ℝ}

structure Sensor where
  p : ℝ → ℝ → ℝ
  η : ℝ
  pos : 0 ≤ η
  range : ∀ a b, p a b ∈ Set.Icc (1/4:ℝ) (3/4)
  vary : ∀ a b u v, |a-u| ≤ 14*(S.σ*S.L^2) → |b-v| ≤ 14*(S.σ*S.L^2) →
    |p a b-p u v| ≤ S.δ
  stable : ∀ a b u v, |a-u| ≤ 5*S.w.u → |b-v| ≤ 5*S.w.u →
    |p a b-p u v| ≤ η

omit [NeZero k] [Fintype α] [Nonempty α] in
lemma union_bound (hh₀ : S.δ ≤ 1/4) {I J : Finset (Fin k)}
    (hi : mark S.δ I.card < 1) (hj : mark S.δ J.card < 1) :
    S.δ * 3^(I ∪ J).card ≤ 1/4 ∧
      8*(S.δ*3^(I ∪ J).card)^2 ≤ 8*S.δ^2 + mark S.δ I.card + mark S.δ J.card := by
  let l := max I.card J.card
  have h : mark S.δ l < 1 ∧ mark S.δ l ≤ mark S.δ I.card + mark S.δ J.card := by
    rcases le_total I.card J.card with he|he
    · rw [show l = J.card from max_eq_right he]
      exact ⟨hj,le_add_of_nonneg_left (mark_mem _ _).1⟩
    rw [show l = I.card from max_eq_left he]
    exact ⟨hi,le_add_of_nonneg_right (mark_mem _ _).1⟩
  have hh := mark_limit hh₀ h.1
  have he : (I ∪ J).card ≤ 2*l := by
    have := card_union_le I J
    unfold l
    omega
  have hd := S.hδ
  have ht : S.δ*3^(I ∪ J).card ≤ S.δ*3^(2*l) := by gcongr; norm_num
  exact ⟨ht.trans hh.1, le_trans (b:=8*(S.δ*3^(2*l))^2) (by gcongr)
    (by linarith only [hh.2,h.2])⟩

lemma perturb {p q a b e : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) (he : 0 ≤ e)
    (hq : |q-p| ≤ e) (ha : a ≤ 0) (hb : b ≤ 0) :
    (1+4*e)*mix p a b ≤ mix q a b := by
  obtain ⟨hl,hr⟩ := abs_le.mp hq
  have h₁ : q ≤ (1+4*e)*p := by nlinarith [hp.1]
  have h₂ : 1-q ≤ (1+4*e)*(1-p) := by nlinarith [hp.2]
  unfold mix
  rw [mul_add,←mul_assoc,←mul_assoc]
  exact add_le_add (mul_le_mul_of_nonpos_right h₁ ha) (mul_le_mul_of_nonpos_right h₂ hb)

end Session

end LongTails.Proofs.PowerMarginPanel
