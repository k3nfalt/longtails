import LongTails.Proofs.PowerMarginPanelSession
import LongTails.Proofs.PowerMarginOrbitAlert

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

variable (S : Session k d α) {P : Memory k d} {X : Set (Fin k → α)}
  {m : ℕ} {x : Point d} {J : Finset (Fin k)}

noncomputable def tag (P : Memory k d) (x : Point d) (i : Fin k) (b : α) :=
  encode S.L ⟪axis P x i,S.row i b⟫

lemma tag_error (z : Fin k → α) (i : Fin k) (hi : 0 < ‖rem P x i‖) :
    value S.L (S.tag P x i (z i)) - ⟪axis P x i,S.raw z i⟫ ∈ Set.Icc (0:ℝ) (exp (-10*S.L)) := by
  refine encode_error (by linarith [S.hL]) ?_
  rw [←S.raw_row z i]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [unit_axis _ _ _ hi,one_mul]
  exact (PiLp.norm_apply_le (S.raw z) i).trans (S.limited z)

lemma learn (h : S.knows X P m) (hf : ∀ i ∈ J, 0 < ‖rem P x i‖)
    {Y : Set (Fin k → α)} (hy : Y ⊆ X)
    (he : ∀ a ∈ Y, ∀ b ∈ Y, ∀ i ∈ J, S.tag P x i (a i) = S.tag P x i (b i)) :
    S.knows Y (store P x J) (m+1) := by
  intro a ha b hb
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  apply (h _ (hy ha) _ (hy hb)).extend (by positivity) (by positivity) hf
  intro i hi
  obtain ⟨h₁,h₂⟩ := S.tag_error a i (hf i hi)
  obtain ⟨h₃,h₄⟩ := S.tag_error b i (hf i hi)
  rw [he a ha b hb i hi] at h₁ h₂
  rw [inner_sub_right,abs_le]
  constructor <;> linarith

lemma disclose [Fintype α] [Nonempty α] (h : S.knows X P m)
    (hf : ∀ i ∈ J, 0 < ‖rem P x i‖)
    {B : ℝ} {f : (Fin k → α) → ℝ}
    (hc : ∀ Y ⊆ X, S.knows Y (store P x J) (m+1) → Fund B Y f) :
    Fund B X (fun z => f z - 36*S.L*J.card) := by
  have hi : 1 ≤ S.L := by linarith [S.hL]
  let _ : NeZero (digits S.L) := ⟨by unfold digits; omega⟩
  have hd : (Fintype.card (Fin (digits S.L)):ℝ) ≤ exp (18*S.L) := by
    rw [Fintype.card_fin]
    exact encode_cost hi
  apply Fund.uniform J (S.tag P x) hd
  · exact fun Y hy he => hc Y hy (S.learn h hf hy he)
  intro z _
  linarith

end Session

end LongTails.Proofs.PowerMarginPanel
