import LongTails.Proofs.PowerMarginPanelReady
import LongTails.Proofs.PowerMarginPanelPrediction

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

variable [NeZero k] (S : Session k d α)

structure Proposal (P : Memory k d) (x : Point d) (X : Set (Fin k → α)) where
  big : Finset (Fin k)
  b : ℝ
  small : Finset (Fin k)
  valid : ∀ z ∈ X, (Entry.mk P big b).fits S.L S.wallet.α x (S.raw z)
  can : ∀ z ∈ X, (S.B,S.raw z) ∈ permit S.wallet.D (store P x big) x small S.wallet.r
  first : ∀ i ∈ big, 0 < ‖rem P x i‖
  second : ∀ i ∈ small, 0 < ‖rem (store P x big) x i‖
  pass : mark S.δ small.card < 1 → ∀ Y ⊆ X, ∀ m : ℕ, m*exp (-10*S.L) ≤ S.w.q →
    S.knows Y (store P x big) m → S.Ready Y x small
  pay : ∀ Y ⊆ X, ∀ m : ℕ, m*exp (-10*S.L) ≤ S.w.q →
    S.knows Y (store (store P x big) x small) m → S.Ready Y x ∅

variable {P : Memory k d} {x : Point d} {X : Set (Fin k → α)}
    {v : View k}

lemma large_bid (hx : ‖x‖ ≤ 1) (hv : S.L^8 ≤ v.ties.card)
    (h₁ : ∀ z ∈ X, Accurate P x (S.raw z) S.w.u (S.s*S.L^2) v)
    (h₂ : ∀ i, v.ready i → S.w.active P x i) :
    Nonempty (S.Proposal P x X) := by
  have he (i : Fin k) (hi : v.ready i) :=
    S.ht.trans (mul_le_mul_of_nonneg_right (h₂ i hi) (exp_pos _).le)
  refine ⟨⟨v.ties,v.floorVal,∅,fun z hz => (h₁ z hz).certify hx S.upos.le
    (mul_nonneg S.spos.le (sq_nonneg _)) (S.bound z) he hv,?_,?_,by simp,?_,?_⟩⟩
  · intro z _
    simp [permit,pool,cluster]
  · intro i hi
    exact S.w.fresh.trans_le (h₂ _ (((v.mem i).mp hi).1))
  · intro _ Y hy m hm h
    exact S.is_fixed hx (fun z hz => h₁ z (hy hz)) le_rfl h hm
  intro Y hy m hm h
  exact S.is_fixed hx (fun z hz => h₁ z (hy hz)) (retained _ _ _) h hm

lemma small_bid (hx : ‖x‖ ≤ 1)
    (h₁ : ∀ z ∈ X, Accurate P x (S.raw z) S.w.u (S.σ*S.L^2) v)
    (h₂ : ∀ i, v.ready i → S.w.active P x i)
    (h₃ : ∀ z ∈ X, v.ties ⊆ S.wallet.D.find P x S.B (S.raw z)) :
    Nonempty (S.Proposal P x X) := by
  refine ⟨⟨∅,0,v.ties,fun _ _ => Or.inl rfl,?_,by simp,?_,?_,?_⟩⟩
  · intro z hz
    rw [store_nil]
    exact ⟨h₃ z hz,(h₁ z hz).together⟩
  · intro i hi
    rw [store_nil]
    exact S.w.fresh.trans_le (h₂ _ (((v.mem i).mp hi).1))
  · intro h Y hy _ _ _
    exact S.is_ready hx (fun z hz => h₁ z (hy hz)) h
  intro Y hy m hm h
  rw [store_nil] at h
  exact S.is_fixed hx (fun z hz => h₁ z (hy hz)) le_rfl h hm

end Session

end LongTails.Proofs.PowerMarginPanel
