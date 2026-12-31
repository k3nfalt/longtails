import LongTails.Proofs.PowerMarginPanelAccount

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open DuelingBinaryTesting PowerMarginOrbit

lemma store_union (P : Memory k d) (x : Point d) (F J : Finset (Fin k)) :
    store P x (F ∪ J) = store (store P x F) x J := by
  funext i
  by_cases hf : i ∈ F <;> by_cases hj : i ∈ J <;> simp [store,hf,hj]

namespace Wallet

variable {W : Wallet k d} {G H I : Grid k d} {P : Memory k d}
    {x : Point d} {e : Entry k d} {F J : Finset (Fin k)}

lemma allot (xs : List (Point d)) (he : e.fits W.L W.α x G)
    (hp : store P x F = e.P)
    (ht : F.card*W.L^4 + (reserve (store P x F) H + reserve (store P x F) I) ≤
      reserve P H + reserve P I)
    (hj : (W.B,G) ∈ permit W.D (e.nextMem x) x J W.r) :
    let q := mark W.δ J.card
    let Y := e.nextMem x
    mix q (W.balance G H I (store Y x J) xs + 36*W.L*J.card)
      (W.balance G H I Y xs + q) + 38*W.L*(F.card+(e.J.card:ℝ)) ≤
      W.balance G H I P (x::xs) := by
  intro q Y
  have hl : 1024 ≤ W.L := by linarith [W.hL]
  have hz : 0 < W.L := by linarith
  have h₁ := W.spend (H:=H) (I:=I) xs he hp.le (retained Y x J) ht
  have h₂ := W.spend (H:=H) (I:=I) xs he hp.le (le_refl Y) ht
  have hq : q ∈ Set.Icc (0:ℝ) 1 := mark_mem _ _
  have hd : store P x (F ∪ e.J) = Y := by rw [store_union,hp]; rfl
  have h₃ := debit W.D W.L W.δ W.r xs P x (W.B,G) (F ∪ e.J) (J:=J) (by rwa [hd])
  rw [hd] at h₃
  have hu : ((F ∪ e.J).card:ℝ) ≤ F.card+(e.J.card:ℝ) := by exact_mod_cast card_union_le F e.J
  have h₄ := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ W.L^2)
  have h₅ := mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ W.L*(F.card+(e.J.card:ℝ)))
  have hm : q ≤ 28*W.L*J.card*q := by
    by_cases hj' : J = ∅
    · simp [q,hj',mark]
    have hc : (1:ℝ) ≤ J.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hj')
    exact le_mul_of_one_le_left hq.1 (by nlinarith)
  have h₆ := mul_le_mul_of_nonneg_left h₁ hq.1
  have h₇ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hq.2)
  have h₈ := mul_le_mul_of_nonneg_left h₃ hz.le
  have h₉ : 0 ≤ W.L*(F.card+(e.J.card:ℝ)) := by positivity
  unfold balance mix
  unfold mix at h₈
  dsimp only [q] at *
  linarith only [h₆,h₇,h₈,h₄,h₅,h₉,hm,sq_nonneg (mark W.δ J.card)]

end Wallet

end LongTails.Proofs.PowerMarginPanel
