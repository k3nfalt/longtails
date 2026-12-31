import LongTails.Proofs.PowerMarginPanelPower
import LongTails.Proofs.PowerMarginPanelCapacity
import LongTails.Proofs.PowerMarginPanelDebit

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open DuelingBinaryTesting

structure Wallet (k d : ℕ) where
  D : Decoder k d
  L : ℝ
  α : ℝ
  r : ℝ
  δ : ℝ
  B : Grid k d
  hL : 2^10 ≤ L

namespace Wallet

variable (W : Wallet k d) (G H I : Grid k d) (P : Memory k d)

noncomputable def fixed (xs : List (Point d)) :=
  1024*W.L^2*capacity W.L W.α G P xs + (reserve P H + reserve P I)/W.L

noncomputable def balance (xs : List (Point d)) :=
  64*W.L*log (tally W.D W.L W.δ W.r xs P (W.B,G)) + W.fixed G H I P xs

lemma pos (xs : List (Point d)) : 0 ≤ W.balance G H I P xs := by
  have hn := log_nonneg (tally_one W.D W.L W.δ W.r xs P (W.B,G))
  have hl : 0 < W.L := by linarith [W.hL]
  have h₁ := (reserve_bounds P H).1
  have h₂ := (reserve_bounds P I).1
  unfold balance fixed
  positivity

variable {G H I P} {x : Point d} {e : Entry k d} {F U J : Finset (Fin k)}

lemma spend {Q : Memory k d} (xs : List (Point d))
    (he : e.fits W.L W.α x G)
    (hp : store P x F ≤ e.P) (hq : e.nextMem x ≤ Q)
    (ht : F.card*W.L^4 + (reserve (store P x F) H + reserve (store P x F) I) ≤
      reserve P H + reserve P I) :
    W.fixed G H I Q xs + 1024*W.L^2*(F.card + (e.J.card:ℝ)) ≤ W.fixed G H I P (x::xs) := by
  have hl : 1024 ≤ W.L := by linarith [W.hL]
  have hz : 0 < W.L := by linarith
  have hh := cap_step (xs:=xs) he ((retained P x F).trans hp) hq
  have hc : (e.J.card:ℝ) + capacity W.L W.α G Q xs ≤ capacity W.L W.α G P (x::xs) := by
    exact_mod_cast hh
  have hs := hp.trans ((retained e.P x e.J).trans hq)
  have hi : (reserve Q H + reserve Q I)/W.L + 1024*W.L^2*F.card ≤
      (reserve P H + reserve P I)/W.L := by
    rw [←le_sub_iff_add_le,div_le_iff₀ hz,sub_mul,div_mul_cancel₀ _ hz.ne']
    linarith only [ht,reserve_mono hs H,reserve_mono hs I,
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (F.card:ℝ)*W.L^3)]
  unfold fixed
  linarith only [hi,mul_le_mul_of_nonneg_left hc (sq_nonneg W.L)]

end Wallet

end LongTails.Proofs.PowerMarginPanel
