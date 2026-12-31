import LongTails.Proofs.PowerMarginBaseFare
import LongTails.Proofs.PowerMarginFare
import LongTails.Proofs.PowerMarginSafeguard
import LongTails.Proofs.PowerMarginEngage

open Real Finset

namespace LongTails.Proofs.PowerMarginSchedule

open PowerMarginJet PowerMarginMoment PowerMarginFields PowerMarginCargoPath
  PowerMarginHash PowerMarginView

variable {d n l : ℕ} {D L τ : ℝ}

namespace Window

variable (W : Window D L d n l)
include W

open PowerMarginTariffs PowerMarginResponse PowerMarginBand PowerMarginForest
  PowerMarginLimits
open PowerMarginBackdrop PowerMarginRequest

set_option maxRecDepth 3000 in
lemma total {E : Type} (F : Forest n E) (hγ : F.m.γ = 4*(1/2:ℝ)^l)
    (hδ : F.m.δ ≤ 1) (hd : D⁻¹^3 ≤ F.m.δ) {R : ℝ} (hr : 0 < R) :
    (∑ j : Fin (l+1), |R/band l j| * expense F (band l j) 20 l l) ≤
      ((l:ℝ)+1)*(2^110*L^7*√n*F.m.δ*R) := by
  refine le_trans (b := ∑ _ : Fin (l+1), 2^110*L^7*√n*F.m.δ*R) (sum_le_sum ?_) (by simp)
  intro j _
  have hh := band_pos l j
  refine (mul_le_mul_of_nonneg_left (W.fare F hγ hδ hd j).expense_le (abs_nonneg _)).trans_eq ?_
  rw [abs_of_pos (by positivity)]
  field_simp

lemma combine {R δ : ℝ} (hr : R = 12*(1024*τ)*radius L)
    (hd : 0 < δ) (hτ : 0 < τ) :
    (l+1:ℝ)*(2^30*L^2*√n*δ*R+((l:ℝ)+1)*(2^110*L^7*√n*δ*R)) ≤
      2^250*C^2*L^14*√L*√n*δ*τ := by
  have hL := zero_lt_one.trans_le W.size
  have hc := zero_lt_one.trans_le Cpos
  have hl : (l:ℝ)+1 ≤ 65*L := by linarith only [W.finish,W.size]
  have hu : L^2 ≤ L^8 := pow_le_pow_right₀ W.size (by decide)
  have he : 0 < R := by rw [hr,radius]; positivity
  calc
    _ ≤ (65*L)*(2^30*L^8*√n*δ*R+65*L*(2^110*L^7*√n*δ*R)) := by gcongr
    _ ≤ _ := by
      rw [hr,radius]
      ring_nf
      gcongr
      norm_num

set_option maxRecDepth 3000 in
lemma charge (B : Grid d) (Q : Request n d) (A : Space d →L[ℝ] Space d)
    (ht : 0 < τ) (M : Model) (hl : B.l = l) (hr : B.R = radius L)
    (hγ : M.γ = 4*(1/2:ℝ)^l) (hδ : M.δ ≤ 1) (hd : D⁻¹^3 ≤ M.δ)
    (h : n*M.δ^2*τ^2 ≤ D/(2^606*C^4*L^29)) :
    √(↑(d/2^16:ℕ) : ℝ)+(l+1:ℝ)*B.cost Q A ht M l l ≤ √d/32 := by
  subst l
  let R := 12*(1024*τ)*B.R
  have hR : 0 < R := by have := B.positive; unfold R; positivity
  have he := W.total (B.expmt Q A ht M) hγ hδ hd hR
  have hb := W.basic hR M.hδ
  have hh := W.combine (R:=R) (by unfold R; rw [hr]) M.hδ ht
  have hu := (mul_le_mul_of_nonneg_left (add_le_add hb he)
    (show (0:ℝ) ≤ B.l+1 by positivity)).trans (hh.trans (W.short M.hδ ht h))
  exact (add_le_add rank_high hu).trans (by linarith only [sqrt_nonneg (d:ℝ)])

end Window

end LongTails.Proofs.PowerMarginSchedule
