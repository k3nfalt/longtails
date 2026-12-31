import LongTails.Proofs.PowerMarginMagnitude
import LongTails.Proofs.PowerMarginPolynomial

open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginTariffs

open PowerMarginLimits PowerMarginResponse PowerMarginForest PowerMarginBand PowerMarginAxle

variable {L K B h D : ℝ} {l n : ℕ}

variable {E : Type}
  (F : Forest n E) {x : ℝ}

structure Bounds (F : Forest n E) (h L : ℝ) (l : ℕ) : Prop where
  hL : 1 ≤ L
  hl : (l:ℝ) ≤ 64*L
  hs : 0 < h
  hγ : F.m.γ ≤ 1
  hδ : F.m.δ ≤ 1
  hn : (n:ℝ) ≤ exp (512*L)
  hg : F.m.γ⁻¹ ≤ exp (512*L)
  hp : (price F.m h)⁻¹ ≤ exp (512*L)

variable {F}

lemma Bounds.ceiling (H : Bounds F h L l) :
    let B := 2*((l:ℝ)+2)*20
    0 ≤ logs F B h ∧ logs F B h ≤ 2^20*L := by
  intro B
  let x := exp (512*L)
  have hx : 32 ≤ x := by unfold x; linarith only [H.hL,add_one_le_exp (512*L)]
  have hs := steep_le F hx H.hn H.hγ H.hg H.hδ
  have hb : B ≤ x := by
    have ha : B ≤ 8*(512*L) := by unfold B; linarith only [H.hL,H.hl]
    have ht := pow_le_pow_left₀
      (show 0 ≤ 1+256*L by linarith [H.hL])
      (show 1+256*L ≤ exp (256*L) by linarith [add_one_le_exp (256*L)]) 2
    unfold x
    rw [show 512*L = 256*L+256*L by ring,exp_add,←sq]
    nlinarith only [ht,ha,H.hL,mul_le_mul_of_nonneg_right H.hL
      (by linarith [H.hL] : 0 ≤ L)]
  have hl := light_le F hx H.hn hs (by unfold B; positivity) hb
  have hz : 0 < price F.m h := by
    have := H.hs
    have := F.m.hδ
    unfold price
    positivity
  have hu := PowerMarginTariffs.power_le hx H.hn hz H.hp hl
  have hg : 0 ≤ lightCost F B := by unfold lightCost; positivity
  have he : 1 ≤ power n (price F.m h) (lightCost F B) := by
    unfold power; exact le_add_of_nonneg_right (by positivity)
  refine ⟨log_nonneg (one_le_pow₀ he),?_⟩
  refine (log_le_log (by positivity) (pow_le_pow_left₀ (zero_le_one.trans he) hu 2)).trans ?_
  rw [Real.log_pow,Real.log_pow,show log x = 512*L from log_exp _]
  push_cast
  linarith only [H.hL]

set_option maxRecDepth 2000 in
lemma Bounds.expense_le (H : Bounds F h L l) :
    expense F h 20 l l ≤ 2^110*L^7*√n*F.m.δ*h := by
  let B := 2*((l:ℝ)+2)*20
  have hb : 0 ≤ B := by unfold B; positivity
  have hu : B ≤ 2^12*L := by unfold B; linarith only [H.hL,H.hl]
  have hh := angle H.hL H.hl H.ceiling.1 H.ceiling.2 hb hu
  have hp := count (n:=n) F.m H.hs H.hL H.hl hb hu
  have hz : 0 ≤ sizeBound l l n F.m h B := by unfold sizeBound; dsimp only; positivity
  have hd := F.m.hδ
  have ht := H.hs
  have h₀ : 0 < L := by linarith [H.hL]
  unfold expense
  dsimp only
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (mul_le_mul hh (pow_le_pow_left₀ hz hp 2) (sq_nonneg _) (by positivity)).trans ?_
  simp only [mul_pow,sq_sqrt h₀.le]
  ring_nf
  gcongr
  norm_num

end LongTails.Proofs.PowerMarginTariffs
