import LongTails.Proofs.PowerMarginMixer

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginArray

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking
  PowerMarginDual PowerMarginSpin PowerMarginBand PowerMarginTriangle


open PowerMarginOverhang PowerMarginLimits PowerMarginResponse PowerMarginSignal

variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} {F : Forest n E}
  {h s : ℝ}

open PowerMarginHash PowerMarginSigns PowerMarginReport

variable {d : ℕ} {A : Duo F ι h s} {U : Shelf F (Space d)}

variable {α : Type} [Fintype α] [Nonempty α] {H a : α → ℝ} {L : ℝ}
  {W : ∀ j, Duo F ι (H j) (a j)} (C : ∀ j, Cargo (W j) U)

variable (P : Screen n (Space d)) {i : Fin n} {t : Tape n}

noncomputable def aim (L : ℝ) (i : Fin n) (t : Tape n) :=
  ∑ j, (L/H j) • (C j).predicted i t

lemma residual_cost (hl : 0 ≤ L)
    (ha : ‖proj (P.P t) (i.val+1) (U.a i t - aim C L i t)‖ ≤ L*√F.m.γ) :
    ∃ r, 0 < r ∧ r ≤ 4 ∧
      ‖(bundle C L).gap P i t‖^2 ≤ (L+Fintype.card α*(80*L))^2*r ∧
      (r ≤ F.m.γ ∨ ∃ u, (F.post i i.isLt.le t).Calm u ∧ r ≤ ⟪F.v i t,u⟫) := by
  obtain ⟨j⟩ := ‹Nonempty α›
  obtain ⟨r,hr,hr',hx,hv⟩ := witness W i t (W j).hγ
  have hn := F.m.hγ.trans_le hr
  refine ⟨r,hn,hr',?_,hv⟩
  have hh : ‖aim C L i t - (bundle C L).carried i t (F.v i t)‖ ≤
      (Fintype.card α:ℝ)*(80*L*√r) := by
    rw [aim,bundle,Shift.contents,←sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    exact (sum_le_sum (s:=univ) (fun k _ => (C k).scaled hl i t (hx k))).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  rw [←sq_sqrt hn.le,←mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Shift.gap,← sub_add_sub_cancel (U.a i t) (aim C L i t),map_add]
  apply (norm_add_le _ _).trans
  refine (add_le_add (ha.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hr) hl))
    ((PowerMarginDrops.small _ _ _).trans hh)).trans_eq ?_
  ring

noncomputable def totalCost (_W : ∀ j, Duo F ι (H j) (a j)) (L : ℝ) (l m : ℕ) :=
  √(n*(72*(L+Fintype.card α*(80*L))^2*(F.m.δ^2*(5+32*m)))) +
    ∑ j, |L/H j| * expense F (H j) 20 l m

lemma total {l m : ℕ} (hl : 0 ≤ L) (ha : 0 < F.m.a)
    (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) (hn : n ≤ 2^l)
    (hx : ∀ i : Fin n, ∀ t, ‖proj (P.P t) (i.val+1) (U.a i t - aim C L i t)‖ ≤ L*√F.m.γ)
    {r : ℝ} (hr : ∀ t, (finrank ℝ (P.P t n)ᗮ : ℝ) ≤ r)
    {q : Tape n → Space d} (hq : ∀ t, ‖q t‖ ≤ 1) :
    |∑ t, ∫ x, F.likelihood n t x * ⟪latent U x,q t⟫ ∂stdGaussian E| ≤
      √r + (l+1)*totalCost W L l m := by
  exact (bundle C L).align P hn hr ((bundle C L).estimate P (sq_nonneg _) hm
    (fun i t => residual_cost C P hl (hx i t))
    (Shift.collective _ _ (fun j => (C j).bill ha hm hn))) hq

end LongTails.Proofs.PowerMarginArray
