import LongTails.Proofs.PowerMarginErosionCross
import LongTails.Proofs.PowerMarginErosionCharge

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

namespace Field
variable [Fintype ι] {R : Field ι E} {L α m s z u p C : ℝ}

variable [DecidableEq ι] {h t : ℝ}

lemma Valid.telescope (hr : R.Valid L α m s z) (hα : 0 ≤ α) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C) (ht : 0 < t)
    (hh : 0 ≤ h) (ih : ∀ J : Finset ι, ∀ v, ‖v‖ = 1 → ∀ y,
      ((R.sweep h J).condition α v y).Price α p u C)
    (J : Finset ι) (hJ : J ⊆ R.I) :
    (∫ x, R.g α p x ∂stdGaussian E)*t^u ≤
      (∫ x, (R.sweep h J).g α p x ∂stdGaussian E)*t^u +
      C*2000*((J.card:ℝ)*t+((∫ x, R.f p x ∂stdGaussian E)-
        (∫ x, (R.sweep h J).f p x ∂stdGaussian E))) := by
  induction J using Finset.induction_on with
  | empty => simp [sweep_empty]
  | @insert i J hj hprev =>
    obtain ⟨hi,hj'⟩ := insert_subset_iff.mp hJ
    have h₁ := (hr.sweep hh J).across hα hp.1 hu hC ht (ih J) (Q:=R) h i
    have h₂ := interval_cost ((R.sweep h J).light_f hp.1) ((R.sweep h (insert i J)).light_f hp.1)
      (R.strip_meas h i) (fun x => (strip_cost hi hj hh x α p).1)
    have h₃ := interval_cost ((R.sweep h J).light_g hp.1 α hr.meas)
      ((R.sweep h (insert i J)).light_g hp.1 α hr.meas)
      (R.strip_meas h i) (fun x => (strip_cost hi hj hh x α p).2)
    have h₄ := charge hC hp
      (integral_nonneg (f:=(R.sweep h J).f p) ((R.sweep h J).light_f hp.1).pos)
      (integral_nonneg (f:=(R.sweep h J).g α p) ((R.sweep h J).light_g hp.1 α hr.meas).pos)
      (show 0 ≤ t^u by positivity) ht.le h₂ h₃ h₁
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    linarith only [hprev hj',h₄]

lemma Valid.pass (hr : R.Valid L α m s z)
    (hα : α ∈ Set.Icc (exp (-L)) ((2:ℝ)^(-24:ℤ))) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C) (hL : L*u = 1) (hn : Fintype.card ι ≤ exp L)
    (hh : h ∈ Set.Icc (0:ℝ) (1/32)) (hd : h*finrank ℝ E ≤ α)
    (hc : ∀ i ∈ R.I, ‖R.a i‖/16 ≤ R.c i)
    (ih : ∀ J : Finset ι, ∀ v, ‖v‖ = 1 → ∀ y,
      ((R.sweep h J).condition α v y).Price α p u (C*exp (u/64)))
    (ih' : (R.sweep h R.I).Price α p u (C*exp (-(2^24*α)))) :
    R.Price α p u C := by
  have hf := (exp_pos _).trans_le (R.mass_f hp.1)
  have ha := (exp_pos _).le.trans hα.1
  have hn' : (R.I.card:ℝ) ≤ exp L := (Nat.cast_le.mpr (card_le_univ _)).trans hn
  have hl := (R.sweep h R.I).light_f hp.1
  refine cost hC hu hL hα hn' hf ⟨?_,?_⟩ (integral_nonneg (f:=(R.sweep h R.I).f p)
    hl.pos) ih' (hr.telescope ha hp hu (by positivity) (by positivity) hh.1 ih R.I Subset.rfl)
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) hf.le)
      (R.contract hp.1 hh hc)
  exact integral_mono hl.integrable (R.light_f hp.1).integrable (R.sweep_mono hp.1 hh.1 _)

end Field
end LongTails.Proofs.PowerMarginErosion
