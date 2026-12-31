import LongTails.Proofs.PowerMarginTax

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

open PowerMarginTally


open PowerMarginTriangle PowerMarginQuartic

variable {l : ℕ} {K G Q W B : ℝ}

variable {m : ℕ} {u : ℕ → ℝ}

noncomputable def slack (l m : ℕ) (K B : ℝ) :=
  (2*l+1)*factor l K B + B^2*(11+32*m)

noncomputable def cost (F : Forest n E) (w : ℝ) (k : Fin n) (t : Tape n) (x : E) :=
  F.m.δ * capGain F.m w * (polarity (t k)*bend (w⁻¹^2) (F.gap k t x))

noncomputable def crop (S : Shelf F V) (w r : ℝ) (k : Fin n) (t : Tape n) (x : E) :=
  if ‖S.cool k t‖ ≤ r then cost F w k t x else 0

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma cost_mild (F : Forest n E) (w : ℝ) (k : Fin n) (t : Tape n) :
    Mild (cost F w k t) :=
  (Mild.const _).mul ((Mild.const _).mul ((bend_mild (sq_nonneg _)).comp
    (show Continuous (F.gap k t) by unfold Forest.gap; fun_prop)))

omit [BorelSpace E] in
lemma crop_mild (S : Shelf F V) (w r : ℝ) (k : Fin n) (t : Tape n) :
    Mild (crop S w r k t) := by
  unfold crop
  split
  · exact cost_mild _ _ _ _
  exact Mild.const _

variable {Z} (hc : Control Z D l h K B Q) (H : Layer S h) (hw : 0 < w)
    (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) (hu : Test u)

include hc H hw hm hu

lemma Control.sliced (hr : 0 < r) (hr' : r ≤ 2*h^2) :
    |tally (record F (slice S w r)) (tap S h D) u| ≤ slack l m K B*Q^2 := by
  have hs := H.strip hr hr' hw
  have hh := H.diff hm (by positivity : 0 ≤ 656*h^2) hc.hb hc.hf hu (slice_mild S w r)
    (arc_mild Z w r) (excess Z hs)
  have ht := hc.tally_bound hs hu
  have hb : B^2*(656*h^2)*(n*(F.m.δ^2*(11+32*m))) ≤ B^2*(11+32*m)*Q^2 := by
    have hh' : 656*h^2*((n:ℝ)*F.m.δ^2) ≤ Q^2 := by
      apply le_trans _ hc.hn
      unfold price
      nlinarith [show 0 ≤ (n:ℝ)*h^2*F.m.δ^2 by positivity]
    convert mul_le_mul_of_nonneg_left hh' (show 0 ≤ B^2*(11+32*(m:ℝ)) by positivity) using 1
    ring
  unfold bill at ht
  unfold record at *
  unfold slack
  have hh' := (abs_sub_abs_le_abs_sub _ _).trans (hh.trans hb)
  linarith only [hh',ht]

lemma split_crop (hr : 0 < r) (hr' : r ≤ 2*h^2) (hr'' : F.m.γ < r) :
    |tally (record F (crop S w r)) (tap S h D) u| ≤ slack l m K B*Q^2 +
      |tally (record F (crop S w (r/2))) (tap S h D) u| := by
  have he (k : Fin n) (t : Tape n) (x : E) :
      crop S w r k t x = slice S w r k t x + crop S w (r/2) k t x := by
    unfold crop slice active cost
    simp only [hr''.not_ge,or_false]
    by_cases hl : ‖S.cool k t‖ ≤ r/2
    · simp [hl,hl.trans (show r/2 ≤ r by linarith),not_lt.mpr hl]
    simp [hl,lt_of_not_ge hl]
  have hi (k : Fin n) (t : Tape n) : record F (crop S w r) k t =
      record F (slice S w r) k t + record F (crop S w (r/2)) k t := by
    unfold record
    simp_rw [he,mul_add]
    exact integral_add (weighted F (slice_mild S w r k t).int n le_rfl t)
      (weighted F (crop_mild S w (r/2) k t).int n le_rfl t)
  unfold tally
  simp_rw [hi,add_mul,sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (hc.sliced H hw hm hu hr hr') le_rfl)

end LongTails.Proofs.PowerMarginBand
open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

open PowerMarginTally


open PowerMarginTriangle PowerMarginQuartic

variable {l : ℕ} {K G Q W B : ℝ}

variable {m : ℕ} {u : ℕ → ℝ} {Z} (hc : Control Z D l h K B Q) (H : Layer S h)
  (hw : 0 < w) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ) (hu : Test u)

include hc H hw hm hu

lemma Control.sweep (j : ℕ) (hr : 0 < r) (hr' : r ≤ 2*h^2)
    (hj : (1/2:ℝ)^j * r ≤ F.m.γ) :
    |tally (record F (crop S w r)) (tap S h D) u| ≤ ((j:ℝ)+1)*(slack l m K B*Q^2) := by
  have hh := hc.sliced H hw hm hu hr hr'
  have hb := (abs_nonneg _).trans hh
  have heq (r : ℝ) (hh : r ≤ F.m.γ) : crop S w r = slice S w r := by
    funext k t x; simp [crop,cost,slice,active,hh]
  induction j generalizing r with
  | zero =>
    simp only [pow_zero,one_mul] at hj
    rw [heq _ hj,Nat.cast_zero,zero_add,one_mul]; exact hh
  | succ j ih =>
    have he : (↑(j+1):ℝ)+1 = 1+((j:ℝ)+1) := by push_cast; ring
    rw [he,add_mul,one_mul]
    rcases le_or_gt r F.m.γ with hc'|hc'
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [heq _ hc']; exact hh
    have hl := hc.sliced H hw hm hu (r:=r/2) (by positivity) (by linarith)
    refine (split_crop hc H hw hm hu hr hr' hc').trans (add_le_add le_rfl ?_)
    refine ih (r:=r/2) (by positivity) (by linarith) ?_ hl
    rw [pow_succ] at hj
    linarith

lemma Control.full :
    |tally (record F (cost F w)) (tap S h D) u| ≤ (m+1)*(slack l m K B*Q^2) := by
  have hp : 0 < 2*h^2 := by have := H.hh; positivity
  have ht : 2*h^2 ≤ 4 := by nlinarith [H.hh,H.hh']
  have hh := hc.sweep H hw hm hu m hp le_rfl
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans hm)
  have he : crop S w (2*h^2) = cost F w := by
    funext k t x
    rw [crop,ite_eq_left (H.length _ _)]
  rwa [he] at hh

end LongTails.Proofs.PowerMarginBand
