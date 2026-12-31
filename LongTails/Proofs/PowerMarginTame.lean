import LongTails.Proofs.PowerMarginFieldsSum
import LongTails.Proofs.PowerMarginRadius

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBackdrop

open PowerMarginPrefix PowerMarginArray PowerMarginHash PowerMarginReport
  PowerMarginLogBook PowerMarginRegistry PowerMarginExposure PowerMarginTerrain PowerMarginValley
  PowerMarginSlots PowerMarginRequest PowerMarginResponse PowerMarginFields PowerMarginForest
  PowerMarginReserve PowerMarginSpin PowerMarginBand PowerMarginCargoPath

variable {d n : ℕ} {τ : ℝ}

open PowerMarginFieldBound PowerMarginView

namespace Grid

variable (B : Grid d)

def Fit (x : B.E) :=
  ‖B.direction x‖ ∈ Set.Icc (1/3:ℝ) 2 ∧
  Good (B.smallField x) (1/256) ∧ Good (B.largeField x) (1/256)

structure Stable (B : Grid d) (k : ℕ) : Prop where
  hd : 0 < d
  hm : 1 ≤ B.m
  he : 1 ≤ entropy (Space d) k
  reach : ∀ j : B.J, 16*(2*speed B.m (band B.l j))^3 ≤ (2:ℝ)^k
  safe : ∀ j : B.J, B.amp j/√d*(64*√(entropy (Space d) k)*(2*speed B.m (band B.l j))^2) ≤
    1/(256*((B.l:ℝ)+1))
  tail : 2*(9/10:ℝ)^d + 2*((B.l:ℝ)+1)*(6*exp (-(entropy (Space d) k:ℝ))) ≤ 1/2^20

variable {B} {k : ℕ} (H : Stable B k)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma Stable.target (hd : 0 < d) (B : Grid d) :
    (stdGaussian B.E).real {x | ‖B.direction x‖ ∉ Set.Icc (1/3:ℝ) 2} ≤ 2*(9/10:ℝ)^d := by
  let : BorelSpace B.E := vector_borel (Index d B.J B.I)
  exact (image (main d B.J B.I)
    {z | ‖(√d)⁻¹ • z‖ ∉ Set.Icc (1/3:ℝ) 2}).trans (PowerMarginRadius.outside hd)

include H

lemma Stable.first :
    (stdGaussian B.E).real {x | ¬ Good (B.smallField x) (1/256)} ≤
      ((B.l:ℝ)+1)*(6*exp (-(entropy (Space d) k:ℝ))) := by
  let : BorelSpace B.E := vector_borel (Index d B.J B.I)
  let : BorelSpace (Vec B.I) := vector_borel B.I
  refine B.fields (f:=fun j x => field (atom (band B.l j)) (B.firstAt x j)) ?_ H.safe
  intro j
  let W := speed B.m (band B.l j)
  have hw : 1 ≤ W := speed_one (band_pos _ _) (band_le _ _) H.hm
  let a := atom (m:=B.m) (d:=d) (n:=B.g) (band B.l j)
  refine (image (side d B.I j true)
    {y | ¬Good (field a y) (64*√(entropy (Space d) k)*(2*W)^2)}).trans ?_
  have hu : 16*W^3 ≤ (2:ℝ)^k :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (show W ≤ 2*W by linarith) 3) (by norm_num)) (H.reach j)
  refine (measureReal_mono ?_).trans (single_tail
    (singleView (band_pos B.l j) (B.sufficient j) B.m) (atom_regular _) hw H.he hu)
  intro y hy h
  apply hy
  exact enlarge h (mul_le_mul_of_nonneg_left (by change W^2 ≤ (2*W)^2; nlinarith) (by positivity))

lemma Stable.second :
    (stdGaussian B.E).real {x | ¬ Good (B.largeField x) (1/256)} ≤
      ((B.l:ℝ)+1)*(6*exp (-(entropy (Space d) k:ℝ))) := by
  let : BorelSpace B.E := vector_borel (Index d B.J B.I)
  let : BorelSpace (Mat B.I) := vector_borel (B.I × B.I)
  refine B.fields (f:=fun j x => field (PowerMarginFields.square (band B.l j))
    (B.secondAt x j)) ?_ H.safe
  intro j
  have hw := speed_one (band_pos B.l j) (band_le _ _) H.hm
  have hh := H.reach j
  rw [two_mul] at hh ⊢
  exact (image (area d B.I j)
    {y | ¬Good (field (PowerMarginFields.square (band B.l j)) y)
      (64*√(entropy (Space d) k)*(speed B.m (band B.l j)+speed B.m (band B.l j))^2)}).trans
    (single_tail (doubleView (band_pos B.l j) (B.sufficient j) B.m)
      (square_regular _) (by linarith) H.he hh)

lemma Stable.bad : (stdGaussian B.E).real {x | ¬B.Fit x} ≤ 1/2^20 := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (Stable.target H.hd B)
      ((measureReal_union_le _ _).trans (add_le_add H.first H.second))).trans ?_))
  · intro x hx
    simp only [Set.mem_union,Set.mem_ofPred_eq]
    exact or_iff_not_imp_left.mpr fun hu => or_iff_not_imp_left.mpr fun hv =>
      fun hs => hx ⟨of_not_not hu,of_not_not hv,hs⟩
  linarith only [H.tail]

end Grid

end LongTails.Proofs.PowerMarginBackdrop
