import LongTails.Proofs.PowerMarginSeat
import LongTails.Proofs.PowerMarginRecode
import LongTails.Proofs.PowerMarginTolerance

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBackdrop

open PowerMarginPrefix PowerMarginArray PowerMarginHash PowerMarginReport
  PowerMarginLogBook PowerMarginRegistry PowerMarginExposure PowerMarginTerrain PowerMarginValley
  PowerMarginSlots PowerMarginRequest PowerMarginResponse PowerMarginFields PowerMarginForest
  PowerMarginReserve PowerMarginSpin PowerMarginBand PowerMarginCargoPath

variable {d n : ℕ} {τ : ℝ}

structure Grid (d : ℕ) where
  l : ℕ
  m : ℕ
  g : ℕ
  R : ℝ
  hR : 1 ≤ R
  hg : √d < (g:ℝ)*(1/2:ℝ)^l

namespace Grid

variable (B : Grid d) (Q : Request n d) (A : Space d →L[ℝ] Space d) (ht : 0 < τ) (M : Model)

abbrev I := Tags B.m d B.g
abbrev J := Fin (B.l+1)
abbrev E := Room d B.J B.I

noncomputable def amp (j : B.J) := band B.l j ^ 2/B.R

lemma sufficient (j : B.J) : √d < (B.g:ℝ)*band B.l j :=
  B.hg.trans_le (mul_le_mul_of_nonneg_left (band_min _ _) (by positivity))

noncomputable def tile (j : B.J) :=
  (Q.chart A ht).tile B.m B.g (band B.l j)

noncomputable def X (i : Fin n) (t : Tape n) :=
  (Q.chart A ht).value i t true - (Q.chart A ht).value i t false

noncomputable def Y (j : B.J) (i : Fin n) (t : Tape n) :=
  B.amp j • (B.tile Q A ht j i t true - B.tile Q A ht j i t false)

noncomputable def Z (j : B.J) (i : Fin n) (t : Tape n) :=
  B.amp j • (quad (B.tile Q A ht j i t true) - quad (B.tile Q A ht j i t false))

noncomputable def expmt : Forest n B.E where
  m := M
  v i t := PowerMarginSlots.join (X Q A ht i t) (fun j => B.Y Q A ht j i t)
    (fun j => B.Z Q A ht j i t)
  b i t := √d * (Request.foundation d A τ (Q.x i t true) -
    Request.foundation d A τ (Q.x i t false))
  hv i t u he := by
    unfold X Y Z tile
    simp_rw [Q.value_known A ht i t u he,fun j => Q.tile_known A ht B.m B.g (band B.l j) i t u he]
  hb i t u he := by dsimp only; rw [Q.past _ _ _ he]

noncomputable def hidden : Shelf (B.expmt Q A ht M) (Space d) where
  J := main d B.J B.I
  a := X Q A ht
  w _ _ := 0
  ha _ _ _ := (PowerMarginSlots.target _ _ _ _).symm
  now i t u he := by unfold X; rw [Q.value_known A ht i t u he]
  seen _ _ _ _ := rfl

noncomputable def single (j : B.J) : Shelf (B.expmt Q A ht M) (Vec B.I) where
  J := side d B.I j true
  a := B.Y Q A ht j
  w i t := price M (band B.l j) • ((1/2:ℝ) •
    (B.tile Q A ht j i t true + B.tile Q A ht j i t false))
  ha i t v := (PowerMarginSlots.strip (X Q A ht i t) (fun k => B.Y Q A ht k i t) (fun k => B.Z Q A ht k i t) j v).symm
  now i t u he := by unfold Y tile; rw [Q.tile_known A ht _ _ _ i t u he]
  seen i t u he := by dsimp only; unfold tile; rw [Q.tile_known A ht _ _ _ i t u he]

noncomputable def second (j : B.J) : Shelf (B.expmt Q A ht M) (Mat B.I) where
  J := area d B.I j
  a := B.Z Q A ht j
  w _ _ := 0
  ha i t v := (PowerMarginSlots.double (X Q A ht i t) (fun k => B.Y Q A ht k i t) (fun k => B.Z Q A ht k i t) j v).symm
  now i t u he := by unfold Z tile; rw [Q.tile_known A ht _ _ _ i t u he]
  seen _ _ _ _ := rfl

noncomputable def aux (j : B.J) : Auxiliary (B.single Q A ht M j) where
  I := side d B.I j false
  perp := free _ _ _
  pure i t v := PowerMarginSlots.clean (X Q A ht i t) (fun k => B.Y Q A ht k i t) (fun k => B.Z Q A ht k i t) j v

end Grid

end LongTails.Proofs.PowerMarginBackdrop
