import LongTails.Proofs.PowerMarginBackdrop

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBackdrop

open PowerMarginPrefix PowerMarginArray PowerMarginHash PowerMarginReport
  PowerMarginLogBook PowerMarginRegistry PowerMarginExposure PowerMarginTerrain PowerMarginValley
  PowerMarginSlots PowerMarginRequest PowerMarginResponse PowerMarginFields PowerMarginForest
  PowerMarginReserve PowerMarginSpin PowerMarginBand PowerMarginCargoPath

variable {d n : ℕ} {τ : ℝ}

namespace Grid

variable (B : Grid d) (Q : Request n d) (A : Space d →L[ℝ] Space d) (ht : 0 < τ) (M : Model)

lemma positive : 0 < B.R := by linarith [B.hR]

lemma amp_pos (j : B.J) : 0 < B.amp j :=
  div_pos (pow_pos (band_pos _ _) _) B.positive

noncomputable def piece (hγ : M.γ ≤ 2) (hδ : 32*M.δ ≤ 1) (j : B.J) :
    Chart.Piece (Q.chart A ht) (B.hidden Q A ht M) B.m B.g B.R (band B.l j) where
  W := {
    S := B.single Q A ht M j
    T := B.second Q A ht M j
    Z := B.aux Q A ht M j
    f := fun i t => B.tile Q A ht j i t true
    g := fun i t => B.tile Q A ht j i t false
    hf := fun i t => (Q.chart A ht).tile_small (band_pos B.l j) (B.sufficient j) B.m i t true
    hg := fun i t => (Q.chart A ht).tile_small (band_pos B.l j) (B.sufficient j) B.m i t false
    first := fun _ _ => rfl
    second := fun _ _ => rfl
    extra := fun _ _ => rfl
    hs := B.amp_pos j
    hs' := div_le_self (sq_nonneg _) B.hR
    hh := band_pos _ _
    hh' := band_le _ _
    hγ := hγ
    hδ := (mul_le_of_le_one_right (mul_nonneg (by norm_num) M.hδ.le) (band_le _ _)).trans hδ
  }
  ff _ _ := rfl
  gg _ _ := rfl
  perp := area_main j

noncomputable def cost (p k : ℕ) :=
  let L := 12*(1024*τ)*B.R
  √(n*(72*(L+(B.l+1:ℝ)*(80*L))^2*(M.δ^2*(5+32*k)))) +
    ∑ j : B.J, |L/band B.l j| * PowerMarginLimits.expense
      (B.expmt Q A ht M) (band B.l j) 20 p k

lemma vector_borel (ι : Type) [Fintype ι] : BorelSpace (EuclideanSpace ℝ ι) := inferInstance

lemma limit {p k : ℕ} (hp : n ≤ 2^p) (hk : (1/2:ℝ)^k * 4 ≤ M.γ)
    (ha : 0 < M.a) (hγ : M.γ ≤ 2) (hδ : 32*M.δ ≤ 1)
    (he : 2*(1024*τ*(4*(1/2:ℝ)^B.l)+(4*B.l+2)*(2*n+1:ℝ)^2*(4/5:ℝ)^B.m) ≤
      12*(1024*τ)*B.R*√M.γ)
    {r : ℝ} (hx : ∀ t, (finrank ℝ ((Q.panel A τ).P t n)ᗮ : ℝ) ≤ r)
    {q : Tape n → Space d} (hq : ∀ t, ‖q t‖ ≤ 1) :
    let F := B.expmt Q A ht M
    |∑ t, ∫ x, F.likelihood n t x *
      ⟪LinearMap.adjoint (main d B.J B.I).toLinearMap x,q t⟫ ∂stdGaussian B.E| ≤
      √r + (p+1)*B.cost Q A ht M p k := by
  let : BorelSpace B.E := vector_borel (Index d B.J B.I)
  have hh := Chart.limit (B.piece Q A ht M hγ hδ) hp hk ha B.hg B.positive
    (fun _ _ => rfl) (by push_cast; exact he) hx hq
  simpa only [cost,totalCost,J,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using! hh

end Grid

end LongTails.Proofs.PowerMarginBackdrop
