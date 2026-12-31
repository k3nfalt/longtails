import LongTails.Proofs.PowerMarginPiece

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

open PowerMarginMesh PowerMarginFields PowerMarginView PowerMarginCargoPath

variable {m g b l : ℕ} [NeZero b] {R L : ℝ}

namespace Chart

variable {G : Chart n b d L}

variable (D : ∀ j : Fin (l+1), Piece G U m g R (band l j))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma tolerate (hg : √d < (g:ℝ)*(1/2:ℝ)^l) (hr : 0 < R)
    (hu : ∀ i t, U.a i t = G.value i t true - G.value i t false)
    (he : 2*(L*(4*(1/2:ℝ)^l)+(4*l+2)*(b:ℝ)^2*(4/5:ℝ)^m) ≤ 12*L*R*√F.m.γ)
    (i : Fin n) (t : Tape n) :
    ‖proj (G.P.P t) (i.val+1)
      (U.a i t - aim (fun j => (D j).cargo) (12*L*R) i t)‖ ≤ 12*L*R*√F.m.γ := by
  have hh (j : Fin (l+1)) := (D j).scaled hr i t
  simp only [aim,hu,hh,sum_sub_distrib]
  rw [sub_sub_sub_comm,map_sub]
  apply (norm_sub_le _ _).trans
  linarith only [G.parcel_error hg m i t true,G.parcel_error hg m i t false,he]

lemma limit {p k : ℕ} (hl : n ≤ 2^p) (hk : (1/2:ℝ)^k * 4 ≤ F.m.γ)
    (ha : 0 < F.m.a) (hg : √d < (g:ℝ)*(1/2:ℝ)^l) (hr : 0 < R)
    (hu : ∀ i t, U.a i t = G.value i t true - G.value i t false)
    (he : 2*(L*(4*(1/2:ℝ)^l)+(4*l+2)*(b:ℝ)^2*(4/5:ℝ)^m) ≤ 12*L*R*√F.m.γ)
    {r : ℝ} (hx : ∀ t, (finrank ℝ (G.P.P t n)ᗮ : ℝ) ≤ r)
    {q : Tape n → Space d} (hq : ∀ t, ‖q t‖ ≤ 1) :
    |∑ t, ∫ x, F.likelihood n t x * ⟪latent U x,q t⟫ ∂stdGaussian E| ≤
      √r + (p+1)*totalCost (fun j => (D j).W) (12*L*R) p k := by
  have := G.hl
  exact PowerMarginArray.total (fun j => (D j).cargo) G.P (by positivity)
    ha hk hl (tolerate D hg hr hu he) hx hq

end Chart

end LongTails.Proofs.PowerMarginArray
