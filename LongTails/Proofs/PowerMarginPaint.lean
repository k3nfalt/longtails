import LongTails.Proofs.PowerMarginStair
import LongTails.Proofs.PowerMarginArray

open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginArray

open PowerMarginHash PowerMarginMesh PowerMarginFields PowerMarginView PowerMarginCargoPath

variable {m g d : ℕ} {h v : ℝ}

noncomputable def paint (m g : ℕ) (h v : ℝ) (z : Space d) : Vec (Tags m d g) :=
  v • lift (atom h) z

lemma paint_apply (h v : ℝ) (z : Space d) (i : Tags m d g) :
    paint m g h v z i = v*atom h i z := rfl

lemma paint_bound {z : Space d} (hh : 0 < h) (hg : √d < (g:ℝ)*h)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hz : ‖z‖ ≤ 1) (m : ℕ) :
    ‖paint m g h v z‖ ≤ 1 := by
  have ht := PowerMarginMesh.total hh hg hz m
  have ht' := PowerMarginMesh.total (show 0 < 2*h by positivity)
    (show √d < (g:ℝ)*(2*h) by nlinarith) hz m
  apply le_of_sq_le_sq _ zero_le_one
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  simp only [paint_apply,Real.norm_eq_abs,sq_abs,atom,mul_pow,←mul_sum,ht',mul_one,ht,one_pow]
  exact pow_le_one₀ hv.1 hv.2

lemma paint_quad (m g : ℕ) (h v : ℝ) (z : Space d) :
    quad (paint m g h v z) = v^2 • lift (PowerMarginFields.square h) z := by
  ext j
  change v * atom h j.1 z * (v*atom h j.2 z) = v^2*(atom h j.1 z * atom h j.2 z)
  ring

end LongTails.Proofs.PowerMarginArray
