import LongTails.Proofs.PowerMarginPanelStart
import LongTails.Proofs.PowerMarginPanelAudit
import LongTails.Proofs.PowerMarginPanelLarge

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit PowerMarginErosion PowerMarginPrefix PowerMarginPolicy

namespace Scale

variable (C : Scale)

noncomputable def α := 28*(C.s*C.L^2)

noncomputable def r := 14*(C.σ*C.L^2)

noncomputable def D (k d : ℕ) := C.width.decoder (C.s*C.L^2) 5 C.L k d

noncomputable def clusterFee (xs : List (Point d)) (p : Grid k d × Grid k d) :=
  log (tally (C.D k d) C.L C.δ C.r xs ⊥ p)

noncomputable def crowdFee (xs : List (Point d)) (G : Grid k d) :=
  log (bank C.L C.α xs.get G)

noncomputable def cover (xs : List (Point d)) (p : Grid k d × Grid k d) :=
  64*C.L*C.clusterFee xs p + 2^37*C.L^4*C.crowdFee xs p.2

lemma cover_pos (xs : List (Point d)) (p : Grid k d × Grid k d) : 0 ≤ C.cover xs p := by
  have := C.pos
  have he : 0 ≤ C.clusterFee xs p := log_nonneg (tally_one _ _ _ _ _ _ _)
  have hf : 0 ≤ C.crowdFee xs p.2 := log_nonneg (bank_one _ _ _ _)
  unfold cover
  positivity

lemma start_cost (A B Z : Grid k d) (hr : ‖A‖+‖B‖ ≤ exp C.L) (z : Mask k d)
    (xs : List (Point d)) (hx : ∀ t, ‖xs.get t‖ ≤ 1) :
    (C.start A B Z hr).cost z ⊥ xs ≤
    C.cover xs (Mask.clue A Z C.σ C.s,Mask.view A B C.σ z) +
      6*(‖A‖^2+‖B‖^2+‖Z‖^2)/C.L := by
  let S := C.start A B Z hr
  have ha : exp (-(2*C.L)) ≤ C.α := by
    calc
      _ ≤ exp (-C.L) := exp_le_exp.mpr (by linarith [C.high])
      _ ≤ C.s := C.hσ.trans C.hs
      _ ≤ _ := by
        unfold α
        nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ C.one (n:=2)) C.spos.le,C.spos]
  have he := cap_bound (P:=(⊥ : Memory k d)) (G:=S.raw z) (by linarith [C.high] : 2^10 ≤ C.L)
    ha hx
  have ht : 1024*C.L^2*capacity C.L C.α (S.raw z) ⊥ xs ≤
      2^37*C.L^4*C.crowdFee xs (S.raw z) := by
    apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
    unfold crowdFee
    exact le_of_eq (by ring)
  have hh := div_le_div_of_nonneg_right (C.start_reserve A B Z hr z) C.pos.le
  rw [cover,add_assoc]
  exact add_le_add le_rfl (add_le_add ht hh)

end Scale

end LongTails.Proofs.PowerMarginPanel
