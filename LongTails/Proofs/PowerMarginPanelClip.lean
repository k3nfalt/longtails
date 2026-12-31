import LongTails.Proofs.PowerMarginPanelScale
import LongTails.Proofs.PowerMarginPanelTwist

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale)

noncomputable def cut (x : Point d) (G : Grid k d) :=
  min (exp (12*C.L)) (Mask.target C.σ x G)

lemma cut_eq {x : Point d} (hx : ‖x‖ ≤ exp C.L) {G : Grid k d} (hg : ‖G‖ ≤ exp C.L)
    (hk : (k:ℝ) ≤ exp C.L) :
    C.cut x G = Mask.target C.σ x G := by
  have hh : ‖(∑ i, G i)-x‖ ≤ exp (3*C.L) := by
    have h : ‖∑ i, G i‖ ≤ exp (2*C.L) := by
      calc
        _ ≤ ∑ _ : Fin k, exp C.L :=
          (norm_sum_le _ _).trans (sum_le_sum fun i _ => (PiLp.norm_apply_le G i).trans hg)
        _ = k * exp C.L := by simp
        _ ≤ _ := by rw [two_mul,exp_add]; gcongr
    have he := C.grow (a:=2) (b:=3) (by norm_num)
    have hp : exp C.L ≤ exp (2*C.L) := exp_le_exp.mpr (by linarith [C.pos])
    exact (norm_sub_le _ _).trans (by linarith [exp_pos C.L])
  have hn : normer C.σ / C.σ ≤ exp (2*C.L) := by
    have hl := C.sig
    have hu : normer C.σ ≤ 2 := by
      rw [normer,sqrt_le_iff]
      exact ⟨by norm_num,by nlinarith [hl.1,hl.2]⟩
    have he : C.σ⁻¹ ≤ exp C.L := by
      have h := inv_anti₀ (exp_pos _) C.hσ
      rwa [exp_neg,inv_inv] at h
    rw [div_eq_mul_inv]
    have hh' := C.grow (a:=1) (b:=2) (by norm_num)
    rw [one_mul] at hh'
    exact le_trans (mul_le_mul hu he (inv_nonneg.mpr hl.1.le) (by norm_num))
      (by linarith [exp_pos C.L])
  have h : 0 ≤ normer C.σ / C.σ := div_nonneg (normer_pos _).le C.sig.1.le
  unfold cut
  apply min_eq_right
  unfold Mask.target
  calc
    _ ≤ exp (2*C.L)^2 * exp (3*C.L)^2 := by gcongr
    _ ≤ _ := by rw [←exp_nat_mul,←exp_nat_mul,←exp_add,exp_le_exp]; norm_num; linarith [C.pos]

lemma cut_pos (x : Point d) (G : Grid k d) : 0 ≤ C.cut x G := by
  unfold cut Mask.target
  positivity

end Scale

end LongTails.Proofs.PowerMarginPanel
