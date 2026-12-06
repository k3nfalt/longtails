import LongTails.Proofs.GaussNewton.CGRate
import LongTails.Proofs.GaussNewton.CGIterates
import LongTails.Proofs.GaussNewton.SpectralStep
import LongTails.Proofs.GaussNewton.UpperInexact

open scoped RealInnerProductSpace
open LongTails.Proofs.GaussNewtonWoodbury
open GaussNewtonJMLR.Implementation GaussNewtonJMLR.Spectral Set Real
namespace GaussNewtonJMLR.CG
noncomputable section
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def hessian (r : Y) (J : E →L[ℝ] Y) (M : ℝ) : Module.End ℝ E :=
  ‖r‖⁻¹ • (J.adjoint.toLinearMap.comp J.toLinearMap) + M • LinearMap.id

def condition (r : Y) (J : E →L[ℝ] Y) (M : ℝ) := 1 + ‖J‖^2/(M*‖r‖)

theorem log_twelve : Real.log 12 < 4*(0.63 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ 4*(0.63:ℝ)) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

theorem iteration_budgets (r : Y) (J : E →L[ℝ] Y) {M : ℝ} (hM : 0 < M) (hf : 0 < ‖r‖)
    (j : ℕ) :
    let κ := condition r J M
    let H := hessian r J M
    let u := (iterate H (-(‖r‖⁻¹ • J.adjoint r)) j).x
    let z := LongTails.Proofs.GaussNewtonWoodbury.step J (mul_pos hM hf) r
    IsMinOn (model r J M) univ z ∧
    ((0.63 : ℝ) * sqrt κ ≤ j → (2:ℝ)/3*(model r J M 0-model r J M z) ≤
      model r J M 0-model r J M u) ∧
    (sqrt κ/4 * log (8*κ+4) ≤ j → ‖modelGradient r J M u‖^2 ≤ M*(model r J M 0-model r J M u)) := by
  let κ := condition r J M
  let H := hessian r J M
  let z := LongTails.Proofs.GaussNewtonWoodbury.step J (mul_pos hM hf) r
  let B := -(‖r‖⁻¹ • J.adjoint r)
  let u := (iterate H B j).x
  change IsMinOn (model r J M) univ z ∧ (_ → _ ≤ _ - model r J M u) ∧ (_ → _ ≤ _)
  have hHx (x : E) : H x = ‖r‖⁻¹ • J.adjoint (J x) + M • x := rfl
  have sym (v w : E) : ⟪H v,w⟫ = ⟪v,H w⟫ := by
    simp [hHx,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      J.adjoint_inner_left,J.adjoint_inner_right]
  have form (v : E) : ⟪H v,v⟫ = ‖r‖⁻¹ * ‖J v‖^2 + M * ‖v‖^2 := by
    rw [hHx,inner_add_left,real_inner_smul_left,real_inner_smul_left,J.adjoint_inner_left,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have hpos {v : E} (hv : v ≠ 0) : 0 < ⟪H v,v⟫ := by
    rw [form]; positivity [norm_pos_iff.mpr hv]
  have sn := step_normal J (mul_pos hM hf) r
  change J.adjoint (r+J z)+(M*‖r‖) • z = 0 at sn
  have sg := congrArg (fun y : E ↦ ‖r‖⁻¹ • y) sn
  simp only [smul_add,smul_smul,smul_zero] at sg
  have coeff : ‖r‖⁻¹*(M*‖r‖)=M := by field_simp
  rw [coeff] at sg
  have hz : modelGradient r J M z = 0 := sg
  rw [map_add,smul_add] at sg
  have heq : H z = B := by rw [hHx]; dsimp [B]; abel_nf at sg ⊢; linear_combination (norm := abel) sg
  have gap (v : E) : model r J M v - model r J M z = energy H z v := by
    rw [model_expansion, hz, inner_zero_left,zero_add,energy,form]; ring
  have hmin : IsMinOn (model r J M) univ z := by
    intro v _
    have ha := gap v
    rw [energy,form] at ha
    change model r J M z ≤ model r J M v
    linarith [show 0 ≤ ‖r‖⁻¹ * ‖J (v-z)‖^2 + M * ‖v-z‖^2 by positivity]
  refine ⟨hmin, ?_⟩
  have κge : 1 ≤ κ := le_add_of_nonneg_right (by positivity : 0 ≤ ‖J‖^2/(M*‖r‖))
  have hκ' : 0 < sqrt κ := sqrt_pos.mpr (by linarith)
  have nonneg : 0 ≤ model r J M 0-model r J M z := sub_nonneg.mpr (hmin (Set.mem_univ _))
  by_cases hJ : J = 0
  · subst J
    have huu : u = 0 := by
      have it (k : ℕ) : iterate H B k = ⟨0,0,0⟩ := by
        induction k with
        | zero => simp [iterate,B]
        | succ k ih => simp [iterate,ih,CG.step]
      exact congrArg State.x (it j)
    have hzz : z = 0 := by simpa using (smul_eq_zero.mp (by simpa using sn :
      (M*‖r‖) • z = 0)).resolve_left (mul_pos hM hf).ne'
    constructor
    · intro _
      change (2:ℝ)/3*(model r 0 M 0-model r 0 M z) ≤ model r 0 M 0-model r 0 M u
      simp [huu,hzz]
    · intro _
      change ‖modelGradient r 0 M u‖^2 ≤ M*(model r 0 M 0-model r 0 M u)
      simp [huu,modelGradient]
  · have hκ : 1 < κ := lt_add_of_pos_right _ (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hJ)) (mul_pos hM hf))
    let D := decompose J.adjoint
    let d := fun i ↦ ‖r‖⁻¹ * D.value i + M
    have spec (v : E) i : D.basis.repr (H v) i = d i * D.basis.repr v i := by
      have he := D.gram v i
      rw [ContinuousLinearMap.adjoint_adjoint] at he
      simp only [hHx, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he, d]
      ring
    have box (i) : d i ∈ Icc M (κ*M) := by
      have hval := D.gram (D.basis i) i
      rw [ContinuousLinearMap.adjoint_adjoint, D.basis.repr_apply_apply,
        J.adjoint_inner_right, real_inner_self_eq_norm_sq, D.basis.repr_apply_apply,
        real_inner_self_eq_norm_sq,D.basis.orthonormal.norm_eq_one,one_pow,mul_one] at hval
      have hb := J.le_opNorm (D.basis i)
      rw [D.basis.orthonormal.norm_eq_one, mul_one] at hb
      have hb' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb
      rw [hval] at hb'
      constructor
      · exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hf.le) (D.nonneg i))
      · change ‖r‖⁻¹ * D.value i + M ≤ (1+‖J‖^2/(M*‖r‖))*M
        field_simp; linarith
    have best (v : E) (hv : v ∈ Krylov.space H (H z) j) : energy H z u ≤ energy H z v := by
      rw [heq] at hv
      obtain ⟨eqn, hn⟩ := (projected_minimum H B sym (fun _ _ _ hv ↦ hpos hv) j).2.2 v hv
      have expand (w : E) : energy H z w =
          (⟪H w,w⟫/2 - ⟪B,w⟫) + ⟪H z,z⟫/2 := by
        rw [energy,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,sym w z,
          heq, real_inner_comm w B]; ring
      rw [expand,expand]; dsimp [u]; linarith
    have rate := energy_rate H D.basis d spec hM hκ box z j u best
    rw [←gap,←gap] at rate
    have scalar (t : ℝ) (ht : 0 < t) (hj : sqrt κ/4 * log (4*t) ≤ j) :
        t*(model r J M u - model r J M z) ≤ model r J M 0 - model r J M z := by
      have hx : -4*(j:ℝ)/sqrt κ ≤ -(log (4*t)) := by
        rw [div_le_iff₀ hκ']; linarith
      have hx' := Real.exp_le_exp.mpr hx
      rw [Real.exp_neg, Real.exp_log (by positivity)] at hx'
      have hfac : 4*t*exp (-4*j/sqrt κ) ≤ 1 := by
        calc
          _ ≤ (4*t)*(4*t)⁻¹ := mul_le_mul_of_nonneg_left hx' (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left rate ht.le, mul_le_mul_of_nonneg_right hfac nonneg]
    constructor
    · intro hj
      have hh := scalar 3 (by norm_num) (by
        rw [show (4:ℝ)*3=12 by norm_num]
        nlinarith [mul_lt_mul_of_pos_left log_twelve hκ'])
      linarith
    · intro hj
      apply GaussNewton.Upper.Inexact.gradient_test_of_relative_gap r J u z hM hf hmin
      apply scalar (2*κ+1) (by linarith)
      simpa only [show 4*(2*κ+1) = 8*κ+4 by ring] using hj

end
end GaussNewtonJMLR.CG
