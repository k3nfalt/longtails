import LongTails.Proofs.GaussNewton.Krylov
import LongTails.Proofs.GaussNewton.Implementation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Spectrum

open scoped RealInnerProductSpace
open Polynomial Polynomial.Chebyshev Real Finset
namespace GaussNewtonJMLR.CG
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem chebyshev_trial (k : ℕ) {M κ : ℝ} (hM : 0 < M) (hκ : 1 < κ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      ∀ xval ∈ Set.Icc M (κ*M), |p.eval xval| ≤ 2 * exp (-2*k / sqrt κ) := by
  let s := sqrt κ
  have hs : 1 < s := by change 1 < sqrt κ; simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hκ
  have hs0 : 0 < s := by linarith
  have hs2 : s^2 = κ := Real.sq_sqrt (by linarith)
  let z := (s+1)/(s-1)
  have hz : 0 < z := div_pos (by linarith) (by linarith)
  let c := (κ+1)/(κ-1)
  have hc : cosh (log z) = c := by
    rw [cosh_eq, exp_log hz, exp_neg, exp_log hz]
    dsimp [z,c]
    rw [←hs2]; field_simp [show s-1 ≠ 0 by linarith, show s+1 ≠ 0 by linarith,
      show s^2-1 ≠ 0 by linarith]; ring
  let T0 := (T ℝ (k:ℤ)).eval c
  have ht : T0 = cosh ((k : ℝ) * log z) := by
    dsimp [T0]; rw [←hc, T_real_cosh]; norm_cast
  have ht0 : 0 < T0 := ht ▸ cosh_pos _
  have hl : 2/s ≤ log z := by
    have h := Real.sum_range_le_log_div (x := 1/s) (by positivity) ((div_lt_one hs0).mpr hs) 1
    have he : (1+1/s)/(1-1/s) = z := by dsimp [z]; field_simp
    rw [he] at h
    simp only [sum_range_one, Nat.cast_zero, mul_zero, zero_add, pow_one, div_one] at h
    linarith only [show 2/s = 2*(1/s) by ring,h]
  let affine := C c - C (2/(M*(κ-1))) * X
  let p := C T0⁻¹ * (T ℝ (k:ℤ)).comp affine
  have hda : affine.natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have deg : p.natDegree ≤ k := by
    apply (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    simpa [natDegree_T] using Nat.mul_le_mul_left k hda
  refine ⟨p, deg, ?_, ?_⟩
  · simp [p,affine,T0,ht0.ne']
  · intro xval hxval
    have arg : affine.eval xval ∈ Set.Icc (-1) 1 := by
      simp only [affine, eval_sub, eval_C, eval_mul, eval_X,c]
      have hden : 0 < M*(κ-1) := mul_pos hM (by linarith)
      have hc' : (κ+1)/(κ-1) = (M*(κ+1))/(M*(κ-1)) := by field_simp
      rw [hc']
      rw [div_mul_eq_mul_div, ←sub_div]
      exact ⟨(le_div_iff₀ hden).mpr (by nlinarith [hxval.2]),
        (div_le_iff₀ hden).mpr (by nlinarith [hxval.1])⟩
    have bound : |(T ℝ (k:ℤ)).eval (affine.eval xval)| ≤ 1 := by
      rw [←Real.cos_arccos arg.1 arg.2, T_real_cos]; exact abs_cos_le_one _
    have hhalf : exp ((k : ℝ)*log z)/2 ≤ T0 := by
      rw [ht, cosh_eq]; linarith [exp_pos (-((k:ℝ)*log z))]
    have invBound : T0⁻¹ ≤ 2 * exp (-2*k/s) := by
      calc
        T0⁻¹ ≤ 2 * exp (-((k:ℝ)*log z)) := by
          rw [exp_neg, ←div_eq_mul_inv, le_div_iff₀ (exp_pos _), inv_mul_eq_div,
            div_le_iff₀ ht0]
          linarith
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply exp_le_exp.mpr
          calc
            _ ≤ -((k:ℝ)*(2/s)) := neg_le_neg (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
            _ = _ := by ring
    simp only [p, eval_mul, eval_C, eval_comp, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr ht0.le) bound).trans invBound

variable {ι : Type*} [Fintype ι]

theorem polynomial_trial (A : Module.End ℝ E) (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ)
    (spec : ∀ v i, b.repr (A v) i = d i * b.repr v i) (z : E)
    {p : ℝ[X]} {k : ℕ} (hdeg : p.natDegree ≤ k) (h0 : p.eval 0 = 1) :
    ∃ v ∈ Krylov.space A (A z) k, ∀ i, b.repr (v-z) i = -p.eval (d i) * b.repr z i := by
  let q := 1-p
  have hq : q.natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le (by simp) hdeg)
  have hq0 : q.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; simp [q,h0]
  have power (j : ℕ) (i : ι) : b.repr ((A^j) z) i = d i ^ j * b.repr z i := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, spec, ih, pow_succ]; ring
  let v := ∑ j ∈ range (k+1), q.coeff j • ((A^j) z)
  refine ⟨v, Submodule.sum_mem _ (fun j hj ↦ ?_), ?_⟩
  · cases j with
    | zero => simp [hq0]
    | succ j =>
      apply Submodule.smul_mem
      rw [Krylov.span_powers]
      exact Submodule.subset_span ⟨j, by have := mem_range.mp hj; omega,
        by rw [pow_succ, Module.End.mul_apply]⟩
  · intro i
    simp only [v, map_sub, map_sum, map_smul, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, power, ←mul_assoc, ← Finset.sum_mul,
      ←eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
    simp [q]; ring

def energy (A : Module.End ℝ E) (z v : E) : ℝ := ⟪A (v-z), v-z⟫ / 2

theorem energy_rate (A : Module.End ℝ E) (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ)
    (spec : ∀ v i, b.repr (A v) i = d i * b.repr v i)
    {κ M : ℝ} (hM : 0 < M) (hκ : 1 < κ) (box : ∀ i, d i ∈ Set.Icc M (κ*M))
    (z : E) (k : ℕ) (u : E) (best : ∀ v ∈ Krylov.space A (A z) k, energy A z u ≤ energy A z v) :
    energy A z u ≤ 4 * exp (-4*k/sqrt κ) * energy A z 0 := by
  obtain ⟨p, hdeg, h0, hmag⟩ := chebyshev_trial k hM hκ
  obtain ⟨v, hv, hcoord⟩ := polynomial_trial A b d spec z hdeg h0
  have e (x : E) : energy A z x = (∑ i, d i * (b.repr (x-z) i)^2)/2 := by
    unfold energy
    rw [← b.sum_inner_mul_inner (A (x-z)) (x-z)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm, ←b.repr_apply_apply, ←b.repr_apply_apply,spec]
    ring
  let C := 2 * exp (-2*k/sqrt κ)
  have hC : C^2 = 4 * exp (-4*k/sqrt κ) := by
    dsimp [C]; rw [mul_pow, sq (exp _), ← exp_add]; congr 2 <;> ring
  apply (best v hv).trans
  rw [←hC,e,e, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [hcoord,zero_sub,map_neg,PiLp.neg_apply,neg_sq]
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hb := (sq_le_sq₀ (abs_nonneg ((p.eval (d i)))) hC0).mpr
    (hmag (d i) (box i))
  rw [sq_abs] at hb
  nlinarith [mul_le_mul_of_nonneg_right hb
    (mul_nonneg (hM.le.trans (box i).1) (sq_nonneg (b.repr z i)))]

end
end GaussNewtonJMLR.CG
