import LongTails.Proofs.RelativeMonotoneMoments
import LongTails.Proofs.HiddenDecompositionLinear
import LongTails.Proofs.HiddenDecompositionResistance

noncomputable section

open scoped RealInnerProductSpace ComplexConjugate
open OracleTemplate.HiddenDecompositionLinear OracleTemplate.HiddenDecompositionResistance

namespace LongTails.Proofs.RelativeMonotone.Quadrature

variable {N : ℕ} {p μ r : ℝ} (q : Quadrature N p μ r)

abbrev Space := EuclideanSpace ℂ (Fin q.n)

def matrix : q.Space →ₗ[ℝ] q.Space := diagonal fun i => μ + symbol p (q.z i)

def root : q.Space := weightedRoot q.w

def witness : q.Space := diagonal (fun i => conj (q.z i ^ N)) q.root

lemma norm_root : ‖q.root‖ = 1 := by
  have h := (weightedRoot_norm_sq q.w q.nonneg).trans q.total
  unfold root
  nlinarith [norm_nonneg (weightedRoot q.w)]

lemma norm_witness : ‖q.witness‖ = 1 := by
  have he : ‖q.witness‖ ^ 2 = ‖q.root‖ ^ 2 := by
    rw [witness, diagonal_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [norm_pow, q.unit]
  rw [q.norm_root] at he
  nlinarith [norm_nonneg q.witness]

lemma iterate_apply (k : ℕ) (i : Fin q.n) :
    ((q.matrix : q.Space → q.Space)^[k] q.root) i =
      (μ + symbol p (q.z i)) ^ k * q.root i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', matrix, diagonal_apply, ← matrix, ih, pow_succ']
    ring

lemma witness_inner (k : ℕ) (hk : k ≤ N) :
    ⟪q.witness, (q.matrix : q.Space → q.Space)^[k] q.root⟫ =
      if k = 0 then r ^ N else 0 := by
  rw [PiLp.inner_apply]
  have he := congrArg Complex.re (q.identity k hk)
  rw [Complex.re_sum] at he
  convert he using 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [witness, diagonal_apply, q.iterate_apply, real_inner_eq_re_inner ℂ,
      RCLike.inner_apply, map_mul (starRingEnd ℂ), starRingEnd_self_apply]
    have hroot : q.root i = (Real.sqrt (q.w i) : ℂ) := rfl
    have hs : (q.w i : ℂ) = (Real.sqrt (q.w i) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (q.nonneg i)]
    rw [hroot, Complex.conj_ofReal, hs]
    change Complex.re _ = Complex.re _
    congr 1
    ring
  · split <;> simp [← Complex.ofReal_pow]

lemma separation (x : q.Space) (hx : x ∈ krylov q.matrix (q.matrix q.root) N) :
    r ^ N ≤ ‖q.root - x‖ := by
  have hz : ⟪q.witness, x⟫ = 0 := by
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      dsimp only
      rw [← Function.iterate_succ_apply, q.witness_inner _ i.isLt, ite_eq_right (Nat.succ_ne_zero _)]
    | zero => exact inner_zero_right _
    | add x y _ _ h g => rw [inner_add_right, h, g, add_zero]
    | smul a x _ h => rw [real_inner_smul_right, h, mul_zero]
  have h := real_inner_le_norm q.witness (q.root - x)
  rw [inner_sub_right, hz, sub_zero, q.norm_witness, one_mul] at h
  simpa using (q.witness_inner 0 (Nat.zero_le N)).symm.le.trans h

def exactPart : q.Space →ₗ[ℝ] q.Space := diagonal fun i => trueSymbol p (q.z i)

def replyPart : q.Space →ₗ[ℝ] q.Space := diagonal fun i => symbol p (q.z i)

lemma matrix_eq (x : q.Space) : q.matrix x = μ • x + q.replyPart x := by
  ext i
  simp [matrix, replyPart, add_mul, Complex.real_smul]

lemma exactPart_inner (hp : 0 < p) (hp' : p < 1) (x : q.Space) :
    0 ≤ ⟪q.exactPart x, x⟫ := by
  rw [exactPart, diagonal_inner]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (trueSymbol_re hp hp' (q.unit i)) (sq_nonneg _)

lemma exactPart_bound (hp : 0 < p) (hp' : p < 1) (x : q.Space) :
    ‖q.exactPart x‖ ≤ 2 / Real.cos (angle p) * ‖x‖ := by
  have hc := cos_pos hp hp'
  simpa [exactPart] using diagonal_lipschitz (fun i => trueSymbol p (q.z i))
    (L := 2 / Real.cos (angle p)) (by positivity) (fun i => by
      rw [trueSymbol_norm hp hp']
      exact div_le_div_of_nonneg_right (symbol_norm hp hp' (q.unit i)) hc.le) x 0

lemma replyPart_bound (hp : 0 < p) (hp' : p < 1) (x : q.Space) :
    ‖q.replyPart x‖ ≤ 2 * ‖x‖ := by
  simpa [replyPart] using diagonal_lipschitz (fun i => symbol p (q.z i))
    (L := 2) (by norm_num) (fun i => symbol_norm hp hp' (q.unit i)) x 0

lemma reply_error (hp : 0 < p) (hp' : p < 1) (x : q.Space) :
    ‖q.replyPart x - q.exactPart x‖ ^ 2 = Real.sin (angle p) ^ 2 * ‖q.exactPart x‖ ^ 2 := by
  have he : q.replyPart x - q.exactPart x =
      diagonal (fun i => symbol p (q.z i) - trueSymbol p (q.z i)) x := by
    ext i
    simp [replyPart, exactPart, sub_mul]
  rw [he, diagonal_norm_sq, exactPart, diagonal_norm_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [symbol_error hp hp', mul_pow, mul_assoc]

end LongTails.Proofs.RelativeMonotone.Quadrature
