import LongTails.Proofs.GaussNewton.LowerScaling

noncomputable section
namespace GaussNewton.Lower
open InnerProductSpace Finset
open scoped RealInnerProductSpace

def tailIndex {T n M : ℕ} (hn : T+M ≤ n) (i : Fin M) : Fin n := ⟨T+i.val, by omega⟩

def tailMap {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) : V n →L[ℝ] V (M+1) :=
  ∑ i : Fin M, s • rankOne ℝ (basisVec i.succ) (basisVec (tailIndex hn i))

lemma tailMap_apply {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) (x : V n) :
    tailMap hn s x = ∑ i : Fin M, (s*x (tailIndex hn i)) • basisVec i.succ := by
  simp [tailMap, _root_.sum_apply, rankOne_apply, basisVec, EuclideanSpace.inner_single_left,
    smul_smul]

lemma tailMap_zero_coord {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) (x : V n) :
    tailMap hn s x 0 = 0 := by
  rw [tailMap_apply]
  change EuclideanSpace.proj (0 : Fin (M+1)) (∑ i : Fin M, (s*x (tailIndex hn i)) • basisVec i.succ) = 0
  rw [map_sum]
  simp [basisVec]

lemma tailMap_adjoint {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) (u : V (M+1)) :
    (tailMap hn s).adjoint u = ∑ i : Fin M, (s*u i.succ) • basisVec (tailIndex hn i) := by
  simp [tailMap, _root_.sum_apply, rankOne_apply, basisVec, EuclideanSpace.inner_single_left,
    smul_smul]

lemma tailMap_adjoint_first {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) (u : V (M+1))
    (j : Fin n) (hj : j.val < T) : (tailMap hn s).adjoint u j = 0 := by
  rw [tailMap_adjoint]
  have h (i : Fin M) : j ≠ tailIndex hn i := by
    intro eq
    have he := congrArg Fin.val eq
    simp [tailIndex] at he
    omega
  change EuclideanSpace.proj j (∑ i : Fin M, (s*u i.succ) • basisVec (tailIndex hn i)) = 0
  rw [map_sum]
  simp [basisVec, h]

def liftFun {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) (R : V n → ℝ) (x : V n) :=
  vectorize (0 : Fin (M+1)) R x + tailMap hn s x

def liftJ {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) (g : V n → V n) (x : V n) :=
  rankOne ℝ (basisVec (0 : Fin (M+1))) (g x) + tailMap hn s

lemma lift_deriv {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) {R : V n → ℝ} {g : V n → V n}
    (hg : ∀ x, HasGradientAt R (g x) x) (x : V n) :
    HasFDerivAt (liftFun hn s R) (liftJ hn s g x) x :=
  (vectorize_deriv 0 (hg x)).fun_add (tailMap hn s).hasFDerivAt

lemma lift_lip {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) {g : V n → V n} {L : ℝ}
    (hl : ∀ x y, ‖g x-g y‖ ≤ L*‖x-y‖) (x y : V n) :
    ‖liftJ hn s g x-liftJ hn s g y‖ ≤ L*‖x-y‖ := by
  simpa [liftJ] using vectorize_lipschitz (0 : Fin (M+1)) hl x y

lemma liftJ_adjoint {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) (g : V n → V n) (x : V n)
    (u : V (M+1)) : (liftJ hn s g x).adjoint u = u 0 • g x + (tailMap hn s).adjoint u := by
  simp [liftJ, basisVec, EuclideanSpace.inner_single_left]

lemma lift_norm_first {T n M : ℕ} (hn : T+M ≤ n) (s : ℝ) (R : V n → ℝ) (x : V n) :
    |R x| ≤ ‖liftFun hn s R x‖ := by
  have h := norm_ge_abs_coord (liftFun hn s R x) 0
  simpa [liftFun, vectorize, basisVec, PiLp.add_apply, PiLp.smul_apply, tailMap_zero_coord] using h

lemma lift_nd {T n M : ℕ} (hn : T+M ≤ n) {s : ℝ} (g : V n → V n) (x : V n)
    (hg : s^2 ≤ ‖g x‖^2) (hsupp : g x ∈ coords n T) (u : V (M+1)) :
    s^2*‖u‖^2 ≤ ‖(liftJ hn s g x).adjoint u‖^2 := by
  have ho : Orthonormal ℝ (fun i : Fin M ↦ basisVec (tailIndex hn i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have h : tailIndex hn i = tailIndex hn j ↔ i=j := by
      simp [tailIndex, Fin.ext_iff]
    simp [basisVec, EuclideanSpace.inner_single_left, PiLp.single_apply, h]
  have horth : ⟪g x, (tailMap hn s).adjoint u⟫_ℝ = 0 := by
    rw [tailMap_adjoint, inner_sum]
    apply sum_eq_zero
    intro i _
    simp [basisVec, real_inner_smul_right, EuclideanSpace.inner_single_right,
      hsupp (tailIndex hn i) (by dsimp [tailIndex]; omega)]
  have htail : ‖(tailMap hn s).adjoint u‖^2 = s^2 * ∑ i : Fin M, (u i.succ)^2 := by
    rw [← real_inner_self_eq_norm_sq, tailMap_adjoint, ho.inner_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    simp
    ring
  rw [liftJ_adjoint, norm_add_sq_real, real_inner_smul_left, horth, htail, norm_smul,
    EuclideanSpace.real_norm_sq_eq u, Fin.sum_univ_succ]
  simp [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (u 0))]

end GaussNewton.Lower
