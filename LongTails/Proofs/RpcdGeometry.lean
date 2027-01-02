import LongTails.Setups.PermutationCoordinateDescent
import LongTails.Proofs.RpcdOrders

noncomputable section

open Matrix Finset LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ}

def quad (A : Hessian n) (x : Point n) : ℝ := x ⬝ᵥ A.mulVec x

def pulse (i : Fin n) (c : ℝ) : Point n := Pi.single i c

def move (A : Hessian n) (i : Fin n) (x : Point n) : Point n :=
  x - pulse i (A.mulVec x i)

def sweep (A : Hessian n) (x : Point n) : List (Fin n) → Point n
  | [] => x
  | i :: l => move A i (sweep A x l)

lemma move_at (A : Hessian n) (i : Fin n) (x : Point n) :
    move A i x i = x i - A.mulVec x i := by
  simp [move, pulse]

lemma move_away (A : Hessian n) {i j : Fin n} (h : j ≠ i) (x : Point n) :
    move A i x j = x j := by
  simp [move, pulse, Pi.single_eq_of_ne h]

lemma sweep_away (A : Hessian n) {l : List (Fin n)} {j : Fin n}
    (h : j ∉ l) (x : Point n) : sweep A x l j = x j := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sweep, move_away A (by exact fun e => h (List.mem_cons.mpr (.inl e)))]
    exact ih fun hj => h (List.mem_cons.mpr (.inr hj))

lemma quad_zero (A : Hessian n) : quad A 0 = 0 := by simp [quad]

lemma pulse_quad (A : Hessian n) (i : Fin n) (c : ℝ) :
    quad A (pulse i c) = A i i * c ^ 2 := by
  unfold quad pulse
  rw [single_dotProduct]
  simp [Matrix.mulVec, dotProduct_single]
  ring

lemma square_dot (x : Point n) : squaredDistance x = x ⬝ᵥ x := by
  simp [squaredDistance, dotProduct, sq]

lemma move_sub (A : Hessian n) (i : Fin n) (x y : Point n) :
    move A i x - move A i y = move A i (x - y) := by
  ext j
  by_cases h : j = i
  · subst j
    simp only [Pi.sub_apply, move_at, mulVec_sub]
    ring
  · simp [move_away A h]

lemma quad_nonneg {A : Hessian n} (h : A.PosSemidef) (x : Point n) :
    0 ≤ quad A x := by
  simpa [quad] using h.dotProduct_mulVec_nonneg x

lemma swap_dot {A : Hessian n} (h : A.IsHermitian) (x y : Point n) :
    x ⬝ᵥ A.mulVec y = y ⬝ᵥ A.mulVec x := by
  have ht : Aᵀ = A := by simpa using h.eq
  have hv : x ᵥ* A = A *ᵥ x := by simpa only [ht] using vecMul_transpose A x
  rw [dotProduct_mulVec, hv, dotProduct_comm]

lemma quad_sub {A : Hessian n} (h : A.IsHermitian) (x y : Point n) :
    quad A (x - y) = quad A x - 2 * (y ⬝ᵥ A.mulVec x) + quad A y := by
  unfold quad
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, swap_dot h x y]
  ring

lemma quad_step {A : Hessian n} (h : A.IsHermitian) (x : Point n)
    (i : Fin n) (c : ℝ) :
    quad A (x - pulse i c) = quad A x - 2 * c * A.mulVec x i + A i i * c ^ 2 := by
  rw [quad_sub h, pulse_quad]
  unfold pulse
  rw [single_dotProduct]
  ring

structure Model (A : Hessian n) (s : ℝ) : Prop where
  pos : 0 < s
  le : s ≤ 1
  diag : ∀ i, A i i = 1
  psd : (A - s • (1 : Hessian n)).PosSemidef

def gram (A : Hessian n) (s : ℝ) := A - s • (1 : Hessian n)

variable {A : Hessian n} {s : ℝ}

lemma Model.symm (h : Model A s) : A.IsHermitian := by
  have hh : (gram A s).IsHermitian := h.psd.isHermitian
  have hh' : (gram A s + s • (1 : Hessian n)).IsHermitian :=
    hh.add (isHermitian_one.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint s))
  simpa [gram] using hh'

lemma gram_apply (A : Hessian n) (s : ℝ) (x : Point n) (i : Fin n) :
    (gram A s).mulVec x i = A.mulVec x i - s * x i := by
  simp [gram, sub_mulVec, smul_mulVec]

lemma Model.gram_diag (h : Model A s) (i : Fin n) :
    gram A s i i = 1 - s := by simp [gram, h.diag]

lemma quad_gram (A : Hessian n) (s : ℝ) (x : Point n) :
    quad (gram A s) x = quad A x - s * squaredDistance x := by
  simp [quad, gram, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, square_dot]

lemma Model.drop (h : Model A s) (i : Fin n) (x : Point n) :
    quad A (move A i x) = quad A x - A.mulVec x i ^ 2 := by
  rw [move, quad_step h.symm, h.diag]
  ring

lemma Model.stable (h : Model A s) (i : Fin n) (x : Point n) (hi : x i = 0) :
    quad (gram A s) (move A i x) ≤ quad (gram A s) x := by
  have hh : (gram A s).IsHermitian := h.psd.isHermitian
  rw [move, quad_step hh, h.gram_diag, gram_apply, hi]
  nlinarith [mul_nonneg h.pos.le (sq_nonneg (A.mulVec x i))]

lemma square_step (x : Point n) (i : Fin n) (c : ℝ) (hi : x i = 0) :
    squaredDistance (x + pulse i c) = squaredDistance x + c ^ 2 := by
  rw [square_dot, square_dot, add_dotProduct, dotProduct_add, dotProduct_add]
  simp [pulse, single_dotProduct, dotProduct_single, hi, sq]

lemma Model.account (h : Model A s) (x : Point n) {l : List (Fin n)} (hl : l.Nodup) :
    quad A (sweep A x l) + squaredDistance (x - sweep A x l) = quad A x := by
  induction l with
  | nil => simp [sweep, squaredDistance]
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hl
    have hu : (x - sweep A x l) i = 0 := by simp [sweep_away A hi]
    rw [sweep, h.drop, move, show ∀ u v w : Point n, u - (v - w) = u - v + w by intros; abel,
      square_step _ _ _ hu]
    linarith [ih hd]

lemma Model.deletion (h : Model A s) (x : Point n) (j : Fin n)
    {l : List (Fin n)} (hl : l.Nodup) :
    quad (gram A s) (sweep A x l - sweep A x (l.erase j)) ≤
      (1-s) * (x j - sweep A x l j) ^ 2 := by
  induction l with
  | nil => simp [sweep, quad_zero]
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hl
    by_cases hij : i = j
    · subst j
      rw [List.erase_cons_head, sweep, move_at, sweep_away A hi, move,
        sub_right_comm, sub_self, zero_sub]
      have hneg (z : Point n) : quad (gram A s) (-z) = quad (gram A s) z := by
        simp [quad, mulVec_neg]
      rw [hneg, pulse_quad, h.gram_diag]
      exact le_of_eq (by ring)
    · rw [List.erase_cons_tail (show ¬(i == j) by simpa using hij), sweep, sweep,
        move_away A (Ne.symm hij), move_sub]
      have hu : (sweep A x l - sweep A x (l.erase j)) i = 0 := by
        have hn : i ∉ l.erase j := fun he => hi (List.mem_of_mem_erase he)
        simp [sweep_away A hi, sweep_away A hn]
      exact (h.stable i _ hu).trans (ih hd)

lemma Model.energy (h : Model A s) (x : Point n) :
    s * squaredDistance x ≤ quad A x := by
  exact sub_nonneg.mp ((quad_gram A s x) ▸
    (quad_nonneg (A := gram A s) h.psd x) : 0 ≤ quad A x - s * squaredDistance x)

lemma Model.budget (h : Model A s) (x : Point n) {l : List (Fin n)} (hl : l.Nodup) :
    squaredDistance (x - sweep A x l) ≤ quad A x := by
  have hn : 0 ≤ squaredDistance (sweep A x l) := sum_nonneg fun _ _ => sq_nonneg _
  linarith [h.account x hl, h.energy (sweep A x l), mul_nonneg h.pos.le hn]

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ}

structure Spectrum (B : Hessian n) where
  U : Hessian n
  v : Point n
  pos : ∀ i, 0 ≤ v i
  inv : Uᵀ * U = 1
  inv' : U * Uᵀ = 1
  diag : U * B = Matrix.diagonal v * U

variable {B : Hessian n}

lemma spectrum_exists (h : B.PosSemidef) : Nonempty (Spectrum B) := by
  let V : Hessian n := h.isHermitian.eigenvectorUnitary
  have iv : Vᵀ * V = 1 := by
    simpa [V, star_eq_conjTranspose] using
      Matrix.UnitaryGroup.star_mul_self h.isHermitian.eigenvectorUnitary
  have iv' : V * Vᵀ = 1 := mul_eq_one_comm.mp iv
  refine ⟨⟨Vᵀ, h.isHermitian.eigenvalues, h.eigenvalues_nonneg,
    by rw [transpose_transpose, iv'], by rw [transpose_transpose, iv], ?_⟩⟩
  have hd : B = V * Matrix.diagonal h.isHermitian.eigenvalues * Vᵀ := by
    simpa [V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      h.isHermitian.spectral_theorem
  calc
    Vᵀ * B = Vᵀ * (V * Matrix.diagonal h.isHermitian.eigenvalues * Vᵀ) :=
      congrArg (Vᵀ * ·) hd
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, iv, Matrix.one_mul]

lemma Spectrum.parseval (d : Spectrum B) (x y : Point n) :
    d.U.mulVec x ⬝ᵥ d.U.mulVec y = x ⬝ᵥ y := by
  rw [← vecMul_transpose d.U x, ← dotProduct_mulVec, mulVec_mulVec, d.inv, one_mulVec]

lemma Spectrum.iso (d : Spectrum B) (x : Point n) :
    squaredDistance (d.U.mulVec x) = squaredDistance x := by
  rw [square_dot, d.parseval, ← square_dot]

lemma Spectrum.act (d : Spectrum B) (x : Point n) (i : Fin n) :
    d.U.mulVec (B.mulVec x) i = d.v i * d.U.mulVec x i := by
  rw [mulVec_mulVec, d.diag, ← mulVec_mulVec]
  simp [mulVec, dotProduct, Matrix.diagonal_apply]

lemma Spectrum.form (d : Spectrum B) (x : Point n) :
    quad B x = ∑ i, d.v i * (d.U.mulVec x i) ^ 2 := by
  rw [quad, ← d.parseval, dotProduct]
  apply sum_congr rfl
  intro i _
  rw [d.act]
  ring

def avgVec {ι : Type} [DecidableEq ι] (S : Finset ι) (z : List ι → Point n) : Point n :=
  fun i => av S fun l => z l i

lemma avgVec_mul {ι : Type} [DecidableEq ι] (S : Finset ι) (z : List ι → Point n)
    (U : Hessian n) (i : Fin n) :
    U.mulVec (avgVec S z) i = av S (fun l => U.mulVec (z l) i) := by
  simp only [Matrix.mulVec, dotProduct, avgVec, av, expect_sum_comm, ← mul_expect]

lemma quad_var (d : Spectrum B) (S : Finset (Fin n)) (z : List (Fin n) → Point n) :
    av S (fun l => quad B (z l)) - quad B (avgVec S z) =
      ∑ i, d.v i * variance S (fun l => d.U.mulVec (z l) i) := by
  simp only [d.form, avgVec_mul, variance, av, expect_sum_comm, ← mul_expect,
    mul_sub, sum_sub_distrib]

lemma quad_variance (h : B.PosSemidef) (S : Finset (Fin n)) (z : List (Fin n) → Point n) :
    av S (fun l => quad B (z l)) - quad B (avgVec S z) ≤
      ∑ j ∈ S, av S (fun l => quad B (z l - z (l.erase j))) := by
  obtain ⟨d⟩ := spectrum_exists h
  rw [quad_var d]
  calc
    _ ≤ ∑ i, d.v i * ∑ j ∈ S, variance S
        (fun l => d.U.mulVec (z l) i - d.U.mulVec (z (l.erase j)) i) := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (order_variance S _ (fun _ l => d.U.mulVec (z l) i)) (d.pos i)
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      have hq := quad_var d S (fun l => z l - z (l.erase j))
      simp only [mulVec_sub, Pi.sub_apply] at hq
      rw [← hq]
      exact sub_le_self _ (quad_nonneg h _)

def center (A : Hessian n) (x : Point n) (S : Finset (Fin n)) :=
  avgVec S (sweep A x)

lemma Model.spread {A : Hessian n} {s : ℝ} (h : Model A s)
    (x : Point n) (S : Finset (Fin n)) :
    av S (fun l => quad (gram A s) (sweep A x l)) - quad (gram A s) (center A x S) ≤
      (1-s) * av S (fun l => squaredDistance (x - sweep A x l)) := by
  apply (quad_variance (B := gram A s) h.psd S (sweep A x)).trans
  unfold av
  rw [← expect_sum_comm, mul_expect]
  apply expect_le_expect
  intro l hl
  have hd := (words_mem.mp hl).1
  rw [squaredDistance, mul_sum]
  exact (sum_le_sum (s := S) fun j _ => h.deletion x j hd).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ =>
      mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _))

end LongTails.Proofs.Rpcd

end
