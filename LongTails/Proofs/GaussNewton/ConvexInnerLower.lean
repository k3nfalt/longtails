import LongTails.Proofs.GaussNewton.ConvexQuadratic
import LongTails.Proofs.GaussNewton.Krylov
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace GaussNewton.Chebyshev
open Polynomial Polynomial.Chebyshev Real Finset Submodule
open scoped Matrix.Norms.L2Operator
open GaussNewtonJMLR

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagonalCLM (s : ι → ℝ) : Vec ι →L[ℝ] Vec ι := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Matrix.diagonal s)

private theorem diagonal_apply (s : ι → ℝ) (v : Vec ι) (i : ι) :
    diagonalCLM s v i = s i*v i := by
  simp [diagonalCLM,Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

private theorem diagonal_selfadjoint (s : ι → ℝ) : (diagonalCLM s).adjoint = diagonalCLM s := by
  rw [←ContinuousLinearMap.star_eq_adjoint,diagonalCLM, ←map_star]
  simp [Matrix.star_eq_conjTranspose]

def threeSquares (M f : ℝ) (J : Vec ι →L[ℝ] Vec ι) (r h : Vec ι) : ℝ :=
  f/2+‖r+J h‖^2/(2*f)+M/2*‖h‖^2

private theorem Q_gap {M f : ℝ} {s d : ι → ℝ} {r b : Vec ι} (hf : 0 < f)
    (hs : ∀ i, s i^2 = f*(d i-M)) (hr : ∀ i, s i*r i = f*d i*b i) (h : Vec ι) :
    threeSquares M f (diagonalCLM s) r h - threeSquares M f (diagonalCLM s) r (-b) =
      quad d b (-h) := by
  have term (i : ι) :
      ((r i+s i*h i)^2/(2*f)+M/2*(h i)^2) - ((r i+s i*(-b i))^2/(2*f)+M/2*(-b i)^2) =
      d i*(-h i-b i)^2/2 := by
    field_simp
    linear_combination (2*(h i+b i))*(hr i) + ((h i)^2-(b i)^2)*(hs i)
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ ↦ term i)
  simp only [sum_sub_distrib,sum_add_distrib, ←sum_div, ←mul_sum] at hh
  simp only [threeSquares,quad,EuclideanSpace.norm_sq_eq,PiLp.add_apply,PiLp.neg_apply,
    Real.norm_eq_abs,sq_abs,diagonal_apply]
  linarith only [hh]

private theorem feasible_space {M f : ℝ} {s d : ι → ℝ} {r b : Vec ι}
    (hs : ∀ i, s i^2 = f*(d i-M)) (hr : ∀ i, s i*r i = f*d i*b i) (k : ℕ) :
    let J := diagonalCLM s
    Krylov.space (J.adjoint.toLinearMap.comp J.toLinearMap) (J.adjoint r) k ≤ krylov d b k := by
  dsimp only
  rw [diagonal_selfadjoint]
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    apply sup_le
    · apply span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      refine ⟨C f*X, (natDegree_C_mul_le _ _).trans (by simp), by simp, ?_⟩
      intro i
      simpa [diagonal_apply] using hr i
    · rintro _ ⟨v,hv,rfl⟩
      obtain ⟨p,hp,hp0,hval⟩ := ih hv
      refine ⟨C f * ((X-C M)*p), ?_,by simp [hp0],?_⟩
      · apply (natDegree_C_mul_le _ _).trans
        apply natDegree_mul_le.trans
        have hh : (X-C M).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        omega
      · intro i
        simp [diagonal_apply,hval]
        linear_combination (p.eval (d i)*b i)*(hs i)

theorem inner_lower_bound {M f κ : ℝ} (hM : 0 < M) (hf : 0 < f) (hκ : 8 ≤ κ) :
    let k := ⌊sqrt (κ/8)⌋₊
    ∃ (s : Fin (k+1) → ℝ) (r z : Vec (Fin (k+1))),
      let J := diagonalCLM s
      let Q := threeSquares M f J r
      ‖r‖ = f ∧ 1+‖J‖^2/(M*f) = κ ∧ (∀ h, Q z ≤ Q h) ∧ Q z < Q 0 ∧
      ∀ j : ℕ, (j:ℝ) ≤ sqrt (κ/8) →
      ∀ h ∈ Krylov.space (J.adjoint.toLinearMap.comp J.toLinearMap) (J.adjoint r) j,
        Q 0-Q h ≤ 16/25*(Q 0-Q z) := by
  let k := ⌊sqrt (κ/8)⌋₊
  let c := (κ/2+1)/(κ/2-1)
  let d := (κ*M-2*M)/2
  have hden : 0 < κ/2-1 := by linarith
  have hc : 1 < c := by dsimp [c]; rw [lt_div_iff₀ hden]; linarith
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_pos hM hden]
  have hceq : c*(κ/2-1) = κ/2+1 := div_mul_cancel₀ _ hden.ne'
  have hdeq : d = M*(κ/2-1) := by dsimp [d]; ring
  have hlow : d*(c-1) = 2*M := by rw [hdeq]; linear_combination M*hceq
  have hhigh : d*(c+1) = κ*M := by rw [hdeq]; linear_combination M*hceq
  let D := fun i : Fin (k+1) ↦ eigenvalue k i.val c d
  have hD (i : Fin (k+1)) : 2*M ≤ D i ∧ D i ≤ κ*M := by
    change _ ≤ d*(c-node k i) ∧ _ ≤ _
    exact ⟨hlow ▸ mul_le_mul_of_nonneg_left (sub_le_sub_left node_mem_Icc.2 _) hd.le,
      hhigh ▸ mul_le_mul_of_nonneg_left (by linarith [node_mem_Icc (n := k) (i := i) |>.1]) hd.le⟩
  let S := fun i : Fin (k+1) ↦ sqrt (f*(D i-M))
  have hS (i) : 0 < S i := sqrt_pos.mpr (mul_pos hf (by linarith [(hD i).1]))
  have hS2 (i) : (S i)^2 = f*(D i-M) := sq_sqrt (mul_nonneg hf.le (by linarith [(hD i).1]))
  let b₀ := center (k+1) k c d 1
  let r₀ : Vec (Fin (k+1)) := WithLp.toLp 2 fun i ↦ f*D i*b₀ i/S i
  have hb0 : 0 < b₀ (0 : Fin (k+1)) := by
    have he : 0 < eigenvalue k 0 c d := mul_pos hd (sub_pos.mpr (node_mem_Icc.2.trans_lt hc))
    have hw := spectralWeight_pos (show 0 ∈ range (k+1) by simp) hc hd
    simpa [b₀,center] using sqrt_pos.mpr (show 0 < 2*1*spectralWeight k 0 c d/eigenvalue k 0 c d by positivity)
  have hr0 : 0 < ‖r₀‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg (fun v : Vec (Fin (k+1)) ↦ v (0 : Fin (k+1))) h
    have hDp : 0 < D (0 : Fin (k+1)) := by linarith [(hD 0).1]
    exact (show 0 < f*D 0*b₀ 0/S 0 by positivity [hS 0]).ne' he
  let t := f/‖r₀‖
  have ht : 0 < t := div_pos hf hr0
  let r := t • r₀
  let b := center (k+1) k c d (t^2)
  have hb (i : Fin (k+1)) : b i = t*b₀ i := by
    change (if _ then _ else _) = t*(if _ then _ else _)
    simp only [ite_eq_left i.isLt]
    have hh : 2*t^2*spectralWeight k i c d/eigenvalue k i c d =
        t^2*(2*1*spectralWeight k i c d/eigenvalue k i c d) := by ring
    rw [hh,sqrt_mul (sq_nonneg _),sqrt_sq ht.le]
  have hrel (i) : S i*r i = f*D i*b i := by
    change S i*(t*(f*D i*b₀ i/S i)) = _
    rw [hb]
    field_simp [(hS i).ne']
  have hk1 : 1 ≤ k := by
    apply (Nat.le_floor_iff' (by decide)).2
    simpa only [Nat.cast_one,sqrt_one] using sqrt_le_sqrt (show 1 ≤ κ/8 by linarith)
  have hEnd : D (Fin.last k) = κ*M := by
    change d*(c-node k k) = _
    rw [node_eq_neg_one (by omega),sub_neg_eq_add,hhigh]
  have hnorm : ‖diagonalCLM S‖ = sqrt (f*(κ*M-M)) := by
    rw [diagonalCLM, Matrix.l2_opNorm_toEuclideanCLM,Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
      intro i
      rw [Real.norm_eq_abs,abs_of_pos (hS i)]
      exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_right (hD i).2 M) hf.le)
    · have hh := norm_le_pi_norm S (Fin.last k)
      simpa [S,hEnd,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] using hh
  have hk2 : (k:ℝ) ≤ sqrt (κ/2)/2 := by
    apply (Nat.floor_le (sqrt_nonneg _)).trans
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [div_pow,sq_sqrt (by positivity),sq_sqrt (by linarith)]
    linarith
  have hT := chebyshev_five_thirds hk1 (show 4 ≤ κ/2 by linarith) hk2
  change (T ℝ k).eval c ≤ 5/3 at hT
  have hTp : 0 < (T ℝ k).eval c := zero_lt_one.trans_le (one_le_eval_T_real _ hc.le)
  have hnon (v : Vec (Fin (k+1))) : 0 ≤ quad D b v := div_nonneg
    (sum_nonneg fun i _ ↦ mul_nonneg (by linarith [(hD i).1]) (sq_nonneg _)) (by norm_num)
  refine ⟨S,r,-b,?_,?_,?_,?_,?_⟩
  · change ‖t • r₀‖ = f
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact div_mul_cancel₀ _ hr0.ne'
  · rw [hnorm,sq_sqrt (mul_nonneg hf.le (by nlinarith [mul_pos hM hden]))]
    field_simp
    ring
  · intro h
    have hh := Q_gap hf hS2 hrel h
    linarith [hnon (-h)]
  · have hrpos : r ≠ 0 := by
      apply norm_ne_zero_iff.mp
      change ‖t • r₀‖ ≠ 0
      rw [norm_smul]
      exact mul_ne_zero (norm_ne_zero_iff.mpr ht.ne') hr0.ne'
    have hn : ∃ i, r i ≠ 0 := by
      by_contra! hn
      apply hrpos
      ext i
      exact hn i
    obtain ⟨i,hi⟩ := hn
    have hbne : b i ≠ 0 := by
      intro hz
      have hv := hrel i
      rw [hz,mul_zero] at hv
      exact (mul_ne_zero (hS i).ne' hi) hv
    have hp : 0 < quad D b 0 := by
      apply div_pos _ (by norm_num)
      apply Finset.sum_pos' (fun j _ ↦ mul_nonneg (by linarith [(hD j).1]) (sq_nonneg _))
      refine ⟨i,Finset.mem_univ _,mul_pos (by linarith [(hD i).1]) ?_⟩
      simpa using sq_pos_of_ne_zero hbne
    have eq := Q_gap hf hS2 hrel (0 : Vec (Fin (k+1)))
    rw [neg_zero] at eq
    linarith
  · intro j hj h hspace
    have hk : j ≤ k := (Nat.le_floor_iff (sqrt_nonneg _)).2 hj
    have hp := krylov_mono D b hk (feasible_space hS2 hrel j hspace)
    have hh := ellipsoid_residual (n := k+1) le_rfl hc hd (sq_nonneg t) (-h)
      ((krylov D b k).neg_mem hp)
    change quad D b 0/((T ℝ k).eval c)^2 ≤ quad D b (-h) at hh
    have h0 := Q_gap hf hS2 hrel (0 : Vec (Fin (k+1)))
    rw [neg_zero] at h0
    have hq : 9/25 * quad D b 0 ≤ quad D b (-h) := by
      apply le_trans _ hh
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTp.le hT 2) (hnon 0)]
    linarith only [Q_gap hf hS2 hrel h,h0,hq]

end
end GaussNewton.Chebyshev
