import LongTails.Proofs.CurvatureBits
import LongTails.Proofs.CurvatureBlock
import LongTails.Setups.StochasticFullHessianSosp

namespace LongTails.Proofs.CurvatureFamily

open scoped RealInnerProductSpace BigOperators
open LongTails.Setups.StochasticFullHessianSosp
open CurvatureBits CurvatureBlock EscapeChainHiding EscapeChainFunction EscapeChainSmooth
open EscapeChainCoordinates EscapeChainCount EscapeChainCertificate EscapeChainRegularity

variable {d M K B : ℕ}

noncomputable def axis (h : 2 * K * M ≤ d) (j : ℕ) (a : Fin M) : Space d :=
  if hj : j < 2 * K then EuclideanSpace.single (emb h ⟨j, hj⟩ a) (1 : ℝ) else 0

lemma axis_inner (h : 2 * K * M ≤ d) {i j : ℕ} (hi : i < 2 * K) (hj : j < 2 * K)
    (a b : Fin M) :
    ⟪axis h i a, axis h j b⟫ = if i = j ∧ a = b then 1 else 0 := by
  simp only [axis, dite_eq_left hi, dite_eq_left hj, EuclideanSpace.inner_single_left,
    PiLp.single_apply, emb_inj, Fin.mk.injEq]
  simp

lemma ortho (h : 2 * K * M ≤ d) {j : ℕ} (hj : j < 2 * K) : Orthonormal ℝ (axis h j) := by
  rw [orthonormal_iff_ite]
  intro a b
  simp [axis_inner h hj hj]

variable [NeZero M]

def idx (θ : Labels K M) (l : ℕ) : Fin M := if hl : l < K then θ ⟨l, hl⟩ else 0

noncomputable def U (h : 2 * K * M ≤ d) (θ : Labels K M) (l : ℕ) :=
  axis h (2 * l) (idx θ l)

noncomputable def V (h : 2 * K * M ≤ d) (θ : Labels K M) (l : ℕ) :=
  axis h (2 * l + 1) (idx θ l)

variable (h : 2 * K * M ≤ d) (θ : Labels K M)

lemma frame : Frame K (U h θ) (V h θ) := by
  constructor
  · intro i j hi hj
    unfold U
    rw [axis_inner h (by omega) (by omega)]
    by_cases he : i = j
    · simp [he]
    · rw [ite_eq_right (by omega), ite_eq_right he]
  · intro i j hi hj
    unfold V
    rw [axis_inner h (by omega) (by omega)]
    by_cases he : i = j
    · simp [he]
    · rw [ite_eq_right (by omega), ite_eq_right he]
  · intro i j hi hj
    unfold U V
    rw [axis_inner h (by omega) (by omega), ite_eq_right (by omega)]

lemma block_energy {l : ℕ} (hl : l < K) (x : Space d) :
    ∑ i, ⟪axis h (2 * l + 1) i, x⟫ ^ 2 ≤ resid (U h θ) (V h θ) l x := by
  have hp (i : Fin M) :
      ⟪axis h (2 * l + 1) i, projL (U h θ) (V h θ) l x⟫ = ⟪axis h (2 * l + 1) i, x⟫ := by
    rw [real_inner_comm, projL_inner, real_inner_comm x, sub_eq_self]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.mp hj
    unfold U V
    rw [axis_inner h (by omega) (by omega), ite_eq_right (by omega),
      axis_inner h (by omega) (by omega), ite_eq_right (by omega)]
    ring
  have hb := CurvatureBlock.energy (ortho h (show 2 * l + 1 < 2 * K by omega))
    (projL (U h θ) (V h θ) l x)
  simpa only [hp, projL_norm (frame h θ) hl.le] using hb

abbrev Coin (B M : ℕ) := Fin B × (Fin M → Bool)

noncomputable def boost (ω : Coin B M) : ℝ := if ω.1.val = 0 then B else 0

noncomputable def coeff (ω : Coin B M) (a i : Fin M) : ℝ :=
  boost ω * sgn (ω.2 a) * sgn (ω.2 i) - if i = a then 1 else 0

omit [NeZero M] in
lemma boost_nonneg (ω : Coin B M) : 0 ≤ boost ω := by unfold boost; split <;> positivity

omit [NeZero M] in
lemma coeff_bound (ω : Coin B M) (a i : Fin M) : |coeff ω a i| ≤ boost ω + 1 := by
  have hs (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
  unfold coeff
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, hs, hs, abs_of_nonneg (boost_nonneg ω), mul_one, mul_one]
  split <;> simp

noncomputable def noise (ω : Coin B M) (x : Space d) : ℝ :=
  ∑ l ∈ Finset.range K, patch K (U h θ) (V h θ) l (axis h (2 * l + 1)) (coeff ω (idx θ l)) x

lemma noise_smooth (ω : Coin B M) : ContDiff ℝ 3 (noise h θ ω) :=
  ContDiff.sum fun _ _ => patch_smooth _ _ _ _ _ _

lemma noise_bound (ω : Coin B M) (x : Space d) :
    Bound (noise h θ ω) x (2 ^ 55 * (boost ω + 1)) := by
  have hb (l : ℕ) (hl : l ∈ Finset.range K) :=
    patch_bound (frame h θ) (Finset.mem_range.mp hl)
      (ortho h (show 2 * l + 1 < 2 * K by have := Finset.mem_range.mp hl; omega))
      x (block_energy h θ (Finset.mem_range.mp hl) x)
      (add_nonneg (boost_nonneg ω) zero_le_one) (coeff_bound ω (idx θ l))
  refine (combine (Finset.range K) (fun _ _ => patch_smooth _ _ _ _ _ _) hb).mono ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((sadConst_sum (frame h θ) x).trans (by norm_num))
    (add_nonneg (boost_nonneg ω) zero_le_one)

noncomputable def base : Space d → ℝ := objective K (radius K) (U h θ) (V h θ)

noncomputable def sample (ω : Coin B M) (x : Space d) : ℝ := base h θ x + noise h θ ω x

lemma base_smooth : ContDiff ℝ 3 (base h θ) := objective_smooth _ _ _ _

lemma sample_smooth (ω : Coin B M) : ContDiff ℝ 3 (sample h θ ω) :=
  (base_smooth h θ).add (noise_smooth h θ ω)

omit [NeZero M] in
lemma cross (a i : Fin M) :
    ∑ s : Fin M → Bool, sgn (s a) * sgn (s i) =
      Fintype.card (Fin M → Bool) * (if i = a then (1 : ℝ) else 0) := by
  by_cases he : i = a
  · subst i
    simp [sgn_mul_self]
  have ht := sum_update a (fun s : Fin M → Bool => sgn (s a) * sgn (s i))
  simp only [Function.update_self, Function.update_of_ne he, ← Finset.sum_mul, sgn_sum,
    zero_mul, Finset.sum_const_zero, Fintype.card_bool, Nat.cast_ofNat] at ht
  rw [ite_eq_right he, mul_zero]
  linarith

omit [NeZero M] in
lemma coeff_sum [NeZero B] (a i : Fin M) : ∑ ω : Coin B M, coeff ω a i = 0 := by
  rw [Fintype.sum_prod_type]
  have h0 (k : Fin B) : k.val = 0 ↔ k = 0 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  simp only [coeff, boost, h0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_fin]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, cross]
  ring

lemma noise_sum [NeZero B] (x : Space d) : ∑ ω : Coin B M, noise h θ ω x = 0 := by
  unfold noise
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  unfold patch block
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul, coeff_sum, zero_mul, Finset.sum_const_zero, mul_zero]

end LongTails.Proofs.CurvatureFamily
