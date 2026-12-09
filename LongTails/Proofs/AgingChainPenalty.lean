import LongTails.Proofs.AgingChainFunction

open scoped BigOperators RealInnerProductSpace Topology

namespace LongTails.Proofs.AgingChainPenalty

open LongTails.Proofs.AbcChainProfiles (pos rr pos_nonneg pos_of_nonneg pos_of_nonpos pos_lipschitz)
open LongTails.Proofs.EllSmoothProfiles (rr_hasDerivAt)
open LongTails.Proofs.AgingChainProfiles (ifPos ifNeg)
open LongTails.Proofs.EllSmoothChain (Chain prj prj_apply coord_hasFDerivAt comp_coord_hasFDerivAt
  trunc trunc_apply)

variable {n : ℕ}

noncomputable def negv (u : Chain n) : Chain n :=
  WithLp.toLp 2 (fun i => pos (-(1 / 128) - u i))

lemma negv_apply (u : Chain n) (i : Fin (n + 1)) : negv u i = pos (-(1 / 128) - u i) := rfl

noncomputable def nsq (u : Chain n) : ℝ := ∑ i : Fin (n + 1), pos (-(1 / 128) - u i) ^ 2

lemma negv_norm_sq (u : Chain n) : ‖negv u‖ ^ 2 = nsq u := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

lemma nsq_nonneg (u : Chain n) : 0 ≤ nsq u := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

noncomputable def rt (u : Chain n) : ℝ := Real.sqrt ((1 / 128) ^ 2 + nsq u)

lemma rt_arg_pos (u : Chain n) : (0 : ℝ) < (1 / 128) ^ 2 + nsq u := by
  have := nsq_nonneg u; positivity

lemma rt_pos (u : Chain n) : 0 < rt u := Real.sqrt_pos.mpr (rt_arg_pos u)

lemma rt_sq (u : Chain n) : rt u ^ 2 = (1 / 128) ^ 2 + nsq u := Real.sq_sqrt (rt_arg_pos u).le

lemma rt_ge (u : Chain n) : 1 / 128 ≤ rt u := by
  have h := rt_sq u
  have hp := rt_pos u
  have := nsq_nonneg u
  nlinarith

lemma negv_norm_le_rt (u : Chain n) : ‖negv u‖ ≤ rt u := by
  have h := rt_sq u
  have h2 := negv_norm_sq u
  have hp := rt_pos u
  nlinarith [norm_nonneg (negv u)]

noncomputable def pen (u : Chain n) : ℝ := rt u - 1 / 128

noncomputable def pgrad (u : Chain n) : Chain n := (-(1 / rt u)) • negv u

lemma pgrad_apply (u : Chain n) (i : Fin (n + 1)) :
    pgrad u i = -(pos (-(1 / 128) - u i) / rt u) := by
  simp only [pgrad, PiLp.smul_apply, negv_apply, smul_eq_mul]
  ring

lemma sq_pos_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => pos (-(1 / 128) - s) ^ 2) (-(2 * pos (-(1 / 128) - t))) t := by
  have h0 : HasDerivAt (fun x : ℝ => -(1 / 128 : ℝ) - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (-(1 / 128 : ℝ))
  have h := ((rr_hasDerivAt (-(1 / 128) - t)).comp t h0).const_mul 2
  have e : (fun s : ℝ => pos (-(1 / 128) - s) ^ 2) =
      fun s => 2 * (rr ∘ fun x : ℝ => -(1 / 128 : ℝ) - x) s := by
    funext s
    simp only [Function.comp_apply, rr]
    ring
  rw [e]
  refine h.congr_deriv ?_
  ring

lemma nsq_hasFDerivAt (u : Chain n) :
    HasFDerivAt nsq (∑ i : Fin (n + 1), (-(2 * pos (-(1 / 128) - u i))) • prj i) u := by
  unfold nsq
  exact HasFDerivAt.fun_sum (fun i _ => comp_coord_hasFDerivAt i u (sq_pos_hasDerivAt (u i)))

lemma inner_negv (u v : Chain n) :
    ⟪negv u, v⟫ = ∑ i : Fin (n + 1), pos (-(1 / 128) - u i) * v i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, negv, mul_comm]

lemma pen_hasGradientAt (u : Chain n) : HasGradientAt pen (pgrad u) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hs := (nsq_hasFDerivAt u).const_add ((1 / 128 : ℝ) ^ 2)
  have hr := (hs.sqrt (rt_arg_pos u).ne').sub_const (1 / 128)
  have hp := rt_pos u
  refine hr.congr_fderiv ?_
  ext v
  have e1 : ∑ i : Fin (n + 1), -(2 * pos (-(1 / 128) - u i)) * v i =
      -(2 * ∑ i : Fin (n + 1), pos (-(1 / 128) - u i) * v i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [InnerProductSpace.toDual_apply_apply, pgrad, inner_smul_left, inner_negv,
    smul_apply, sum_apply, prj_apply, smul_eq_mul,
    RCLike.conj_to_real, e1]
  change 1 / (2 * rt u) * -(2 * ∑ i : Fin (n + 1), pos (-(1 / 128) - u i) * v i) = _
  field_simp

lemma pgrad_norm (u : Chain n) : ‖pgrad u‖ = ‖negv u‖ / rt u := by
  have hp := rt_pos u
  unfold pgrad
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  ring

lemma pgrad_norm_le (u : Chain n) : ‖pgrad u‖ ≤ 1 := by
  rw [pgrad_norm, div_le_one (rt_pos u)]
  exact negv_norm_le_rt u

lemma pgrad_norm_ge (u : Chain n) {i : Fin (n + 1)} (hi : u i ≤ -(1 / 64)) :
    1 / 2 ≤ ‖pgrad u‖ ^ 2 := by
  have hp := rt_pos u
  have h1 : (1 / 128 : ℝ) ^ 2 ≤ nsq u := by
    have h2 : pos (-(1 / 128) - u i) ^ 2 ≤ nsq u :=
      Finset.single_le_sum (f := fun j => pos (-(1 / 128) - u j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h3 : (1 / 128 : ℝ) ≤ pos (-(1 / 128) - u i) := le_max_of_le_left (by linarith)
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 128) h3 2
    linarith
  rw [pgrad_norm, div_pow, negv_norm_sq, rt_sq, le_div_iff₀ (rt_arg_pos u)]
  linarith

lemma pgrad_nonpos (u : Chain n) (i : Fin (n + 1)) : pgrad u i ≤ 0 := by
  rw [pgrad_apply]
  have := div_nonneg (pos_nonneg (-(1 / 128) - u i)) (rt_pos u).le
  linarith

lemma pen_nonneg (u : Chain n) : 0 ≤ pen u := by
  unfold pen; linarith [rt_ge u]

lemma negv_norm_le (u : Chain n) : ‖negv u‖ ≤ ‖u‖ := by
  have h : ‖negv u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    rw [negv_apply]
    have h0 := pos_nonneg (-(1 / 128) - u i)
    have h1 : pos (-(1 / 128) - u i) ≤ |u i| := by
      apply max_le _ (abs_nonneg _)
      have := neg_abs_le (u i)
      linarith
    have := pow_le_pow_left₀ h0 h1 2
    rwa [sq_abs] at this
  exact le_of_sq_le_sq h (norm_nonneg u) |>.trans le_rfl

lemma pen_le (u : Chain n) : pen u ≤ ‖u‖ := by
  have h := rt_sq u
  have h2 := negv_norm_sq u
  have hp := rt_pos u
  have hn := norm_nonneg (negv u)
  have h3 : rt u ≤ 1 / 128 + ‖negv u‖ := by
    by_contra hc
    push Not at hc
    nlinarith
  unfold pen
  linarith [negv_norm_le u]

lemma pgrad_radial (u : Chain n) : 0 ≤ ⟪pgrad u, u⟫ := by
  have hp := rt_pos u
  unfold pgrad
  rw [inner_smul_left, inner_negv, RCLike.conj_to_real]
  have h : ∑ i : Fin (n + 1), pos (-(1 / 128) - u i) * u i ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rcases le_or_gt (-(1 / 128) - u i) 0 with h1 | h1
    · rw [pos_of_nonpos h1]; simp
    · rw [pos_of_nonneg h1.le]
      nlinarith
  have h2 : 0 ≤ 1 / rt u := by positivity
  nlinarith

lemma negv_lipschitz (u u' : Chain n) : ‖negv u - negv u'‖ ≤ ‖u - u'‖ := by
  have h : ‖negv u - negv u'‖ ^ 2 ≤ ‖u - u'‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    simp only [PiLp.sub_apply, negv_apply]
    have h1 := pos_lipschitz (-(1 / 128) - u i) (-(1 / 128) - u' i)
    have e : -(1 / 128 : ℝ) - u i - (-(1 / 128) - u' i) = -(u i - u' i) := by ring
    rw [e, abs_neg] at h1
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, sq_abs] at this
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma rt_lipschitz (u u' : Chain n) : |rt u - rt u'| ≤ ‖negv u - negv u'‖ := by
  have hp := rt_pos u
  have hp' := rt_pos u'
  have h1 := rt_sq u
  have h2 := rt_sq u'
  have h3 := negv_norm_sq u
  have h4 := negv_norm_sq u'
  have h5 := negv_norm_le_rt u
  have h6 := negv_norm_le_rt u'
  have hn := norm_nonneg (negv u)
  have hn' := norm_nonneg (negv u')
  have hrev : |‖negv u‖ - ‖negv u'‖| ≤ ‖negv u - negv u'‖ := abs_norm_sub_norm_le _ _
  have hkey : |rt u - rt u'| * (rt u + rt u') = |‖negv u‖ - ‖negv u'‖| * (‖negv u‖ + ‖negv u'‖) := by
    rw [← abs_of_pos (by linarith : 0 < rt u + rt u'), ← abs_mul,
      ← abs_of_nonneg (by linarith : 0 ≤ ‖negv u‖ + ‖negv u'‖), ← abs_mul]
    congr 1
    nlinarith
  have hle : |rt u - rt u'| * (rt u + rt u') ≤ |‖negv u‖ - ‖negv u'‖| * (rt u + rt u') := by
    rw [hkey]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  exact (le_of_mul_le_mul_right hle (by linarith)).trans hrev

lemma pgrad_lipschitz (u u' : Chain n) : ‖pgrad u - pgrad u'‖ ≤ 256 * ‖u - u'‖ := by
  have hp := rt_pos u
  have hp' := rt_pos u'
  have hg := rt_ge u
  have hg' := rt_ge u'
  have hN := negv_lipschitz u u'
  have hr := rt_lipschitz u u'
  have e : pgrad u - pgrad u' =
      (-(1 / rt u)) • (negv u - negv u') + ((rt u - rt u') / (rt u * rt u')) • negv u' := by
    unfold pgrad
    have hc : (rt u - rt u') / (rt u * rt u') = -(1 / rt u) + 1 / rt u' := by
      field_simp; ring
    rw [hc]
    module
  rw [e]
  have h1 : ‖(-(1 / rt u)) • (negv u - negv u')‖ ≤ 128 * ‖u - u'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have : 1 / rt u ≤ 128 := by
      rw [div_le_iff₀ hp]; linarith
    nlinarith [norm_nonneg (negv u - negv u'), norm_nonneg (u - u')]
  have h2 : ‖((rt u - rt u') / (rt u * rt u')) • negv u'‖ ≤ 128 * ‖u - u'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < rt u * rt u')]
    have h3 := negv_norm_le_rt u'
    have h4 : |rt u - rt u'| / (rt u * rt u') * ‖negv u'‖ ≤ |rt u - rt u'| / rt u := by
      have e4 : |rt u - rt u'| / (rt u * rt u') * ‖negv u'‖ =
          |rt u - rt u'| / rt u * (‖negv u'‖ / rt u') := by field_simp
      rw [e4]
      have h6 : ‖negv u'‖ / rt u' ≤ 1 := (div_le_one hp').mpr h3
      have h7 : 0 ≤ |rt u - rt u'| / rt u := by positivity
      nlinarith
    have h5 : |rt u - rt u'| / rt u ≤ 128 * ‖u - u'‖ := by
      rw [div_le_iff₀ hp]
      nlinarith [norm_nonneg (u - u'), abs_nonneg (rt u - rt u')]
    linarith
  calc _ ≤ ‖(-(1 / rt u)) • (negv u - negv u')‖ +
        ‖((rt u - rt u') / (rt u * rt u')) • negv u'‖ := norm_add_le _ _
    _ ≤ 256 * ‖u - u'‖ := by linarith

lemma negv_trunc (m : ℕ) (u : Chain n) (hs : ∀ i : Fin (n + 1), m ≤ i.val → |u i| ≤ 1 / 128) :
    negv (trunc (m + 1) u) = negv u := by
  ext i
  rw [negv_apply, negv_apply, trunc_apply]
  by_cases h : i.val < m + 1
  · rw [ifPos h]
  · have hi := hs i (by omega)
    have h1 := neg_abs_le (u i)
    rw [ifNeg h, pos_of_nonpos (by norm_num), pos_of_nonpos (by linarith)]

lemma pen_trunc (m : ℕ) (u : Chain n) (hs : ∀ i : Fin (n + 1), m ≤ i.val → |u i| ≤ 1 / 128) :
    pen (trunc (m + 1) u) = pen u := by
  unfold pen rt
  rw [← negv_norm_sq, ← negv_norm_sq, negv_trunc m u hs]

lemma pgrad_trunc (m : ℕ) (u : Chain n) (hs : ∀ i : Fin (n + 1), m ≤ i.val → |u i| ≤ 1 / 128) :
    pgrad (trunc (m + 1) u) = pgrad u := by
  unfold pgrad rt
  rw [← negv_norm_sq, ← negv_norm_sq, negv_trunc m u hs]

lemma pgrad_zero_beyond (m : ℕ) (u : Chain n)
    (hs : ∀ i : Fin (n + 1), m ≤ i.val → |u i| ≤ 1 / 128) (k : Fin (n + 1)) (hk : m ≤ k.val) :
    pgrad u k = 0 := by
  rw [pgrad_apply]
  have hi := hs k hk
  have h1 := neg_abs_le (u k)
  rw [pos_of_nonpos (by linarith)]
  simp

end LongTails.Proofs.AgingChainPenalty
