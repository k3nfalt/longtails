import LongTails.Proofs.EscapeChainInvariance

namespace LongTails.Proofs.CurvatureBlock

open scoped RealInnerProductSpace BigOperators
open EscapeChainFunction EscapeChainGates EscapeChainSmooth EscapeChainJets
open EscapeChainCount EscapeChainCoordinates EscapeChainCertificate EscapeChainRegularity
open ThirdOrderAffineCalculus ThirdOrderJetDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {M K : ℕ} {u v : ℕ → E}

def Bound (f : E → ℝ) (x : E) (A : ℝ) : Prop :=
  |f x| ≤ A ∧ ‖gradient f x‖ ≤ A ∧ ‖fderiv ℝ (gradient f) x‖ ≤ A

omit [FiniteDimensional ℝ E] in
lemma of_jet {f : E → ℝ} {x : E} {A : ℝ}
    (h : ∀ w, JetBound f x w 0 A A A A ‖w‖ 0) : Bound f x A :=
  ⟨(h 0).val, (h 0).grad, ContinuousLinearMap.opNorm_le_bound _
    ((abs_nonneg _).trans (h 0).val) (fun w => (h w).hu)⟩

lemma mul {f g : E → ℝ} {A B : ℝ} {x : E} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (ha : Bound f x A) (hb : Bound g x B) : Bound (fun y => f y * g y) x (4 * A * B) := by
  obtain ⟨a, b, c⟩ := ha
  obtain ⟨d, e, h⟩ := hb
  have A0 := (abs_nonneg _).trans a
  have B0 := (abs_nonneg _).trans d
  have AB := mul_nonneg A0 B0
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul a d (abs_nonneg _) A0).trans (by linarith)
  · rw [ProductCompositionJets.product_gradient hf hg]
    exact (norm_add_le _ _).trans ((add_le_add (smul_le a e A0) (smul_le d b B0)).trans
      (by linarith))
  · refine (product_hessian_norm hf hg x).trans ?_
    calc
      _ ≤ A * B + 2 * A * B + B * A := by gcongr
      _ = _ := by ring

lemma zero_left {f g : E → ℝ} {x : E} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (ha : Bound f x 0) : Bound (fun y => f y * g y) x 0 := by
  have h : Bound g x (max |g x| (max ‖gradient g x‖ ‖fderiv ℝ (gradient g) x‖)) :=
    ⟨le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  simpa only [mul_zero, zero_mul] using mul hf hg ha h

lemma combine {ι : Type*} (s : Finset ι) {F : ι → E → ℝ} {x : E} {C : ι → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ 3 (F i)) (hb : ∀ i ∈ s, Bound (F i) x (C i)) :
    Bound (fun y => ∑ i ∈ s, F i y) x (∑ i ∈ s, C i) := by
  unfold Bound
  rw [sum_gradient s hf, sum_hessian s hf]
  exact ⟨(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (hb i hi).1),
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (hb i hi).2.1),
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (hb i hi).2.2)⟩

omit [FiniteDimensional ℝ E] in
lemma Bound.mono {f : E → ℝ} {x : E} {A B : ℝ} (h : Bound f x A) (hab : A ≤ B) :
    Bound f x B := ⟨h.1.trans hab, h.2.1.trans hab, h.2.2.trans hab⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma energy {w : Fin M → E} (hw : Orthonormal ℝ w) (x : E) :
    ∑ i, ⟪w i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using hw.sum_inner_products_le (s := Finset.univ) x

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma synthesis {w : Fin M → E} (hw : Orthonormal ℝ w) {r a : Fin M → ℝ} {R A : ℝ}
    (hR : 0 ≤ R) (hA : 0 ≤ A) (ha : ∑ i, a i ^ 2 ≤ A ^ 2)
    (hr : ∀ i, |r i| ≤ R * |a i|) : ‖∑ i, r i • w i‖ ≤ R * A := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hR hA) (by decide : 2 ≠ 0)).mp
  rw [← real_inner_self_eq_norm_sq, hw.inner_sum, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (sq_nonneg R))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (hr i) 2
  rw [mul_pow, sq_abs, sq_abs] at h
  simpa [pow_two] using h

noncomputable def block (w : Fin M → E) (c : Fin M → ℝ) (x : E) : ℝ :=
  ∑ i, c i * RidgeJets.value sad (w i) x

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma block_smooth (w : Fin M → E) (c : Fin M → ℝ) : ContDiff ℝ 3 (block w c) :=
  ContDiff.sum fun i _ => contDiff_const.mul (sadR_smooth (w i))

lemma block_bound {w : Fin M → E} (hw : Orthonormal ℝ w) {x : E}
    (hx : ∑ i, ⟪w i, x⟫ ^ 2 ≤ 16) {c : Fin M → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ i, |c i| ≤ A) : Bound (block w c) x (2 ^ 22 * A) := by
  let F := fun i y => c i * RidgeJets.value sad (w i) y
  have hf : ∀ i ∈ Finset.univ, ContDiff ℝ 3 (F i) :=
    fun i _ => contDiff_const.mul (sadR_smooth (w i))
  unfold Bound block
  rw [sum_gradient _ hf, sum_hessian _ hf]
  refine ⟨?_, ?_, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, A * (2 * ⟪w i, x⟫ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hc i) (sad_abs_le _) (abs_nonneg _) hA
      _ ≤ _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; nlinarith
  · simp only [F, cmul_gradient (sadR_smooth _), RidgeJets.gradient_eq sad_hasDerivAt, smul_smul]
    refine le_trans (synthesis hw (a := fun i => ⟪w i, x⟫) (R := A * 36) (A := 4)
      (by positivity) (by norm_num) (by norm_num; exact hx) ?_) (by linarith)
    intro i
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hc i) (sad_jet_bounds _).2.1 (abs_nonneg _) hA
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro e
    simp only [F, sum_apply, cmul_hessian (sadR_smooth _),
      smul_apply, RidgeJets.hessian_apply sad_contDiff sad_hasDerivAt
        sad1_hasDerivAt, smul_smul]
    refine synthesis hw (a := fun i => ⟪w i, e⟫) (by positivity) (norm_nonneg e) (energy hw e) ?_
    intro i
    rw [abs_mul, abs_mul, ← mul_assoc, mul_comm (2 ^ 22 : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hc i) (sad_jets _).2.2.1 (abs_nonneg _) hA) (abs_nonneg _)

noncomputable def patch (K : ℕ) (u v : ℕ → E) (l : ℕ) (w : Fin M → E) (c : Fin M → ℝ)
    (x : E) : ℝ :=
  RelativeHessianCutoffSpatial.value (radius K) x *
    (prevGam u l x * (window u v l x * block w c x))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma patch_smooth (K : ℕ) (u v : ℕ → E) (l : ℕ) (w : Fin M → E) (c : Fin M → ℝ) :
    ContDiff ℝ 3 (patch K u v l w c) :=
  (RelativeHessianCutoffSpatial.smooth _).mul ((prevGam_smooth u l).mul
    ((window_smooth u v l).mul (block_smooth w c)))

lemma patch_bound (fr : Frame K u v) {l : ℕ} (hl : l < K) {w : Fin M → E}
    (hw : Orthonormal ℝ w) (x : E) (he : ∑ i, ⟪w i, x⟫ ^ 2 ≤ resid u v l x)
    {c : Fin M → ℝ} {A : ℝ} (hA : 0 ≤ A) (hc : ∀ i, |c i| ≤ A) :
    Bound (patch K u v l w c) x (sadConst u v x l * A) := by
  classical
  have hcut : Bound (RelativeHessianCutoffSpatial.value (radius K)) x 1 := by
    obtain ⟨hv, hg, hh, -⟩ := cut_bounds K x
    have hs := sqrt_succ_ge K
    have ht : (1 : ℝ) ≤ K + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    refine ⟨hv, hg.trans ?_, hh.trans ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
  have hg := prevGam_smooth u l
  have hwin := window_smooth u v l
  have ht := block_smooth w c
  have hχ := RelativeHessianCutoffSpatial.smooth (E := E) (radius K)
  unfold sadConst
  by_cases ha : active u v x l
  · rw [ite_eq_left ha]
    have h1 : Bound (prevGam u l) x (2 ^ 15) :=
      of_jet fun e => by simpa only [norm_zero] using prevGam_jet fr hl x e 0
    have h2 : Bound (window u v l) x 64 :=
      of_jet fun e => by simpa only [norm_zero] using window_jet fr hl.le x e 0
    have h3 := block_bound hw (he.trans ha.2) hA hc
    exact (mul hχ (hg.mul (hwin.mul ht)) hcut
      (mul hg (hwin.mul ht) h1 (mul hwin ht h2 h3))).mono (by linarith)
  rw [ite_eq_right ha, zero_mul]
  have hz : Bound (fun y => prevGam u l y * (window u v l y * block w c y)) x 0 := by
    unfold active at ha
    rw [not_and_or] at ha
    rcases ha with h | h
    · rw [not_or] at h
      exact zero_left hg (hwin.mul ht) (of_jet fun e => by
        simpa only [norm_zero] using prevGam_jet_zero (u := u) x e 0 h.1 (le_of_not_gt h.2))
    · have hq : 4 ≤ quarter u v l x := by unfold quarter; linarith
      have hw0 : Bound (window u v l) x 0 :=
        of_jet fun e => by simpa only [norm_zero] using window_jet_zero fr x e 0 hq
      rw [show (fun y => prevGam u l y * (window u v l y * block w c y)) =
        (fun y => window u v l y * (prevGam u l y * block w c y)) by funext; ring]
      exact zero_left hwin (hg.mul ht) hw0
  exact (mul hχ (hg.mul (hwin.mul ht)) hcut hz).mono (by norm_num)

end LongTails.Proofs.CurvatureBlock
