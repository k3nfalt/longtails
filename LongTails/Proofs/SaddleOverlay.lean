import LongTails.Proofs.SaddleProfiles
import LongTails.Proofs.RelativeHessianLocalized

namespace LongTails.Proofs.SaddleOverlay

open SaddleProfiles ThirdOrderAffineCalculus RelativeHessianJetBounds
open scoped RealInnerProductSpace BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {m : ℕ}

noncomputable section

def link (a b x : E) : ℝ := RidgeJets.value switch a x * RidgeJets.value rise b x
def links (v : Fin (m + 1) → E) (x : E) : ℝ := ∑ i : Fin m, link (v i.castSucc) (v i.succ) x
def raw (v : Fin (m + 1) → E) (x : E) : ℝ := RidgeJets.value rise (v 0) x + links v x

def K : ℝ := 2 ^ 80
def overlay (v : Fin (m + 1) → E) (x : E) : ℝ := (1 / K ^ 2) * raw v (K • x)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma link_smooth (a b : E) : ContDiff ℝ 3 (link a b) :=
  (RidgeJets.smooth switch_smooth a).mul (RidgeJets.smooth rise_smooth b)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma links_smooth (v : Fin (m + 1) → E) : ContDiff ℝ 3 (links v) :=
  ContDiff.sum (fun (i : Fin m) _ => link_smooth (v i.castSucc) (v i.succ))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma raw_smooth (v : Fin (m + 1) → E) : ContDiff ℝ 3 (raw v) :=
  (RidgeJets.smooth rise_smooth _).add (links_smooth v)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma smooth (v : Fin (m + 1) → E) : ContDiff ℝ 3 (overlay v) :=
  contDiff_const.mul ((raw_smooth v).comp (show ContDiff ℝ 3 (fun x : E => K • x) by fun_prop))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma raw_bound (v : Fin (m + 1) → E) (x : E) : |raw v x| ≤ 512 * (m + 1 : ℕ) := by
  have h (a b : E) : |link a b x| ≤ 512 := by
    obtain ⟨ha, ha', _⟩ := switch_bounds ⟪a, x⟫
    obtain ⟨hb, hb', _⟩ := rise_bounds ⟪b, x⟫
    unfold link RidgeJets.value
    rw [abs_of_nonneg (mul_nonneg ha hb)]
    nlinarith
  have hs : |links v x| ≤ (m : ℝ) * 512 := by
    calc
      _ ≤ ∑ i : Fin m, |link (v i.castSucc) (v i.succ) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin m, (512 : ℝ) := Finset.sum_le_sum (fun i _ => h _ _)
      _ = _ := by simp
  have ha : |RidgeJets.value rise (v 0) x| ≤ 256 := by
    rw [RidgeJets.value, abs_of_nonneg (rise_bounds _).1]
    exact (rise_bounds _).2.1
  exact (abs_add_le _ _).trans (by push_cast; linarith)

lemma link_bounds (a b x : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖gradient (link a b) x‖ ≤ 2 ^ 65 ∧ ‖fderiv ℝ (gradient (link a b)) x‖ ≤ 2 ^ 66 := by
  have hs := RidgeJets.smooth switch_smooth a
  have hr := RidgeJets.smooth rise_smooth b
  obtain ⟨ha₀, ha₀', ha₁, ha₂, _⟩ := switch_bounds ⟪a, x⟫
  obtain ⟨hb₀, hb₀', hb₁, hb₂, _⟩ := rise_bounds ⟪b, x⟫
  have hv : |RidgeJets.value switch a x| ≤ 2 ^ 32 ∧ |RidgeJets.value rise b x| ≤ 2 ^ 32 := by
    unfold RidgeJets.value
    rw [abs_of_nonneg ha₀, abs_of_nonneg hb₀]
    constructor <;> linarith
  have hg : ‖gradient (RidgeJets.value switch a) x‖ ≤ 2 ^ 32 ∧
      ‖gradient (RidgeJets.value rise b) x‖ ≤ 2 ^ 32 := by
    rw [RidgeJets.gradient_eq switch_first, RidgeJets.gradient_eq rise_first]
    simp only [norm_smul, Real.norm_eq_abs]
    exact ⟨(mul_le_of_le_one_right (abs_nonneg _) ha).trans (by linarith),
      (mul_le_of_le_one_right (abs_nonneg _) hb).trans hb₁⟩
  have hM : (0 : ℝ) ≤ 2 ^ 32 := by norm_num
  have h₁ := RidgeJets.hessian_norm switch_smooth switch_first switch_second a x hM ha
    (ha₂.trans (by norm_num))
  have h₂ := RidgeJets.hessian_norm rise_smooth rise_first rise_second b x hM hb hb₂
  unfold link
  constructor
  · convert ProductCompositionJets.product_gradient_bound hs hr x hM hv hg using 1
    norm_num
  · convert ProductCompositionJets.product_hessian_bound hs hr x hM hv hg ⟨h₁, h₂⟩ using 1
    norm_num

lemma link_third (a b x u w : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖fderiv ℝ (fderiv ℝ (gradient (link a b))) x u w‖ ≤
      2 ^ 67 * energy a b u * energy a b w := by
  have hu : 0 ≤ energy a b u := by unfold energy; positivity
  have hw : 0 ≤ energy a b w := by unfold energy; positivity
  have hM : (0 : ℝ) ≤ 2 ^ 32 := by norm_num
  obtain ⟨ha₀, ha₀', ha₁, ha₂, ha₃⟩ := switch_bounds ⟪a, x⟫
  obtain ⟨hb₀, hb₀', hb₁, hb₂, hb₃⟩ := rise_bounds ⟪b, x⟫
  obtain ⟨a₀, a₁, au, aw, a₂u, a₂w, auw, a₃⟩ :=
    RidgeJets.jet_bounds switch_smooth switch_first switch_second switch_third a x u w hM hu hw ha
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
      (by rw [abs_of_nonneg ha₀]; linarith) (ha₁.trans (by norm_num))
      (ha₂.trans (by norm_num)) (ha₃.trans (by norm_num))
  obtain ⟨b₀, b₁, bu, bw, b₂u, b₂w, buw, b₃⟩ :=
    RidgeJets.jet_bounds rise_smooth rise_first rise_second rise_third b x u w hM hu hw hb
      (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      (by rw [abs_of_nonneg hb₀]; linarith) hb₁ hb₂ hb₃
  unfold link
  convert ProductCompositionJets.product_third_bound (RidgeJets.smooth switch_smooth a)
    (RidgeJets.smooth rise_smooth b) x u w hM hu hw ⟨a₀, b₀⟩ ⟨a₁, b₁⟩ ⟨au, bu⟩
    ⟨aw, bw⟩ ⟨a₂u, b₂u⟩ ⟨a₂w, b₂w⟩ ⟨auw, buw⟩ ⟨a₃, b₃⟩ using 1
  norm_num

lemma raw_gradient (v : Fin (m + 1) → E) (x : E) :
    gradient (raw v) x = rise₁ ⟪v 0, x⟫ • v 0 +
      ∑ i : Fin m, gradient (link (v i.castSucc) (v i.succ)) x := by
  have h := combination_gradient (RidgeJets.smooth rise_smooth (v 0)) (links_smooth v) 1 1 x
  unfold links at h
  simpa only [one_mul, one_smul, RidgeJets.gradient_eq rise_first,
    sum_gradient Finset.univ (fun (i : Fin m) _ => link_smooth (v i.castSucc) (v i.succ))] using! h

lemma raw_hessian (v : Fin (m + 1) → E) (x : E) :
    fderiv ℝ (gradient (raw v)) x = fderiv ℝ (gradient (RidgeJets.value rise (v 0))) x +
      ∑ i : Fin m, fderiv ℝ (gradient (link (v i.castSucc) (v i.succ))) x := by
  have h := combination_hessian (RidgeJets.smooth rise_smooth (v 0)) (links_smooth v) 1 1 x
  unfold links at h
  simpa only [one_mul, one_smul,
    sum_hessian Finset.univ (fun (i : Fin m) _ => link_smooth (v i.castSucc) (v i.succ))] using! h

lemma raw_third {v : Fin (m + 1) → E} (hv : Orthonormal ℝ v) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (gradient (raw v))) x‖ ≤ 2 ^ 70 := by
  have h := combination_third (RidgeJets.smooth rise_smooth (v 0)) (links_smooth v) 1 1 x
  unfold links at h
  simp only [one_mul, one_smul,
    sum_third Finset.univ (fun (i : Fin m) _ => link_smooth (v i.castSucc) (v i.succ))] at h
  have ha := RidgeJets.third_norm rise_smooth rise_first rise_second rise_third (v 0) x
    (by norm_num : (0 : ℝ) ≤ 2 ^ 32) (hv.norm_eq_one _).le (rise_bounds _).2.2.2.2
  have hb := SparseTensorBounds.sum_tensor_bound
    (fun i : Fin m => fderiv ℝ (fderiv ℝ (gradient (link (v i.castSucc) (v i.succ)))) x)
    (fun i => energy (v i.castSucc) (v i.succ))
    (by norm_num : (0 : ℝ) ≤ 2 ^ 67) (by norm_num : (0 : ℝ) ≤ 4)
    (chain_energy v (RelativeHessianGuard.bessel hv))
    (fun i u w => link_third _ _ _ _ _ (hv.norm_eq_one _).le (hv.norm_eq_one _).le)
  unfold raw links
  rw [h]
  apply (ContinuousLinearMap.opNorm_add_le _ _).trans
  linarith

lemma raw_lower_jets {v : Fin (m + 1) → E} (hv : Orthonormal ℝ v) (x : E) :
    ‖gradient (raw v) x‖ ≤ 2 ^ 65 * (m + 1 : ℕ) ∧
    ‖fderiv ℝ (gradient (raw v)) x‖ ≤ 2 ^ 66 * (m + 1 : ℕ) := by
  have h (i : Fin m) := link_bounds (v i.castSucc) (v i.succ) x
    (hv.norm_eq_one _).le (hv.norm_eq_one _).le
  have hg := norm_sum_le (Finset.univ : Finset (Fin m))
    (fun i => gradient (link (v i.castSucc) (v i.succ)) x)
  have hH := norm_sum_le (Finset.univ : Finset (Fin m))
    (fun i => fderiv ℝ (gradient (link (v i.castSucc) (v i.succ))) x)
  have hg' := hg.trans (Finset.sum_le_sum (fun i _ => (h i).1))
  have hH' := hH.trans (Finset.sum_le_sum (fun i _ => (h i).2))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hg' hH'
  have ha := RidgeJets.hessian_norm rise_smooth rise_first rise_second (v 0) x
    (by norm_num : (0 : ℝ) ≤ 2 ^ 32) (hv.norm_eq_one _).le (rise_bounds _).2.2.2.1
  rw [raw_gradient, raw_hessian]
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_smul, hv.norm_eq_one, Real.norm_eq_abs]
    push_cast
    linarith [(rise_bounds ⟪v 0, x⟫).2.2.1]
  · exact (norm_add_le _ _).trans (by push_cast; linarith)

end

end LongTails.Proofs.SaddleOverlay
