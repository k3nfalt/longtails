import LongTails.Proofs.BarrierSaddleChain

namespace LongTails.Proofs.BarrierSaddleJets

open BarrierSaddleProfiles BarrierSaddleSwitch BarrierSaddleCritical BarrierSaddleChain
open ThirdOrderAffineCalculus ProductCompositionJets
open RelativeHessianJetBounds (energy)
open scoped RealInnerProductSpace

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {v : Fin (m + 1) → E}

lemma gate_bounds (i : Fin (m + 1)) (t : ℝ) :
    |gate i t| ≤ 1 ∧ |g₁ i t| ≤ 2 ^ 32 ∧ |g₂ i t| ≤ 2 ^ 32 ∧ |g₃ i t| ≤ 2 ^ 32 := by
  by_cases h : i = 0
  · norm_num [gate,g₁,g₂,g₃,h]
  simp only [gate,g₁,g₂,g₃,h,ite_false]
  obtain ⟨a,b,c,d⟩ := jets (9 / 4) t
  obtain ⟨e,f,g,j⟩ := jets (9 / 4) (-t)
  refine ⟨(abs_of_nonneg (A_bounds _).1).trans_le (A_bounds _).2, ?_, ?_, ?_⟩
  all_goals
    simp only [A₁,A₂,A₃,abs_le] at *
    constructor <;> linarith

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma value_bound (v : Fin (m + 1) → E) (x : E) :
    |chain v x| ≤ 1024 * (m + 1 : ℕ) := by
  have h (i : Fin (m + 1)) : |link v i x| ≤ 1024 := by
    unfold link RidgeJets.value
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hb := BarrierSaddleBounds.values ⟪v i, x⟫
    have hh := mul_le_mul (gate_bounds i ⟪v (i - 1), x⟫).1 hb.2.2 (abs_nonneg _) (by norm_num)
    linarith [hb.1]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp [mul_comm]))

set_option maxHeartbeats 800000 in
lemma link_bounds (hv : Orthonormal ℝ v) (x : E) (i : Fin (m + 1)) (u w : E) :
    ‖gradient (link v i) x‖ ≤ 2 ^ 68 ∧
    ‖fderiv ℝ (gradient (link v i)) x‖ ≤ 2 ^ 68 ∧
    ‖fderiv ℝ (fderiv ℝ (gradient (link v i))) x u w‖ ≤
      2 ^ 68 * energy (v (i - 1)) (v i) u * energy (v (i - 1)) (v i) w := by
  let a := v (i - 1)
  let b := v i
  have ha : ‖a‖ ≤ 1 := (hv.norm_eq_one _).le
  have hb : ‖b‖ ≤ 1 := (hv.norm_eq_one _).le
  have hU : 0 ≤ energy a b u := by unfold energy; positivity
  have hV : 0 ≤ energy a b w := by unfold energy; positivity
  have hau : |⟪a, u⟫| ≤ energy a b u := le_add_of_nonneg_right (abs_nonneg _)
  have hav : |⟪a, w⟫| ≤ energy a b w := le_add_of_nonneg_right (abs_nonneg _)
  have hbu : |⟪b, u⟫| ≤ energy a b u := le_add_of_nonneg_left (abs_nonneg _)
  have hbv : |⟪b, w⟫| ≤ energy a b w := le_add_of_nonneg_left (abs_nonneg _)
  have hm : (0 : ℝ) ≤ 2 ^ 32 := by norm_num
  obtain ⟨q₀,q₁,q₂,q₃⟩ := gate_bounds i ⟪a, x⟫
  obtain ⟨b₀,_,p₀⟩ := BarrierSaddleBounds.values ⟪b, x⟫
  obtain ⟨b₁,b₂,b₃,p₁,p₂,p₃⟩ := BarrierSaddleBounds.bounds ⟪b, x⟫
  have hg := RidgeJets.jet_bounds (smooth_gate i) (dg i) (dg₁ i) (dg₂ i) a x u w hm hU hV ha hau hav
    (q₀.trans (by norm_num)) q₁ q₂ q₃
  have hp := RidgeJets.jet_bounds smooth_P dP dP₁ dP₂ b x u w hm hU hV hb hbu hbv
    (p₀.trans (by norm_num)) (p₁.trans (by norm_num)) p₂ p₃
  have hbj := RidgeJets.jet_bounds smooth_B dB dB₁ dB₂ b x u w hm hU hV hb hbu hbv
    (b₀.trans (by norm_num)) (b₁.trans (by norm_num)) b₂ b₃
  have hG := RidgeJets.smooth (smooth_gate i) a
  have hP := RidgeJets.smooth smooth_P b
  have hB := RidgeJets.smooth smooth_B b
  have hval := And.intro hg.1 hp.1
  have hgrad := And.intro hg.2.1 hp.2.1
  have h1 := product_gradient_bound hG hP x hm hval hgrad
  have h2 := product_hessian_bound hG hP x hm hval hgrad
    ⟨RidgeJets.hessian_norm (smooth_gate i) (dg i) (dg₁ i) _ _ hm ha q₂,
      RidgeJets.hessian_norm smooth_P dP dP₁ _ _ hm hb p₂⟩
  have h3 := product_third_bound hG hP x u w hm hU hV hval hgrad
    ⟨hg.2.2.1, hp.2.2.1⟩ ⟨hg.2.2.2.1, hp.2.2.2.1⟩ ⟨hg.2.2.2.2.1, hp.2.2.2.2.1⟩
    ⟨hg.2.2.2.2.2.1, hp.2.2.2.2.2.1⟩ ⟨hg.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
    ⟨hg.2.2.2.2.2.2.2, hp.2.2.2.2.2.2.2⟩
  unfold link
  rw [difference_gradient hB (hG.mul hP), difference_hessian hB (hG.mul hP),
    difference_third hB (hG.mul hP), sub_apply, sub_apply]
  refine ⟨(norm_sub_le _ _).trans ((add_le_add hbj.2.1 h1).trans (by norm_num)),
    (norm_sub_le _ _).trans ((add_le_add (RidgeJets.hessian_norm smooth_B dB dB₁ _ _ hm hb b₂)
      h2).trans (by norm_num)), ?_⟩
  apply (norm_sub_le _ _).trans ((add_le_add hbj.2.2.2.2.2.2.2 h3).trans _)
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hU) hV

lemma chain_bounds (hv : Orthonormal ℝ v) (x : E) :
    ‖gradient (chain v) x‖ ≤ 2 ^ 68 * (m + 1 : ℕ) ∧
    ‖fderiv ℝ (gradient (chain v)) x‖ ≤ 2 ^ 68 * (m + 1 : ℕ) ∧
    ‖fderiv ℝ (fderiv ℝ (gradient (chain v))) x‖ ≤ 2 ^ 70 := by
  have hl (i : Fin (m + 1)) (_ : i ∈ Finset.univ) := smooth_link v i
  unfold chain
  rw [sum_gradient Finset.univ hl, sum_hessian Finset.univ hl, sum_third Finset.univ hl]
  refine ⟨(norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ =>
    (link_bounds hv x i 0 0).1)).trans_eq (by simp [mul_comm])),
    (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ =>
    (link_bounds hv x i 0 0).2.1)).trans_eq (by simp [mul_comm])), ?_⟩
  apply le_trans (b := (2 : ℝ) ^ 68 * 4) _ (by norm_num)
  apply SparseTensorBounds.sum_tensor_bound _ (fun i => energy (v (i - 1)) (v i))
    (by norm_num) (by norm_num) _ (fun i u w => (link_bounds hv x i u w).2.2)
  intro y
  have hb := RelativeHessianGuard.bessel hv y
  have hh : ∑ i, ⟪v (i - 1), y⟫ ^ 2 = ∑ i, ⟪v i, y⟫ ^ 2 :=
    Equiv.sum_comp (Equiv.subRight 1) (fun i => ⟪v i, y⟫ ^ 2)
  calc
    _ ≤ ∑ i, (2 * ⟪v (i - 1), y⟫ ^ 2 + 2 * ⟪v i, y⟫ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      unfold energy
      nlinarith [sq_abs ⟪v (i - 1), y⟫, sq_abs ⟪v i, y⟫,
        sq_nonneg (|⟪v (i - 1), y⟫| - |⟪v i, y⟫|)]
    _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hh]; linarith

lemma third_zero (hv : Orthonormal ℝ v) (x : E) (hx : ‖gradient (chain v) x + x‖ < 1 / 4) :
    fderiv ℝ (fderiv ℝ (gradient (chain v))) x = 0 := by
  have hs (i : Fin (m + 1)) : |BarrierSaddleCritical.slope ⟪v i, x⟫ (weight v x i) (reward v x i)| < 1 / 4 := by
    rw [← gradient_coordinate hv]
    exact lt_of_le_of_lt (abs_real_inner_le_norm _ _) (by rwa [hv.norm_eq_one, mul_one])
  have hg (i : Fin (m + 1)) :=
    stable_gate (weight_nonneg v x i) (reward_nonneg v x i) (hs i)
  unfold chain
  rw [sum_third Finset.univ (f := link v) (fun i _ => smooth_link v i)]
  apply Finset.sum_eq_zero
  intro i _
  have hw : weight v x i = 0 ∨ weight v x i = 1 := by
    unfold weight gate
    split
    · exact Or.inr rfl
    · exact (hg _).1
  obtain ⟨hb,hp⟩ := stable_jets hw (reward_nonneg v x i) (hs i)
  have hj : g₁ i ⟪v (i - 1), x⟫ = 0 ∧ g₂ i ⟪v (i - 1), x⟫ = 0 ∧ g₃ i ⟪v (i - 1), x⟫ = 0 := by
    obtain ⟨_,a,b,c⟩ := hg (i - 1)
    simp [g₁,g₂,g₃,a,b,c]
  have hG := RidgeJets.smooth (smooth_gate i) (v (i - 1))
  have hP := RidgeJets.smooth smooth_P (v i)
  ext u w
  unfold link
  rw [difference_third (RidgeJets.smooth smooth_B _) (hG.mul hP), sub_apply, sub_apply,
    product_third_apply hG hP]
  simp [RidgeJets.third_apply smooth_B dB dB₁ dB₂,
    RidgeJets.third_apply smooth_P dP dP₁ dP₂,
    RidgeJets.third_apply (smooth_gate i) (dg i) (dg₁ i) (dg₂ i),
    RidgeJets.hessian_apply (smooth_gate i) (dg i) (dg₁ i),
    RidgeJets.gradient_eq (dg i), hj.1, hj.2.1, hj.2.2, hp, hb]

end LongTails.Proofs.BarrierSaddleJets
