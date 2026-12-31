import LongTails.Proofs.PowerMarginPanelGram

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Gram

noncomputable def axis (G : Grid k d) := ∑ i, G i

noncomputable def mean (G : Grid k d) := (√k)⁻¹ • axis G

noncomputable def repeatVec (k : ℕ) (x : Point d) :=
  (√k)⁻¹ • (∑ i, embed (k:=k) i x)

lemma mean_repeat (G : Grid k d) (x : Point d) :
    ⟪mean G,x⟫ = ⟪G,repeatVec k x⟫ := by
  rw [mean,axis,repeatVec,real_inner_smul_left,real_inner_smul_right,
    sum_inner,inner_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [real_inner_comm _ G,embed_inner,real_inner_comm]

variable [NeZero k]

omit [NeZero k] in
lemma repeat_inner (x : Point d) (i : Fin k) :
    ⟪embed i x, repeatVec k x⟫ = (√k)⁻¹ * ‖x‖^2 := by
  rw [repeatVec,real_inner_smul_right,inner_sum]
  rw [sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,embed_norm]
  · intro j _ h
    simp [h.symm]
  simp

lemma repeated (x : Point d) : ‖repeatVec k x‖ = ‖x‖ := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),←real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [repeatVec]
  rw [real_inner_smul_left,sum_inner]
  simp_rw [repeat_inner]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  rw [sq_sqrt hk.le]

lemma average : (stdGaussian (Grid k d)).map mean = stdGaussian (Point d) := by
  apply law_grid (by unfold mean axis; fun_prop)
  exact fun x => ⟨repeatVec k x,repeated x,fun G => mean_repeat G x⟩

noncomputable def rad (k : ℕ) : ℝ := 2+2*(√k)⁻¹

lemma rad_range : rad k ∈ Set.Icc (2:ℝ) 4 := by
  have hh : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hv := inv_le_one_of_one_le₀ (one_le_sqrt.mpr hh)
  unfold rad
  constructor <;> linarith [show 0 ≤ (√k)⁻¹ by positivity]

noncomputable def coupled (i : Fin k) (G : Grid k d) :=
  (√(rad k))⁻¹ • (G i + mean G)

lemma joint (i : Fin k) : (stdGaussian (Grid k d)).map (coupled i) = stdGaussian (Point d) := by
  apply law_grid (by unfold coupled mean axis; fun_prop)
  intro t
  have hr : 0 < rad k := by linarith [(rad_range (k:=k)).1]
  refine ⟨(√(rad k))⁻¹ • (embed i t + repeatVec k t),?_,?_⟩
  · rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_smul,Real.norm_of_nonneg (by positivity),
      mul_pow,inv_pow,sq_sqrt hr.le,norm_add_sq_real,repeat_inner,embed_norm,repeated,
      ← div_eq_inv_mul,div_eq_iff hr.ne',rad]
    ring
  intro G
  rw [coupled,real_inner_smul_left,inner_add_left,real_inner_smul_right,inner_add_right,
    mean_repeat,real_inner_comm (embed i t) G,embed_inner,real_inner_comm t]

end Gram

end LongTails.Proofs.PowerMarginPanel
