import LongTails.Proofs.GaussNewtonMajorization
import LongTails.Proofs.CompositeProx
import LongTails.Proofs.NearZeroSumCalculus
import Mathlib.Topology.Order.IsLUB

open Set Filter
open scoped Topology
open scoped RealInnerProductSpace

namespace LongTails.Proofs.GaussNewtonWeakConvexity

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma reverse_model_bound (F : E → G) (J : E → E →L[ℝ] G) {L : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x y : E) :
    ‖F x + J x (y - x)‖ ≤ ‖F y‖ + L / 2 * ‖y - x‖ ^ 2 := by
  have hr := GaussNewtonMajorization.taylor_remainder F J hL hF hJ x (y - x)
  rw [add_sub_cancel] at hr
  have hn := norm_sub_norm_le (F x + J x (y - x)) (F y)
  rw [norm_sub_rev] at hn
  have heq : F y - (F x + J x (y - x)) = F y - F x - J x (y - x) := by abel
  rw [heq] at hn
  linarith

lemma residual_weakly_convex (F : E → G) (J : E → E →L[ℝ] G) {L : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) :
    StrongConvexOn univ (-L) (fun x ↦ ‖F x‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y
  have hsum : a • (x - z) + b • (y - z) = 0 := by
    calc
      _ = a • x + b • y - (a + b) • z := by module
      _ = 0 := by rw [hab]; simp [z]
  have hcombo : a • (F z + J z (x - z)) + b • (F z + J z (y - z)) = F z := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
      ← map_smul, ← map_smul, ← map_add, hsum, map_zero, add_zero]
  have hx : x - z = b • (x - y) := by
    dsimp [z]
    obtain rfl := eq_sub_of_add_eq hab
    module
  have hy : y - z = -a • (x - y) := by
    dsimp [z]
    obtain rfl := eq_sub_of_add_eq hab
    module
  have hvariance : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 =
      a * b * ‖x - y‖ ^ 2 := by
    rw [hx, hy, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]
    obtain rfl := eq_sub_of_add_eq hab
    ring
  have hbound : ‖F z‖ ≤ a * (‖F x‖ + L / 2 * ‖x - z‖ ^ 2) +
      b * (‖F y‖ + L / 2 * ‖y - z‖ ^ 2) := by
    calc
      ‖F z‖ = ‖a • (F z + J z (x - z)) + b • (F z + J z (y - z))‖ := by
        rw [hcombo]
      _ ≤ ‖a • (F z + J z (x - z))‖ + ‖b • (F z + J z (y - z))‖ := norm_add_le _ _
      _ = a * ‖F z + J z (x - z)‖ + b * ‖F z + J z (y - z)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (reverse_model_bound F J hL hF hJ z x) ha)
        (mul_le_mul_of_nonneg_left (reverse_model_bound F J hL hF hJ z y) hb)
  simp only [smul_eq_mul]
  change ‖F z‖ ≤ _
  nlinarith [hvariance]

lemma residual_add_quadratic_convex (F : E → G) (J : E → E →L[ℝ] G) {L : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) :
    ConvexOn ℝ univ (fun x ↦ ‖F x‖ + L / 2 * ‖x‖ ^ 2) := by
  have hh := strongConvexOn_iff_convex.mp (residual_weakly_convex F J hL hF hJ)
  simpa [neg_div, sub_neg_eq_add] using hh

noncomputable def normModel (F : E → G) (J : E → E →L[ℝ] G) (β : ℝ) (x h : E) : ℝ :=
  ‖F x + J x h‖ + β / 2 * ‖h‖ ^ 2

noncomputable def residualProx (F : E → G) (β : ℝ) (x y : E) : ℝ :=
  ‖F y‖ + β * ‖y - x‖ ^ 2

lemma normModel_strong (F : E → G) (J : E → E →L[ℝ] G) (β : ℝ) (x : E) :
    StrongConvexOn univ β (normModel F J β x) := by
  rw [strongConvexOn_iff_convex]
  simp only [normModel, add_sub_cancel_right]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have heq : F x + J x (a • u + b • v) =
      a • (F x + J x u) + b • (F x + J x v) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    simp
  change ‖F x + J x (a • u + b • v)‖ ≤ a • ‖F x + J x u‖ + b • ‖F x + J x v‖
  rw [heq]
  have hh := norm_add_le (a • (F x + J x u)) (b • (F x + J x v))
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
    smul_eq_mul] using hh

lemma residualProx_strong (F : E → G) (J : E → E →L[ℝ] G) {L β : ℝ}
    (hL : 0 ≤ L) (hβ : L ≤ β) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x : E) :
    StrongConvexOn univ β (residualProx F β x) := by
  have hh := OracleTemplate.NearZeroSum.strong_convex_add_quadratic
    (β := 2 * β) (k := 0) (residual_weakly_convex F J hL hF hJ) x
  have hs : StrongConvexOn univ (-L + 2 * β) (residualProx F β x) := by
    change StrongConvexOn univ (-L + 2 * β) (fun y ↦ ‖F y‖ + β * ‖y - x‖ ^ 2)
    simpa only [ mul_div_cancel_left₀ β (by norm_num : (2 : ℝ) ≠ 0),
      add_zero] using hh
  exact hs.mono (by linarith)

lemma normModel_gap (F : E → G) (J : E → E →L[ℝ] G) (β : ℝ) (x p : E)
    (hp : IsMinOn (normModel F J β x) univ p) :
    β / 2 * ‖p‖ ^ 2 ≤ ‖F x‖ - normModel F J β x p := by
  have hh := OracleTemplate.Composite.strong_minimum_bound (normModel_strong F J β x) hp 0
  simpa [normModel] using hh

lemma residualProx_ge_normModel (F : E → G) (J : E → E →L[ℝ] G) {L β : ℝ}
    (hL : 0 ≤ L) (hβ : L ≤ β) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x y : E) :
    normModel F J β x (y - x) ≤ residualProx F β x y := by
  have hh := reverse_model_bound F J hL hF hJ x y
  have hcoeff := mul_le_mul_of_nonneg_right hβ (sq_nonneg ‖y - x‖)
  dsimp [normModel, residualProx]
  linarith

lemma normModel_majorization (F : E → G) (J : E → E →L[ℝ] G) {L β : ℝ}
    (hL : 0 ≤ L) (hβ : L ≤ β) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E) :
    ‖F (x + h)‖ ≤ normModel F J β x h := by
  have hh := GaussNewtonMajorization.norm_majorization F J hL hF hJ x h
  have hcoeff := mul_le_mul_of_nonneg_right hβ (sq_nonneg ‖h‖)
  dsimp [normModel]
  linarith

lemma model_prox_distance_sq (F : E → G) (J : E → E →L[ℝ] G) {L β : ℝ}
    (hL : 0 ≤ L) (hβ : L ≤ β) (hβ0 : 0 < β)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x p z : E)
    (hp : IsMinOn (normModel F J β x) univ p)
    (hz : IsMinOn (residualProx F β x) univ z) :
    ‖x + p - z‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have hstrong := OracleTemplate.Composite.strong_minimum_bound
    (residualProx_strong F J hL hβ hF hJ x) hz (x + p)
  have hupper : residualProx F β x (x + p) ≤ normModel F J β x p + β * ‖p‖ ^ 2 := by
    have hh := normModel_majorization F J hL hβ hF hJ x p
    simpa [residualProx] using add_le_add_right hh (β * ‖p‖ ^ 2)
  have hlower : normModel F J β x p ≤ residualProx F β x z :=
    (hp (mem_univ (z - x))).trans (residualProx_ge_normModel F J hL hβ hF hJ x z)
  have hh : β * (‖x + p - z‖ ^ 2 - 2 * ‖p‖ ^ 2) ≤ 0 := by nlinarith
  by_contra hn
  have hf := mul_pos hβ0 (sub_pos.mpr (lt_of_not_ge hn))
  linarith

lemma strongConvex_minimum_exists [CompleteSpace E] (f : E → ℝ) {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) (hcont : Continuous f)
    (hbelow : BddBelow (range f)) : ∃ z, IsMinOn f univ z := by
  obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sInf (range_nonempty f) hbelow
  choose v hv using hmem
  have hlower (x : E) : sInf (range f) ≤ f x := csInf_le hbelow (mem_range_self x)
  have hcauchy : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hδ : sInf (range f) < sInf (range f) + μ * ε ^ 2 / 16 :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' := hN m hm
    have hn' := hN n hn
    rw [← hv m] at hm'
    rw [← hv n] at hn'
    have hmid := hf.2 (mem_univ (v m)) (mem_univ (v n))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hlow := hlower ((1 / 2 : ℝ) • v m + (1 / 2 : ℝ) • v n)
    simp only [smul_eq_mul] at hmid
    have hpositive := mul_pos hμ (sq_pos_of_pos hε)
    have hsq : μ * ‖v m - v n‖ ^ 2 < μ * ε ^ 2 := by nlinarith
    have hsq' : ‖v m - v n‖ ^ 2 < ε ^ 2 := (mul_lt_mul_iff_right₀ hμ).mp hsq
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq'
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hvalue : Tendsto (f ∘ v) atTop (𝓝 (sInf (range f))) := by
    simpa only [Function.comp_def, hv] using hu
  have heq : f z = sInf (range f) := tendsto_nhds_unique (hcont.tendsto z |>.comp hz) hvalue
  refine ⟨z, fun y _ ↦ ?_⟩
  rw [heq]
  exact hlower y

lemma normModel_minimum_exists [CompleteSpace E] (F : E → G)
    (J : E → E →L[ℝ] G) {β : ℝ} (hβ : 0 < β) (x : E) :
    ∃ p, IsMinOn (normModel F J β x) univ p := by
  apply strongConvex_minimum_exists _ hβ (normModel_strong F J β x)
  · unfold normModel
    fun_prop
  · refine ⟨0, ?_⟩
    rintro _ ⟨h, rfl⟩
    dsimp [normModel]
    positivity

lemma residualProx_minimum_exists [CompleteSpace E] (F : E → G)
    (J : E → E →L[ℝ] G) {L β : ℝ} (hL : 0 ≤ L) (hβ : L ≤ β) (hβ0 : 0 < β)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x : E) :
    ∃ z, IsMinOn (residualProx F β x) univ z := by
  apply strongConvex_minimum_exists _ hβ0 (residualProx_strong F J hL hβ hF hJ x)
  · have hcont : Continuous F := continuous_iff_continuousAt.mpr fun y ↦ (hF y).continuousAt
    unfold residualProx
    fun_prop
  · refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp [residualProx]
    positivity

lemma normModel_minimum_unique (F : E → G) (J : E → E →L[ℝ] G) {β : ℝ}
    (hβ : 0 < β) (x p q : E) (hp : IsMinOn (normModel F J β x) univ p)
    (hq : IsMinOn (normModel F J β x) univ q) : p = q :=
  ((normModel_strong F J β x).strictConvexOn hβ).eq_of_isMinOn hp hq (mem_univ _) (mem_univ _)

lemma residualProx_minimum_unique (F : E → G) (J : E → E →L[ℝ] G) {L β : ℝ}
    (hL : 0 ≤ L) (hβ : L ≤ β) (hβ0 : 0 < β)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x z w : E)
    (hz : IsMinOn (residualProx F β x) univ z)
    (hw : IsMinOn (residualProx F β x) univ w) : z = w :=
  ((residualProx_strong F J hL hβ hF hJ x).strictConvexOn hβ0).eq_of_isMinOn
    hz hw (mem_univ _) (mem_univ _)

lemma model_prox_distance (F : E → G) (J : E → E →L[ℝ] G) {L β : ℝ}
    (hL : 0 ≤ L) (hβ : L ≤ β) (hβ0 : 0 < β)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x p z : E)
    (hp : IsMinOn (normModel F J β x) univ p)
    (hz : IsMinOn (residualProx F β x) univ z) :
    ‖z - x‖ ≤ (1 + Real.sqrt 2) * ‖p‖ := by
  have hs := model_prox_distance_sq F J hL hβ hβ0 hF hJ x p z hp hz
  have hd : ‖x + p - z‖ ≤ Real.sqrt 2 * ‖p‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hs
  have ht := dist_triangle z (x + p) x
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev z (x + p)] at ht
  simp only [add_sub_cancel_left] at ht
  nlinarith

lemma normModel_root_comparison (F : E → G) (J : E → E →L[ℝ] G) {L β : ℝ}
    (hL : 0 ≤ L) (hβ : L ≤ β) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x p z : E)
    (hp : IsMinOn (normModel F J β x) univ p) (hz : F z = 0) :
    normModel F J β x p ≤ β * ‖z - x‖ ^ 2 := by
  have hh := (hp (mem_univ (z - x))).trans
    (residualProx_ge_normModel F J hL hβ hF hJ x z)
  simpa [residualProx, hz] using hh

lemma residualProx_strong_exact (F : E → G) (J : E → E →L[ℝ] G) {L β : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x : E) :
    StrongConvexOn univ (2 * β - L) (residualProx F β x) := by
  have hh := OracleTemplate.NearZeroSum.strong_convex_add_quadratic
    (β := 2 * β) (k := 0) (residual_weakly_convex F J hL hF hJ) x
  change StrongConvexOn univ (2 * β - L) (fun y ↦ ‖F y‖ + β * ‖y - x‖ ^ 2)
  simpa only [show -L + 2 * β = 2 * β - L by ring,
    mul_div_cancel_left₀ β (by norm_num : (2 : ℝ) ≠ 0), add_zero] using hh

lemma residualProx_decrease (F : E → G) (J : E → E →L[ℝ] G) {L β : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x z : E)
    (hz : IsMinOn (residualProx F β x) univ z) :
    (2 * β - L / 2) * ‖z - x‖ ^ 2 ≤ ‖F x‖ - ‖F z‖ := by
  have hh := OracleTemplate.Composite.strong_minimum_bound
    (residualProx_strong_exact F J hL hF hJ x) hz x
  simp only [residualProx, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, add_zero, norm_sub_rev x z] at hh
  nlinarith

end LongTails.Proofs.GaussNewtonWeakConvexity
