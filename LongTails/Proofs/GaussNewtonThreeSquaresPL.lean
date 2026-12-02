import LongTails.Proofs.GaussNewtonPLLocalRate
import Mathlib.Analysis.Convex.Mul

open Set
open scoped RealInnerProductSpace Topology

namespace LongTails.Proofs.GaussNewtonThreeSquaresPL

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

noncomputable def squaredModel (F : E → Y) (J : E → E →L[ℝ] Y) (lam : ℝ) (x h : E) : ℝ :=
  ‖F x + J x h‖ ^ 2 + lam * ‖h‖ ^ 2

noncomputable def upperModel (F : E → Y) (J : E → E →L[ℝ] Y) (lam : ℝ) (x h : E) : ℝ :=
  (‖F x‖ ^ 2 + squaredModel F J lam x h) / (2 * ‖F x‖)

omit [CompleteSpace E] [CompleteSpace Y] in
lemma upperModel_majorization (F : E → Y) (J : E → E →L[ℝ] Y) {L lam : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hr : 0 < ‖F x‖) (hlam : L * ‖F x‖ ≤ lam) :
    ‖F (x + h)‖ ≤ upperModel F J lam x h := by
  have ht := GaussNewtonMajorization.norm_majorization F J hL hF hJ x h
  have hm := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * ‖F x‖)
  have hd := mul_le_mul_of_nonneg_right hlam (sq_nonneg ‖h‖)
  unfold upperModel squaredModel
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖F x‖)).mpr
  nlinarith [sq_nonneg (‖F x‖ - ‖F x + J x h‖)]

omit [CompleteSpace E] [CompleteSpace Y] in
lemma upperModel_minimal (F : E → Y) (J : E → E →L[ℝ] Y) {lam : ℝ} (x h v : E)
    (hr : 0 < ‖F x‖) (hh : IsMinOn (squaredModel F J lam x) univ h) :
    upperModel F J lam x h ≤ upperModel F J lam x v := by
  unfold upperModel
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add le_rfl (show squaredModel F J lam x h ≤ squaredModel F J lam x v from
    hh (mem_univ v))

omit [CompleteSpace E] [CompleteSpace Y] in
lemma half_linearization (F : E → Y) (J : E → E →L[ℝ] Y) (x p : E) :
    ‖F x + J x ((1 / 2 : ℝ) • p)‖ ≤ (‖F x‖ + ‖F x + J x p‖) / 2 := by
  have heq : F x + J x ((1 / 2 : ℝ) • p) =
      (1 / 2 : ℝ) • F x + (1 / 2 : ℝ) • (F x + J x p) := by
    simp only [map_smul]
    module
  rw [heq]
  have hh := norm_add_le ((1 / 2 : ℝ) • F x) ((1 / 2 : ℝ) • (F x + J x p))
  norm_num only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hh
  nlinarith

omit [CompleteSpace E] [CompleteSpace Y] in
lemma gap_transfer (F : E → Y) (J : E → E →L[ℝ] Y) {L lam β : ℝ}
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h p : E)
    (hr : 0 < ‖F x‖) (hlamlo : L * ‖F x‖ ≤ lam) (hlamhi : lam ≤ β * ‖F x‖)
    (hh : IsMinOn (squaredModel F J lam x) univ h)
    (hp : IsMinOn (GaussNewtonWeakConvexity.normModel F J β x) univ p) :
    (‖F x‖ - GaussNewtonWeakConvexity.normModel F J β x p) / 4 ≤
      ‖F x‖ - ‖F (x + h)‖ := by
  let r := ‖F x‖
  let ell := ‖F x + J x p‖
  let δ := r - ell
  have hg := GaussNewtonWeakConvexity.normModel_gap F J β x p hp
  have hδ : β * ‖p‖ ^ 2 ≤ δ := by
    dsimp [δ, r, ell, GaussNewtonWeakConvexity.normModel] at *
    linarith
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hδr : δ ≤ r := by dsimp [δ, ell]; linarith [norm_nonneg (F x + J x p)]
  have hhalf := half_linearization F J x p
  have hhalf0 : 0 ≤ (r + ell) / 2 := by dsimp [r, ell]; positivity
  have hhalf_sq := sq_le_sq₀ (norm_nonneg _) hhalf0 |>.2 hhalf
  have hnorm : ‖(1 / 2 : ℝ) • p‖ ^ 2 = ‖p‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
    ring
  have hlamscaled := mul_le_mul_of_nonneg_right hlamhi (sq_nonneg ‖p‖)
  have hδscaled := mul_le_mul_of_nonneg_left hδ (show 0 ≤ r from hr.le)
  have hδsq := mul_le_mul_of_nonneg_left hδr hδ0
  have hmodel : upperModel F J lam x ((1 / 2 : ℝ) • p) ≤ r - δ / 4 := by
    unfold upperModel squaredModel
    rw [hnorm]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ‖F x‖)).mpr
    change ‖F x‖ ^ 2 + (‖F x + J x ((1 / 2 : ℝ) • p)‖ ^ 2 + lam * (‖p‖ ^ 2 / 4)) ≤ _
    dsimp [r, ell, δ] at *
    nlinarith
  have hout := (upperModel_majorization F J hL hF hJ x h hr hlamlo).trans
    ((upperModel_minimal F J x h ((1 / 2 : ℝ) • p) hr hh).trans hmodel)
  dsimp [r, ell, δ, GaussNewtonWeakConvexity.normModel] at *
  have hnonneg := mul_nonneg hβ (sq_nonneg ‖p‖)
  linarith

lemma normModel_small_or_gap (F : E → Y) (J : E → E →L[ℝ] Y) {L μ β : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hβ : L ≤ β) (hβ0 : 0 < β)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x p : E)
    (hp : IsMinOn (GaussNewtonWeakConvexity.normModel F J β x) univ p) :
    GaussNewtonWeakConvexity.normModel F J β x p ≤ μ / (16 * β) ∨
      μ / (288 * β) ≤ ‖F x‖ - GaussNewtonWeakConvexity.normModel F J β x p := by
  obtain ⟨z, hz⟩ := GaussNewtonWeakConvexity.residualProx_minimum_exists
    F J hL hβ hβ0 hF hJ x
  have hdist := GaussNewtonWeakConvexity.model_prox_distance F J hL hβ hβ0 hF hJ x p z hp hz
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hdist3 : ‖z - x‖ ≤ 3 * ‖p‖ := by
    have hh := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg p)
    nlinarith
  have hgap := GaussNewtonWeakConvexity.normModel_gap F J β x p hp
  by_cases hlarge : μ ≤ 144 * β ^ 2 * ‖p‖ ^ 2
  · right
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 288 * β)).mpr
    have hh := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 288 * β)
    nlinarith
  · left
    have hzroot : F z = 0 := by
      by_contra hn
      have hs := GaussNewtonPLSlope.residualProx_PL_distance
        F J hμ.le hβ0.le x z (hF z) hn (hPL z) hz
      have hsmul := mul_le_mul_of_nonneg_left hdist3 (by positivity : (0 : ℝ) ≤ 2 * β)
      have hsix : Real.sqrt μ ≤ 6 * β * ‖p‖ := by nlinarith
      have hsq := sq_le_sq₀ (Real.sqrt_nonneg μ) (by positivity) |>.2 hsix
      rw [Real.sq_sqrt hμ.le] at hsq
      apply hlarge
      nlinarith [sq_nonneg β, sq_nonneg ‖p‖]
    have hroot := GaussNewtonWeakConvexity.normModel_root_comparison
      F J hL hβ hF hJ x p z hp hzroot
    have hsq := sq_le_sq₀ (norm_nonneg (z - x)) (by positivity) |>.2 hdist3
    have hmult := mul_le_mul_of_nonneg_left hsq hβ0.le
    have hnext : GaussNewtonWeakConvexity.normModel F J β x p ≤ 9 * β * ‖p‖ ^ 2 := by
      nlinarith
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * β)).mpr
    have hh := mul_le_mul_of_nonneg_left hnext (by positivity : (0 : ℝ) ≤ 16 * β)
    nlinarith

lemma squaredModel_PL_progress (F : E → Y) (J : E → E →L[ℝ] Y) {L μ β lam : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hβ : L ≤ β) (hβ0 : 0 < β)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x h : E)
    (hr : μ / (8 * β) < ‖F x‖)
    (hlamlo : L * ‖F x‖ ≤ lam) (hlamhi : lam ≤ β * ‖F x‖)
    (hh : IsMinOn (squaredModel F J lam x) univ h) :
    μ / (1152 * β) ≤ ‖F x‖ - ‖F (x + h)‖ := by
  obtain ⟨p, hp⟩ := GaussNewtonWeakConvexity.normModel_minimum_exists F J hβ0 x
  have hr0 : 0 < ‖F x‖ := (by positivity : (0 : ℝ) < μ / (8 * β)).trans hr
  have ht := gap_transfer F J hL hβ0.le hF hJ x h p hr0 hlamlo hlamhi hh hp
  rcases normModel_small_or_gap F J hL hμ hβ hβ0 hF hJ hPL x p hp with hs | hg
  · have hfrac : μ / (1152 * β) ≤ μ / (16 * β) / 4 := by
      field_simp
      nlinarith
    have heq : μ / (8 * β) = 2 * (μ / (16 * β)) := by ring
    linarith
  · have heq : μ / (1152 * β) = (μ / (288 * β)) / 4 := by ring
    linarith

omit [CompleteSpace E] [CompleteSpace Y] in
lemma squaredModel_root_comparison (F : E → Y) (J : E → E →L[ℝ] Y) {L lam : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h z : E)
    (hh : IsMinOn (squaredModel F J lam x) univ h) (hz : F z = 0) :
    squaredModel F J lam x h ≤ L ^ 2 / 4 * ‖z - x‖ ^ 4 + lam * ‖z - x‖ ^ 2 := by
  have ht := GaussNewtonWeakConvexity.reverse_model_bound F J hL hF hJ x z
  rw [hz, norm_zero, zero_add] at ht
  have hs := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.2 ht
  have hm : squaredModel F J lam x h ≤ squaredModel F J lam x (z - x) :=
    hh (mem_univ _)
  unfold squaredModel at hm ⊢
  nlinarith

omit [CompleteSpace E] [CompleteSpace Y] in
lemma squaredModel_bound_of_roots (F : E → Y) (J : E → E →L[ℝ] Y) {L lam A : ℝ}
    (hL : 0 ≤ L) (hlam : 0 ≤ lam) (_hA : 0 ≤ A)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hh : IsMinOn (squaredModel F J lam x) univ h)
    (hroots : ∀ B : ℝ, A < B → ∃ z, F z = 0 ∧ dist x z < B) :
    squaredModel F J lam x h ≤ L ^ 2 / 4 * A ^ 4 + lam * A ^ 2 := by
  have hc : IsClosed {B : ℝ |
      squaredModel F J lam x h ≤ L ^ 2 / 4 * B ^ 4 + lam * B ^ 2} :=
    isClosed_le continuous_const (by fun_prop)
  have hsub : Ioi A ⊆ {B : ℝ |
      squaredModel F J lam x h ≤ L ^ 2 / 4 * B ^ 4 + lam * B ^ 2} := by
    intro B hB
    obtain ⟨z, hz, hd⟩ := hroots B hB
    have hzB : ‖z - x‖ ≤ B := by
      rw [← dist_eq_norm, dist_comm]
      exact hd.le
    have hs2 := pow_le_pow_left₀ (norm_nonneg (z - x)) hzB 2
    have hs4 := pow_le_pow_left₀ (norm_nonneg (z - x)) hzB 4
    exact (squaredModel_root_comparison F J hL hF hJ x h z hh hz).trans
      (add_le_add (mul_le_mul_of_nonneg_left hs4 (by positivity))
        (mul_le_mul_of_nonneg_left hs2 hlam))
  have ha : A ∈ closure (Ioi A) := by
    simpa only [closure_Ioi, mem_Ici] using (le_refl A)
  exact closure_minimal hsub hc ha

lemma squaredModel_PL_value (F : E → Y) (J : E → E →L[ℝ] Y) {L μ lam : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x h : E)
    (hh : IsMinOn (squaredModel F J lam x) univ h) :
    squaredModel F J lam x h ≤
      L ^ 2 * ‖F x‖ ^ 4 / (4 * μ ^ 2) + lam * ‖F x‖ ^ 2 / μ := by
  have hb := squaredModel_bound_of_roots F J hL hlam
    (show 0 ≤ ‖F x‖ / Real.sqrt μ by positivity) hF hJ x h hh
    (fun _ hB ↦ GaussNewtonRootDistance.exists_root_dist_lt F J hL hμ hF hJ hPL x hB)
  convert hb using 1
  rw [div_pow, show (Real.sqrt μ) ^ 4 = μ ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hμ.le],
    div_pow, Real.sq_sqrt hμ.le]
  ring

lemma squaredModel_PL_local_bounds (F : E → Y) (J : E → E →L[ℝ] Y)
    {L μ C lam : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x h : E)
    (hr : 0 < ‖F x‖) (hlamlo : L * ‖F x‖ ≤ lam)
    (hlamhi : lam ≤ C * L * ‖F x‖)
    (hh : IsMinOn (squaredModel F J lam x) univ h) :
    ‖F x + J x h‖ ^ 2 ≤ C * L * ‖F x‖ ^ 3 / μ + L ^ 2 * ‖F x‖ ^ 4 / (4 * μ ^ 2) ∧
      ‖h‖ ^ 2 ≤ ‖F x‖ ^ 2 / μ + L * ‖F x‖ ^ 3 / (4 * μ ^ 2) := by
  have hlam0 : 0 < lam := (mul_pos hL hr).trans_le hlamlo
  have hm := squaredModel_PL_value F J hL.le hμ hlam0.le hF hJ hPL x h hh
  unfold squaredModel at hm
  constructor
  · have hscaled := mul_le_mul_of_nonneg_right hlamhi
      (show 0 ≤ ‖F x‖ ^ 2 / μ by positivity)
    have hnonneg := mul_nonneg hlam0.le (sq_nonneg ‖h‖)
    have heq : C * L * ‖F x‖ * (‖F x‖ ^ 2 / μ) = C * L * ‖F x‖ ^ 3 / μ := by ring
    ring_nf at hm hscaled heq ⊢
    nlinarith
  · have hbase : lam * (‖h‖ ^ 2 - ‖F x‖ ^ 2 / μ) ≤
        L ^ 2 * ‖F x‖ ^ 4 / (4 * μ ^ 2) := by
      ring_nf at hm ⊢
      nlinarith [sq_nonneg ‖F x + J x h‖]
    by_cases hs : ‖h‖ ^ 2 ≤ ‖F x‖ ^ 2 / μ
    · exact hs.trans (le_add_of_nonneg_right (by positivity))
    · have hpos : 0 ≤ ‖h‖ ^ 2 - ‖F x‖ ^ 2 / μ := by linarith
      have hlower := mul_le_mul_of_nonneg_right hlamlo hpos
      have hcancel : L * ‖F x‖ *
          (‖h‖ ^ 2 - ‖F x‖ ^ 2 / μ - L * ‖F x‖ ^ 3 / (4 * μ ^ 2)) ≤ 0 := by
        ring_nf at hbase hlower ⊢
        nlinarith
      have hh0 : ‖h‖ ^ 2 - ‖F x‖ ^ 2 / μ - L * ‖F x‖ ^ 3 / (4 * μ ^ 2) ≤ 0 := by
        exact nonpos_of_mul_nonpos_right hcancel (mul_pos hL hr)
      linarith

lemma squaredModel_PL_local_residual (F : E → Y) (J : E → E →L[ℝ] Y)
    {L μ C lam : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x h : E)
    (hr : 0 < ‖F x‖) (hlamlo : L * ‖F x‖ ≤ lam)
    (hlamhi : lam ≤ C * L * ‖F x‖)
    (hh : IsMinOn (squaredModel F J lam x) univ h) :
    ‖F (x + h)‖ ≤
      Real.sqrt (C * L * ‖F x‖ ^ 3 / μ + L ^ 2 * ‖F x‖ ^ 4 / (4 * μ ^ 2)) +
        L / 2 * (‖F x‖ ^ 2 / μ + L * ‖F x‖ ^ 3 / (4 * μ ^ 2)) := by
  obtain ⟨hell, hstep⟩ := squaredModel_PL_local_bounds
    F J hL hμ hF hJ hPL x h hr hlamlo hlamhi hh
  have hsqrt := Real.sqrt_le_sqrt hell
  rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact (GaussNewtonMajorization.norm_majorization F J hL.le hF hJ x h).trans
    (add_le_add hsqrt (mul_le_mul_of_nonneg_left hstep (by positivity)))

omit [CompleteSpace E] [CompleteSpace Y] in
lemma squaredModel_strong (F : E → Y) (J : E → E →L[ℝ] Y) (lam : ℝ) (x : E) :
    StrongConvexOn univ (2 * lam) (squaredModel F J lam x) := by
  have hn := strongConvexOn_iff_convex.mp (GaussNewtonWeakConvexity.normModel_strong F J 0 x)
  simp only [GaussNewtonWeakConvexity.normModel, zero_div, zero_mul, add_zero, sub_zero] at hn
  have hs := hn.pow (fun _ _ ↦ norm_nonneg _) 2
  rw [strongConvexOn_iff_convex]
  convert hs using 1
  ext h
  simp only [squaredModel, Pi.pow_apply]
  ring

omit [CompleteSpace Y] in
lemma squaredModel_minimum_exists (F : E → Y) (J : E → E →L[ℝ] Y)
    {lam : ℝ} (hlam : 0 < lam) (x : E) :
    ∃ h, IsMinOn (squaredModel F J lam x) univ h := by
  apply GaussNewtonWeakConvexity.strongConvex_minimum_exists _
    (by positivity : (0 : ℝ) < 2 * lam) (squaredModel_strong F J lam x)
  · unfold squaredModel
    fun_prop
  · refine ⟨0, ?_⟩
    rintro _ ⟨h, rfl⟩
    dsimp [squaredModel]
    positivity

lemma local_rate_numeric {t C : ℝ} (hC : 1 ≤ C) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (C * t + t ^ 2 / 4) + t / 2 + t ^ 2 / 8 ≤
      2 * Real.sqrt C * Real.sqrt t := by
  have hC0 : 0 ≤ C := by linarith
  have hq0 := Real.sqrt_nonneg (C * t)
  have hq2 := Real.sq_sqrt (mul_nonneg hC0 ht)
  have hCt : t ≤ C * t := by nlinarith
  have ht2 : t ^ 2 ≤ C * t := by nlinarith
  have htq : t ≤ Real.sqrt (C * t) := (sq_le_sq₀ ht hq0).mp (by nlinarith)
  have hrad : Real.sqrt (C * t + t ^ 2 / 4) ≤ 5 / 4 * Real.sqrt (C * t) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity : 0 ≤ C * t + t ^ 2 / 4)]
    nlinarith
  have hmul := Real.sqrt_mul hC0 t
  have htt : t ^ 2 ≤ t := by nlinarith
  nlinarith

lemma squaredModel_PL_local_scaled (F : E → Y) (J : E → E →L[ℝ] Y)
    {L μ C lam : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hC : 1 ≤ C)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x h : E)
    (hr : 0 < ‖F x‖) (ht1 : L * ‖F x‖ / μ ≤ 1)
    (hlamlo : L * ‖F x‖ ≤ lam) (hlamhi : lam ≤ C * L * ‖F x‖)
    (hh : IsMinOn (squaredModel F J lam x) univ h) :
    L * ‖F (x + h)‖ / μ ≤
      2 * Real.sqrt C * (L * ‖F x‖ / μ) * Real.sqrt (L * ‖F x‖ / μ) := by
  let t := L * ‖F x‖ / μ
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hl := squaredModel_PL_local_residual F J hL hμ hF hJ hPL x h hr hlamlo hlamhi hh
  have heq : C * L * ‖F x‖ ^ 3 / μ + L ^ 2 * ‖F x‖ ^ 4 / (4 * μ ^ 2) =
      (μ / L * t) ^ 2 * (C * t + t ^ 2 / 4) := by
    dsimp [t]
    field_simp
  have hsqrt : Real.sqrt (C * L * ‖F x‖ ^ 3 / μ + L ^ 2 * ‖F x‖ ^ 4 / (4 * μ ^ 2)) =
      μ / L * t * Real.sqrt (C * t + t ^ 2 / 4) := by
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hquad : L / 2 * (‖F x‖ ^ 2 / μ + L * ‖F x‖ ^ 3 / (4 * μ ^ 2)) =
      μ / L * t * (t / 2 + t ^ 2 / 8) := by
    dsimp [t]
    field_simp
    ring
  rw [hsqrt, hquad, ← mul_add] at hl
  have hn := local_rate_numeric hC ht ht1
  rw [add_assoc] at hn
  have hbound := hl.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hscaled := mul_le_mul_of_nonneg_left hbound (show 0 ≤ L / μ by positivity)
  have hcancel : L / μ * (μ / L * t * (2 * Real.sqrt C * Real.sqrt t)) =
      2 * Real.sqrt C * t * Real.sqrt t := by
    field_simp
  rw [hcancel] at hscaled
  simpa only [div_mul_eq_mul_div] using hscaled

omit [CompleteSpace E] [CompleteSpace Y] in
lemma squaredModel_zero_minimum (F : E → Y) (J : E → E →L[ℝ] Y) (x : E)
    (hx : F x = 0) : IsMinOn (squaredModel F J 0 x) univ 0 := by
  intro h _
  change squaredModel F J 0 x 0 ≤ squaredModel F J 0 x h
  simp only [squaredModel, hx, map_zero, add_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_mul, zero_add]
  positivity

lemma squaredModel_PL_local_normalized (F : E → Y) (J : E → E →L[ℝ] Y)
    {L μ C lam : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hC : 1 ≤ C)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x h : E)
    (hr : 0 < ‖F x‖) (ht1 : L * ‖F x‖ / μ ≤ 1)
    (hlamlo : L * ‖F x‖ ≤ lam) (hlamhi : lam ≤ C * L * ‖F x‖)
    (hh : IsMinOn (squaredModel F J lam x) univ h) :
    4 * C * L * ‖F (x + h)‖ / μ ≤
      (4 * C * L * ‖F x‖ / μ) * Real.sqrt (4 * C * L * ‖F x‖ / μ) := by
  have hC0 : 0 ≤ C := by linarith
  have hs := squaredModel_PL_local_scaled F J hL hμ hC hF hJ hPL x h hr ht1
    hlamlo hlamhi hh
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * C by positivity)
  have heq : Real.sqrt (4 * C * L * ‖F x‖ / μ) =
      2 * Real.sqrt C * Real.sqrt (L * ‖F x‖ / μ) := by
    rw [show 4 * C * L * ‖F x‖ / μ = 4 * (C * (L * ‖F x‖ / μ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul hC0]
    norm_num
    ring
  rw [heq]
  convert hmul using 1 <;> ring

lemma two_steps_quadratic {u v w : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hvstep : v ≤ u * Real.sqrt u) (hwstep : w ≤ v * Real.sqrt v) :
    w ≤ u ^ 2 := by
  have hsqrtu : Real.sqrt u ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hu1
  have hvu : v ≤ u := hvstep.trans (by nlinarith)
  have hv2 := (sq_le_sq₀ hv (by positivity)).mpr hvstep
  have hw2 := (sq_le_sq₀ hw (by positivity)).mpr hwstep
  rw [mul_pow, Real.sq_sqrt hu] at hv2
  rw [mul_pow, Real.sq_sqrt hv] at hw2
  have hprod := mul_le_mul_of_nonneg_right hvu (sq_nonneg v)
  have hprod2 := mul_le_mul_of_nonneg_left hv2 hu
  apply (sq_le_sq₀ hw (sq_nonneg u)).mp
  nlinarith

lemma squaredModel_PL_local_squared (F : E → Y) (J : E → E →L[ℝ] Y)
    {L μ C lam : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hC : 1 ≤ C)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x h : E)
    (hr : 0 < ‖F x‖) (ht1 : L * ‖F x‖ / μ ≤ 1)
    (hlamlo : L * ‖F x‖ ≤ lam) (hlamhi : lam ≤ C * L * ‖F x‖)
    (hh : IsMinOn (squaredModel F J lam x) univ h) :
    (4 * C * L * ‖F (x + h)‖ / μ) ^ 2 ≤ (4 * C * L * ‖F x‖ / μ) ^ 3 := by
  have hC0 : 0 ≤ C := by linarith
  have hs := squaredModel_PL_local_normalized F J hL hμ hC hF hJ hPL x h hr ht1
    hlamlo hlamhi hh
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hs
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  convert hsq using 1
  ring

omit [CompleteSpace E] [CompleteSpace Y] in
lemma squaredModel_residual_mono (F : E → Y) (J : E → E →L[ℝ] Y) {L lam : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hr : 0 < ‖F x‖) (hlam : L * ‖F x‖ ≤ lam)
    (hh : IsMinOn (squaredModel F J lam x) univ h) :
    ‖F (x + h)‖ ≤ ‖F x‖ := by
  have hz : upperModel F J lam x 0 = ‖F x‖ := by
    simp only [upperModel, squaredModel, map_zero, add_zero, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    field_simp
    ring
  have hm := upperModel_minimal F J x h 0 hr hh
  rw [hz] at hm
  exact (upperModel_majorization F J hL hF hJ x h hr hlam).trans hm

omit [CompleteSpace Y] in
lemma squaredModel_safe_minimum_exists (F : E → Y) (J : E → E →L[ℝ] Y)
    {L : ℝ} (hL : 0 < L) (x : E) :
    ∃ h, (F x = 0 → h = 0) ∧ IsMinOn (squaredModel F J (L * ‖F x‖) x) univ h := by
  by_cases hx : F x = 0
  · refine ⟨0, fun _ ↦ rfl, ?_⟩
    simpa only [hx, norm_zero, mul_zero] using squaredModel_zero_minimum F J x hx
  · obtain ⟨h, hh⟩ := squaredModel_minimum_exists F J
      (mul_pos hL (norm_pos_iff.mpr hx)) x
    exact ⟨h, fun hroot ↦ (hx hroot).elim, hh⟩

end LongTails.Proofs.GaussNewtonThreeSquaresPL
