import LongTails.Proofs.CurvatureExecution
import LongTails.Proofs.CurvatureTuning

open MeasureTheory OracleTemplate

set_option exponentiation.threshold 1024
set_option backward.isDefEq.respectTransparency false

namespace LongTails.Proofs.CurvatureInstance

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open LongTails.Setups.StochasticFullHessianSosp
open CurvatureTuning CurvatureFamily CurvatureBits CurvatureExecution CurvatureExposure CurvatureModel
open EscapeChainCertificate EscapeChainRegularity ThirdOrderAffineCalculus
open scoped RealInnerProductSpace

variable {p : Params} (hp : spec.valid p)

include hp in
lemma identities :
    a p * r p = 2 ^ 133 * p.ε ∧ a p * r p ^ 2 = 10 * γ p ∧
    a p * r p * 2 ^ 126 * r p ≤ p.L ∧ a p * r p ^ 2 * 2 ^ 126 * r p ≤ p.ρ ∧
    a p * (2 ^ 121 * ((K p : ℝ) + 1)) ≤ p.Δ := by
  obtain ⟨hρ, he, hΔ, _, _, hL, _, _, _⟩ := basic hp
  obtain ⟨hg, hr, ha, _, _⟩ := positive hp
  have h1 : a p * r p = 2 ^ 133 * p.ε := div_mul_cancel₀ _ hr.ne'
  have h2 : a p * r p ^ 2 = 10 * γ p := by
    rw [sq, ← mul_assoc, h1, r]
    field_simp
  have hsq : γ p ^ 2 = p.ρ * p.ε := Real.sq_sqrt (by positivity)
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · linarith only [h2, hL, hg]
  · rw [h2, r]
    field_simp
    linarith [sq_nonneg (γ p)]
  · have hk := (sizes hp).2.2.2.2.1
    calc
      _ ≤ a p * (2 ^ 121 * (D p / 2 ^ 387)) := by gcongr
      _ ≤ p.Δ := by
        unfold D a r
        field_simp
        linarith

include hp in
lemma noise_scales :
    4 * (B p : ℝ) * (a p * r p * 2 ^ 55) ^ 2 ≤ p.σ ^ 2 ∧
    4 * (B p : ℝ) * (a p * r p ^ 2 * 2 ^ 55) ^ 2 ≤ p.τ ^ 2 := by
  obtain ⟨_, he, _⟩ := basic hp
  obtain ⟨hg, _, _, _, hb⟩ := positive hp
  have hB : (B p : ℝ) ≤ b p ^ 2 / 2 ^ 380 := Nat.floor_le (by positivity)
  have hg' : b p * p.ε ≤ p.σ := (le_div_iff₀ he).mp (min_le_left _ _)
  have hh' : b p * γ p ≤ p.τ := (le_div_iff₀ hg).mp (min_le_right _ _)
  obtain ⟨h1, h2, _⟩ := identities hp
  rw [h1, h2]
  constructor
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hg' 2)
    linarith only [mul_le_mul_of_nonneg_right hB (sq_nonneg p.ε),
      sq_nonneg (b p * p.ε)]
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hh' 2)
    linarith only [mul_le_mul_of_nonneg_right hB (sq_nonneg (γ p)),
      sq_nonneg (b p * γ p)]

variable [NeZero (M p)] (h : 2 * K p * M p ≤ p.d) (θ : Labels (K p) (M p))

noncomputable def hard := scale (r p) (a p) (base h θ)

lemma hard_smooth : ContDiff ℝ 3 (hard h θ) := scaled _ _ (base_smooth h θ)

include hp in
lemma admissible [NeZero (B p)] :
    spec.admissible p (hard h θ) (oracle h (r p) (a p) (B p) θ) := by
  obtain ⟨_, hr, ha, _, _⟩ := positive hp
  obtain ⟨_, _, hL, hρ, hΔ⟩ := identities hp
  have fr := frame h θ
  refine ⟨(hard_smooth h θ).of_le (by norm_num), ?_, ?_, ?_,
    Coin (B p) (M p), inferInstance, loss h θ (r p) (a p), ⟨law _ _, inferInstance⟩,
    ⟨stream _ _, inferInstance⟩, StochasticGeneralized.infinitePi_iid _, ?_, rfl⟩
  · intro x y
    unfold hard scale
    rw [scale_gradient (base_smooth h θ), scale_gradient (base_smooth h θ), ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hg := objective_gradient_lipschitz fr (r p • x) (r p • y)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hg
    refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ a p * r p)).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hL (norm_nonneg (x - y))
  · intro x y
    unfold hard
    have eq : fderiv ℝ (gradient (scale (r p) (a p) (base h θ))) x -
        fderiv ℝ (gradient (scale (r p) (a p) (base h θ))) y =
        (a p * r p ^ 2) • (fderiv ℝ (gradient (base h θ)) (r p • x) -
        fderiv ℝ (gradient (base h θ)) (r p • y)) := by
      unfold scale
      rw [scale_hessian (base_smooth h θ), scale_hessian (base_smooth h θ), smul_sub]
    rw [eq,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hh := objective_hessian_lipschitz fr (r p • x) (r p • y)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ a p * r p ^ 2)).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hρ (norm_nonneg (x - y))
  · intro x
    unfold hard scale base
    rw [smul_zero, objective_zero]
    linarith only [hΔ, mul_le_mul_of_nonneg_left (objective_lower fr (r p • x)) ha.le]
  · exact model h θ _ _ ha.le hr.le (noise_scales hp).1 (noise_scales hp).2

def accurate (x : Space p.d) : Prop :=
  ‖gradient (hard h θ) x‖ ≤ p.ε ∧
    ∀ v, -γ p * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient (hard h θ)) x v⟫

lemma closed : IsClosed {x | accurate h θ x} := by
  have hg := GradientDependentLocal.gradient_contDiff_two (hard_smooth h θ)
  have hh := hg.continuous_fderiv (by norm_num)
  simp only [accurate, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le hg.continuous.norm continuous_const).inter (isClosed_iInter fun v =>
    isClosed_le continuous_const (continuous_const.inner (hh.clm_apply continuous_const)))

include hp in
lemma must_hit {c : ℕ} (hc : c < K p * m p) (x : Space p.d) (hx : accurate h θ x) :
    ¬ Quiet h θ (m p) c (r p • x) := by
  intro hq
  obtain ⟨_, he, _⟩ := basic hp
  obtain ⟨hg, _, _, _, _⟩ := positive hp
  obtain ⟨h1, h2, _⟩ := identities hp
  obtain ⟨hgrad, hhess⟩ := hx
  unfold hard scale at hgrad hhess
  rw [scale_gradient (base_smooth h θ), h1, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hgrad
  let y := r p • x
  have hsmall (e : Space p.d) (hn : ‖e‖ = 1) :
      |EscapeChainCalculus.D (base h θ) y e| ≤ 1 / 2 ^ 133 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn, mul_one]
    apply le_of_mul_le_mul_left _ he
    unfold y
    linarith only [hgrad]
  have fr := frame h θ
  have hy : ‖y‖ ≤ radius (K p) := by
    by_contra! hfar
    have hy0 := (radius_pos _).trans hfar
    have hr := radial fr (by norm_num : (1 : ℝ) / 2 ^ 133 ≤ 1) y hfar
    exact hr.not_ge (hsmall _ (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hy0.ne']))
  have hK := (sizes hp).1
  have hdead : ∀ l, K p - 1 ≤ l → l < K p → EscapeChainGeometry.dead (U h θ) (V h θ) l y := by
    intro l hl hl'
    have hlk : l + 1 = K p := by omega
    have hh := hq ⟨l, hl'⟩ (by simpa only [hlk] using hc)
    have hy' : ‖y‖ ≤ 2 * radius (K p) := by linarith [norm_nonneg y]
    have hu : |⟪U h θ l, y⟫| ≤ 1 / 128 ∧ |⟪V h θ l, y⟫| ≤ 1 / 128 := by
      change ¬ hit h y ⟨l, hl'⟩ (θ ⟨l, hl'⟩) at hh
      simpa [hit, hy', U, V, idx, hl', not_or] using hh
    exact ⟨by linarith [hu.1, le_abs_self ⟪U h θ l, y⟫],
      by linarith [EscapeChainSimulator.clean_sq hu.2]⟩
  rcases certificate fr (by positivity : (0 : ℝ) < 1 / 2 ^ 133) (by norm_num) y
    (by omega : K p - 1 < K p) hdead with ⟨e, hn, he'⟩ | ⟨e, hn, he'⟩
  · exact he'.not_ge (hsmall e hn)
  · have hh := hhess e
    rw [scale_hessian (base_smooth h θ), h2, smul_apply, inner_smul_right, hn,
      real_inner_comm] at hh
    change ⟪fderiv ℝ (gradient (base h θ)) (r p • x) e, e⟫ < -(1 / 10) at he'
    linarith only [hh, mul_lt_mul_of_pos_left he' hg]

end LongTails.Proofs.CurvatureInstance
