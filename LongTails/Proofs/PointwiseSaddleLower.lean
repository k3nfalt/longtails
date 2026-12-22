import LongTails.Proofs.BarrierSaddleHardness
import LongTails.Proofs.RelativeHessianHardness

namespace LongTails.Proofs.PointwiseSaddleLower

open OracleTemplate MeasureTheory
open LongTails.Setups.PointwiseSaddle
open PointwiseSaddleBudget BarrierSaddleTuning BarrierSaddleSimulation
open FullGeneralizedSmoothZeroQuery (quadratic quadratic_gradient quadratic_nonneg field)

variable {p : Params}

noncomputable def joint (p : Params) (f : Point p → ℝ) : Oracle (Point p) (Reply p) where
  answer _ q _ := (f q.2, gradient f q.2, fderiv ℝ (gradient f) q.2)

lemma shifted (hp : positive p) (a : ℝ) (ha : 0 < a) (z : Point p)
    (hz : a / 2 * ‖z‖ ^ 2 ≤ p.Δ) :
    spec.admissible p (quadratic a z) (joint p (quadratic a z)) := by
  refine ⟨contDiff_const.mul ((show ContDiff ℝ 3 (fun y : Point p => y - z) from
    contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)), ?_, ?_, fun _ _ _ => rfl⟩
  · intro x
    have hg : gradient (quadratic a z) = field a z := funext fun y => (quadratic_gradient a z y).gradient
    have hh : fderiv ℝ (field a z) = fun _ => a • ContinuousLinearMap.id ℝ (Point p) := by
      funext y
      exact (((hasFDerivAt_id y).sub_const z).const_smul a).fderiv
    have hn : ‖(0 : Point p →L[ℝ] Point p →L[ℝ] Point p)‖ = 0 :=
      @norm_zero (Point p →L[ℝ] Point p →L[ℝ] Point p) _
    rw [hg, hh, (hasFDerivAt_const (𝕜 := ℝ) (a • ContinuousLinearMap.id ℝ (Point p)) x).fderiv,
      hn]
    exact add_nonneg hp.1 (mul_nonneg hp.2.1 (norm_nonneg _))
  · intro x
    apply (sub_le_self _ (quadratic_nonneg a ha.le z x)).trans
    simpa only [quadratic, zero_sub, norm_neg] using hz

lemma incompatible (hp : positive p) {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (a : ℝ) (ha : 0 < a) (z : Point p) (hz : a * ‖z‖ = 4 * p.ε) (out : Ω → Point p)
    (h : spec.successful p (quadratic a z) out P)
    (h' : spec.successful p (quadratic a (-z)) out P) : False := by
  let : IsProbabilityMeasure (P : Measure Ω) := P.prop
  have ht (ω : Ω) : 8 * p.ε ≤ ‖gradient (quadratic a z) (out ω)‖ +
      ‖gradient (quadratic a (-z)) (out ω)‖ := by
    rw [(quadratic_gradient _ _ _).gradient, (quadratic_gradient _ _ _).gradient]
    apply le_trans _ (norm_sub_le _ _)
    have he : field a z (out ω) - field a (-z) (out ω) = (-2 * a) • z := by
      unfold field
      module
    rw [he, norm_smul, Real.norm_of_nonpos (by linarith : -2 * a ≤ 0)]
    linarith
  have hl := integral_mono (integrable_const _) (h.2.1.add h'.2.1) ht
  simp only [Pi.add_apply, integral_add h.2.1 h'.2.1, integral_const, probReal_univ, one_smul] at hl
  linarith [h.2.2.1,h'.2.2.1,hp.2.2.2.2.1]

lemma failure (hp : spec.valid p) (A : Alg p.d) (b : Fin 1 → ℕ)
    (hb : (b 0 : ℝ) * 2 ^ 190 ≤ max (gradientCost p) (curvatureCost p)) :
    ∃ (f : Point p → ℝ) (O : Oracle (Point p) (Reply p)), spec.admissible p f O ∧
      ¬ spec.successful p f (fun ω : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b ω.1 ω.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨h₀,h₁,hL,hΔ,hε,_⟩ := hp.1
  rcases (b 0).eq_zero_or_pos with hz | ht
  · have heq : b = fun _ => 0 := funext fun i => (congrArg b (Subsingleton.elim i 0)).trans hz
    subst b
    let a := 16 * p.ε ^ 2 / p.Δ
    have ha : 0 < a := by unfold a; positivity
    have hd : 0 < p.d := by exact_mod_cast dim_pos hp
    let z : Point p := PiLp.single 2 ⟨0,hd⟩ (p.Δ / (4 * p.ε))
    have hn : ‖z‖ = p.Δ / (4 * p.ε) := by
      simp only [z,PiLp.norm_single,Real.norm_of_nonneg (by positivity : 0 ≤ p.Δ / (4 * p.ε))]
    have hg : a * ‖z‖ = 4 * p.ε := by rw [hn]; unfold a; field_simp; norm_num
    have hgap : a / 2 * ‖z‖ ^ 2 ≤ p.Δ := by rw [hn]; unfold a; field_simp; linarith
    let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
      ⟨(A.law : Measure _).prod (Measure.dirac (fun _ => ())), inferInstance⟩
    by_contra h
    push Not at h
    have hs (u : Point p) (hu : a / 2 * ‖u‖ ^ 2 ≤ p.Δ) :
        spec.successful p (quadratic a u) (fun ω => A.output (A.initial ω.1)) P := by
      have hv := h _ _ (shifted hp.1 a ha u hu)
      simp only [execute_indexed, Function.iterate_zero_apply] at hv
      exact hv
    exact incompatible hp.1 P a ha z hg _ (hs z hgap) (hs (-z) (by rwa [norm_neg]))
  rcases le_max_iff.mp hb with hs | hc
  · let q : LongTails.Setups.PointwiseHessianStationarity.Params :=
      ⟨p.d,p.L₀,p.L₁,p.Δ,16 * p.ε,p.ε⟩
    have ht' : (1 : ℝ) ≤ b 0 := by exact_mod_cast ht
    have hq : LongTails.Setups.PointwiseHessianStationarity.spec.valid q := by
      refine ⟨⟨h₀,h₁,hL,hΔ,mul_nonneg (by norm_num) hε.le,hε⟩,le_rfl,?_,?_⟩
      · change 2 ^ 39 ≤ gradientCost p
        linarith
      · change 2 ^ 140 * (1 + ⌈gradientCost p⌉₊) ^ 4 ≤ p.d
        exact_mod_cast gradient_dim hp
    have hl : b 0 ≤ RelativeHessianTuning.limit q := by
      apply Nat.le_floor
      change (b 0 : ℝ) ≤ gradientCost p / 2 ^ 39
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 39)).mpr
      linarith
    obtain ⟨f,O,hf,hh⟩ := RelativeHessianHardness.hard q hq A b hl
    exact ⟨f,O,⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.2⟩,fun h => hh ⟨h.1,h.2.1,h.2.2.1⟩⟩
  · exact BarrierSaddleHardness.curvature hp A b ht hc

end LongTails.Proofs.PointwiseSaddleLower
