import LongTails.Setups.PointwiseHessianSosp
import LongTails.Proofs.RelativeHessianInstance
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace LongTails.Proofs.PointwiseSospZero

open LongTails.Setups.PointwiseHessianSosp FullGeneralizedSmoothZeroQuery OracleTemplate MeasureTheory

variable {p : Params}

noncomputable def oracle (p : Params) (f : Point p → ℝ) : Oracle (Point p) (Reply p) where
  answer _ q _ := RelativeHessianOracle.jet f q.2

lemma admissible (hp : regular p) {L : ℝ} (hL : 0 < L) {z : Point p}
    (hz : L / 2 * ‖z‖ ^ 2 ≤ p.Δ) :
    spec.admissible p (quadratic L z) (oracle p (quadratic L z)) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ => rfl⟩
  · exact contDiff_const.mul ((show ContDiff ℝ 3 (fun x : Point p => x - z) from
      contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ))
  · intro x
    have hg : gradient (quadratic L z) = field L z := funext fun y =>
      (quadratic_gradient L z y).gradient
    have hH : fderiv ℝ (field L z) = fun _ => L • ContinuousLinearMap.id ℝ (Point p) := by
      funext y
      exact (((hasFDerivAt_id y).sub_const z).const_smul L).fderiv
    have h₀ : fderiv ℝ (fun _ : Point p => L • ContinuousLinearMap.id ℝ (Point p)) x = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (L • ContinuousLinearMap.id ℝ (Point p)) x).fderiv
    rw [hg, hH, h₀]
    have hzero : ‖(0 : Point p →L[ℝ] Point p →L[ℝ] Point p)‖ = 0 :=
      @norm_zero (Point p →L[ℝ] Point p →L[ℝ] Point p) _
    rw [hzero]
    exact add_nonneg hp.1 (mul_nonneg hp.2.1 (norm_nonneg _))
  intro x
  apply (sub_le_self _ (quadratic_nonneg L hL.le z x)).trans
  simpa only [quadratic, zero_sub, norm_neg] using hz

lemma separation {L : ℝ} (hL : 0 < L) (u x : Point p) :
    2 * L * ‖u‖ ≤ ‖gradient (quadratic L u) x‖ + ‖gradient (quadratic L (-u)) x‖ := by
  rw [(quadratic_gradient L u x).gradient, (quadratic_gradient L (-u) x).gradient]
  apply le_trans _ (norm_sub_le _ _)
  unfold field
  rw [← smul_sub, show x - u - (x - -u) = (-2 : ℝ) • u by module, norm_smul, norm_smul,
    Real.norm_of_nonneg hL.le, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact le_of_eq (by ring)

lemma hard (hp : spec.valid p) (A : Algorithm (Point p) (Reply p) (Point p)) :
    ∃ (f : Point p → ℝ) (O : Oracle (Point p) (Reply p)), spec.admissible p f O ∧
      ¬ spec.successful p f (fun ω : A.Seed × ((k : ℕ) → O.Seed k) =>
        execute O A (fun _ => 0) ω.1 ω.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have hd : 0 < p.d := lt_of_lt_of_le (by positivity) hp.2
  have hΔ := hp.1.2.2.2.1
  have he := hp.1.2.2.2.2.1
  let L := 16 * p.ε ^ 2 / p.Δ
  let r := p.Δ / (4 * p.ε)
  let u : Point p := EuclideanSpace.single ⟨0, hd⟩ r
  have hL : 0 < L := by unfold L; positivity
  have hu : ‖u‖ = r := by simp [u, PiLp.norm_single, Real.norm_of_nonneg (by unfold r; positivity : 0 ≤ r)]
  have hr : L / 2 * r ^ 2 ≤ p.Δ := by
    unfold L r
    field_simp
    linarith
  have hr' : 2 * L * r = 8 * p.ε := by
    unfold L r
    field_simp
    ring
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure _).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩
  let X := fun ω : A.Seed × (ℕ → Unit) => A.output (A.initial ω.1)
  let F := fun (z : Point p) (ω : A.Seed × (ℕ → Unit)) => ‖gradient (quadratic L z) (X ω)‖
  by_contra! h
  have hs (z : Point p) (hz : ‖z‖ = r) :
      Integrable (F z) (P : Measure _) ∧ (∫ ω, F z ω ∂(P : Measure _)) ≤ p.ε := by
    have hh := h _ _ (admissible hp.1 hL (z := z) (by rwa [hz]))
    have hX : (fun ω : A.Seed × (ℕ → Unit) =>
        execute (oracle p (quadratic L z)) A (fun _ => 0) ω.1 ω.2) = X := by
      funext ω
      exact (execute_eq_of_answer_eq (oracle p (quadratic L z))
        (RelativeHessianOracle.jet (quadratic L z)) (fun _ _ _ => rfl) A 0 ω.1 ω.2).trans
        (execute_iterate _ A 0 ω.1)
    erw [hX] at hh
    exact ⟨hh.2.1, hh.2.2.1⟩
  obtain ⟨hi, hi'⟩ := hs u hu
  obtain ⟨hj, hj'⟩ := hs (-u) (by rw [norm_neg, hu])
  let : IsProbabilityMeasure (P : Measure (A.Seed × (ℕ → Unit))) := P.prop
  have hsum := integral_mono (integrable_const (μ := (P : Measure _)) (2 * L * ‖u‖))
    (hi.add hj) (fun ω => separation (p := p) hL u (X ω))
  rw [integral_add hi hj, integral_const, probReal_univ, one_smul, hu, hr'] at hsum
  linarith

end LongTails.Proofs.PointwiseSospZero
