import LongTails.Proofs.EnvelopeEscape

namespace LongTails.Proofs.EnvelopeDescent

open LongTails.Setups.EnvelopeSaddle LongTails.Algorithms.AdaptiveSaddle EnvelopeScale
open LongTails.Algorithms.PointwiseHessianModelFlow (energyCap velocity stopTime energy displacement radius)
open HessianModelFlowPath
open LongTails.Algorithms

variable {p : Bounds} {h : ℝ}

lemma model_valid (hp : Regular p) (hh : 0 < h) :
    LongTails.Setups.PointwiseHessianStationarity.broadSpec.valid (model p.toPublic h) := by
  have hs := target_pos hp hh

  simp only [model]
  exact ⟨by positivity, by positivity, by positivity, hh, le_rfl, hs⟩

lemma sufficient_cap (hp : Regular p) (hh : 0 < h) :
    h / 4096 ≤ 3 / 4 * energyCap (model p.toPublic h) := by
  let q := model p.toPublic h
  let s := target p.toPublic h
  have hs : 0 < s := target_pos hp hh
  have hr : 0 < radius q := radius_pos (model_valid hp hh)
  have hscale := radius_scale (model_valid hp hh)
  change (s ^ 3 / h ^ 2 + s ^ 3 / h ^ 2 / s * s) * radius q ^ 2 = s / 16 at hscale
  rw [div_mul_cancel₀ _ hs.ne'] at hscale
  have hsquare : (s * radius q) ^ 2 = h ^ 2 / 32 := by
    field_simp at hscale
    nlinarith only [hscale]
  change h / 4096 ≤ 3 / 4 * (s * radius q / 2)
  have hlow : h / 8 ≤ s * radius q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [hsquare]
    nlinarith
  linarith

noncomputable def jet {q : Public} (f : Point q → ℝ) (x : Point q) : Reply q :=
  (f x, gradient f x, fderiv ℝ (gradient f) x)

open LongTails.Setups.PointwiseHessianStationarity (broadSpec)

private lemma oracle_step {q : LongTails.Setups.PointwiseHessianStationarity.Params}
    (hq : broadSpec.valid q) {f : LongTails.Setups.PointwiseHessianStationarity.Point q → ℝ}
    (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ q.L₀ + q.L₁ * ‖gradient f x‖)
    (x : LongTails.Setups.PointwiseHessianStationarity.Point q)
    (hc : h / 4096 ≤ 3 / 4 * energyCap q) :
    let y := PointwiseHessianModelFlow.output (PointwiseHessianModelFlow.step q x
      (gradient f x) (fderiv ℝ (gradient f) x))
    f y ≤ f x ∧ (‖gradient f y‖ ≤ q.ε ∨ f y + h / 4096 ≤ f x) := by
  let g := gradient f x
  let H := fderiv ℝ (gradient f) x
  let τ := stopTime q g H
  have hs := hq.2.2.2.2.2
  dsimp only
  rw [PointwiseHessianModelFlow.step]
  by_cases hn : ‖gradient f x‖ ≤ q.ε
  · rw [ite_eq_left hn]
    exact ⟨le_rfl, Or.inl hn⟩
  rw [ite_eq_right hn]
  let y := x + displacement g H τ
  have hg : q.ε < ‖gradient f x‖ := lt_of_not_ge hn
  obtain ⟨he, hd⟩ := HessianModelFlowDescent.stopped_estimates hq hf hT x hg
  obtain ⟨hτ, _, hend⟩ := stop_spec g H hq hg
  have he₀ : 0 ≤ energy g H τ := intervalIntegral.integral_nonneg hτ (fun _ _ => sq_nonneg _)
  change f y + 3 / 4 * energy g H τ ≤ f x at hd
  suffices f y ≤ f x ∧ (‖gradient f y‖ ≤ q.ε ∨ f y + h / 4096 ≤ f x) by
    dsimp only
    split <;> exact this
  refine ⟨by linarith, ?_⟩
  rcases hend with hvel | hend
  · left
    change ‖gradient f y - velocity g H τ‖ ≤ q.ε / 15 at he
    change ‖velocity g H τ‖ ≤ q.ε / 2 at hvel
    linarith [norm_le_norm_sub_add (gradient f y) (velocity g H τ)]
  · right
    change energy g H τ = energyCap q at hend
    linarith

lemma flow_descent (hp : Regular p) (hh : 0 < h) (hsmall : h ≤ unitDrop p)
    {f : Point p.toPublic → ℝ} (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.ℓ ‖gradient f x‖)
    (x : Point p.toPublic) :
    let y := flow p.toPublic h x (jet (q := p.toPublic) f x)
    f y ≤ f x ∧ (‖gradient f y‖ ≤ target p.toPublic h ∨ f y + h / 4096 ≤ f x) := by
  have hb (y : Point p.toPublic) : ‖fderiv ℝ (fderiv ℝ (gradient f)) y‖ ≤
      (model p.toPublic h).L₀ + (model p.toPublic h).L₁ * ‖gradient f y‖ :=
    (hT y).trans (envelope hp hh hsmall (norm_nonneg (gradient f y)))
  exact oracle_step (model_valid hp hh) hf hb x (sufficient_cap hp hh)

lemma trial (hp : Regular p) (hh : 0 < h) (hsmall : h ≤ unitDrop p)
    {f : Point p.toPublic → ℝ} (hf : ContDiff ℝ 3 f)
    (hT : ∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.ℓ ‖gradient f x‖)
    (x : Point p.toPublic) :
    let y := flow p.toPublic h x (jet (q := p.toPublic) f x)
    ¬stationary p.toPublic f y →
      f (proposal p.toPublic h y (jet (q := p.toPublic) f y)) + h / 4096 ≤ f x := by
  intro y hn
  obtain ⟨hdec, hprogress⟩ := flow_descent hp hh hsmall hf hT x
  by_cases hg : ‖gradient f y‖ ≤ target p.toPublic h
  · exact (EnvelopeEscape.escape hp hh hsmall hf hT y hg hn).trans hdec
  · simp only [jet, proposal, hg, ite_false]
    exact hprogress.resolve_left hg

end LongTails.Proofs.EnvelopeDescent
