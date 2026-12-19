import LongTails.Proofs.LocalAccelerationSampling
import LongTails.Proofs.LocalAccelerationWeights

open MeasureTheory LongTails.Algorithms.LocalAcceleration
open LongTails.Setups.IntermittentPairedGradients
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex (IID)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.LocalAcceleration

variable {p : Params} {f : p.E → ℝ} {g : p.E → p.Ω → p.E} {r : p.E}
  {μ : Measure p.Ω}

lemma residual_pos (h : Model p f g μ r) (z x : p.E) : 0 ≤ remainder f z x :=
  sub_nonneg.mpr (OracleTemplate.Gradient.convex_support h.convex h.grad x z)

lemma gap_pos (h : Model p f g μ r) (z : p.E) : 0 ≤ f z - f r :=
  sub_nonneg.mpr (h.minimum (Set.mem_univ z))

lemma oracle_meas (h : Model p f g μ r) (x : p.E) : Measurable (g x) :=
  h.measurable.comp (measurable_const.prodMk measurable_id)

noncomputable def noise (g : p.E → p.Ω → p.E) (f : p.E → ℝ) (x : p.E) (ω : p.Ω) :=
  g x ω - gradient f x

variable [IsProbabilityMeasure μ]

lemma noise_mem (h : Model p f g μ r) (x : p.E) :
    MemLp (noise (p := p) g f x) 2 μ :=
  (memLp_two_iff_integrable_sq_norm
    ((h.integrable x).sub (integrable_const _)).aestronglyMeasurable).mpr (h.second x)


lemma noise_zero (h : Model p f g μ r) (x : p.E) :
    (∫ ω, noise (p := p) g f x ω ∂μ) = 0 := by
  unfold noise
  rw [integral_sub (h.integrable x) (integrable_const _), h.unbiased]
  simp

lemma noise_bound (h : Model p f g μ r) (x : p.E) (rev : Bool := false) :
    (∫ ω, ‖noise (p := p) g f x ω‖^2 ∂μ) ≤ 4*p.V*(if rev then remainder f x r else remainder f r x) + 2*p.σ^2 := by
  let e := noise (p := p) g f
  have hi := (noise_mem h x).sub (noise_mem h r)
  have hi' : Integrable (fun ω => ‖e x ω - e r ω‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  have hu := integral_mono (h.second x)
    ((hi'.const_mul 2).add ((h.second r).const_mul 2)) (fun ω => by
      change ‖e x ω‖^2 ≤ 2*‖e x ω - e r ω‖^2 + 2*‖e r ω‖^2
      have hs := sq_nonneg ‖e x ω - (2 : ℝ) • e r ω‖
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right] at hs
      rw [norm_sub_sq_real]
      linarith)
  erw [integral_add (hi'.const_mul 2) ((h.second r).const_mul 2),
    integral_const_mul, integral_const_mul] at hu
  unfold remainder noise
  dsimp [e, noise] at hu
  split
  · have hv := h.variation x r
    simp_rw [norm_sub_rev (g r _ - gradient f r)] at hv
    linarith only [hu, h.noise, hv]
  · linarith only [hu, h.noise, h.variation r x]

noncomputable def innovation (g : p.E → p.Ω → p.E) (f : p.E → ℝ)
    (t : ℕ) (z x : p.E) (ω : p.Ω) :=
  if t = 0 then noise (p := p) g f x ω
  else noise (p := p) g f x ω - noise (p := p) g f z ω

lemma innovation_moments (h : Model p f g μ r) (t : ℕ) (z x : p.E) :
    let e := innovation (p := p) g f t z x
    Integrable e μ ∧ (∫ ω, e ω ∂μ) = 0 ∧ Integrable (fun ω => ‖e ω‖^2) μ ∧
      (∫ ω, ‖e ω‖^2 ∂μ) ≤ if t = 0 then 4*p.V*remainder f r x + 2*p.σ^2
        else 2*p.V*remainder f z x := by
  have hi (y : p.E) : Integrable (noise (p := p) g f y) μ :=
    (h.integrable y).sub (integrable_const _)
  by_cases ht : t = 0
  · unfold innovation; simp only [ht, ↓reduceIte]
    exact ⟨hi x, noise_zero h x, h.second x, noise_bound h x⟩
  · unfold innovation; simp only [ht, ↓reduceIte]
    have hm := (noise_mem h x).sub (noise_mem h z)
    refine ⟨(hi x).sub (hi z), ?_,
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm, h.variation z x⟩
    rw [integral_sub (hi x) (hi z), noise_zero h x, noise_zero h z, sub_zero]

noncomputable def snapshot (p : Params) (g : p.E → p.Ω → p.E)
    (z : p.E) (ξ : ℕ → p.Ω) := (answer p g (.batch z) ξ 0).1

noncomputable def bias (p : Params) (f : p.E → ℝ) (t : ℕ) (z a : p.E) :=
  if t = 0 then 0 else a - gradient f z

lemma snapshot_moments (h : Model p f g μ r) (hp : Valid p)
    {P : Measure (ℕ → p.Ω)} [IsProbabilityMeasure P]
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ P) (t : ℕ) (z : p.E) :
    let b := fun ξ => bias p f t z (snapshot p g z ξ)
    Integrable b P ∧ (∫ ξ, b ξ ∂P) = 0 ∧ Integrable (fun ξ => ‖b ξ‖^2) P ∧
      (∫ ξ, ‖b ξ‖^2 ∂P) ≤
        if t = 0 then 0 else (4*p.V*(f z - f r) + 2*p.σ^2) / (p.m * (p.K : ℝ)) := by
  by_cases ht : t = 0
  · simp [bias, ht]
  have hn := Nat.mul_pos hp.workers hp.steps
  have hg : gradient f r = 0 :=
    by
      apply (InnerProductSpace.toDual ℝ p.E).injective
      rw [map_zero]
      exact (h.minimum.isLocalMin (by simp)).hasFDerivAt_eq_zero (h.grad r).hasFDerivAt
  have hs := noise_bound h z true
  rw [ite_eq_left rfl, remainder, hg, inner_zero_left, sub_zero] at hs
  have hb := batch_noise hd ((oracle_meas h z).sub_const (gradient f z))
    ((h.integrable z).sub (integrable_const (gradient f z))) (noise_zero h z) (h.second z) hs hn
  have he : (fun ξ => bias p f t z (snapshot p g z ξ)) =
      fun ξ : ℕ → p.Ω => ((p.m * p.K : ℕ) : ℝ)⁻¹ •
        ∑ i ∈ Finset.range (p.m * p.K), (g z (ξ i) - gradient f z) := by
    funext ξ
    simp only [snapshot, bias, ht, ↓reduceIte, answer, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (show ((p.m*p.K : ℕ) : ℝ) ≠ 0 by positivity)]
  rw [he]
  dsimp only
  rw [ite_eq_right ht, ← Nat.cast_mul]
  exact hb

end LongTails.Proofs.LocalAcceleration
