import LongTails.Proofs.LocalAccelerationRounds

open LongTails.Setups.IntermittentPairedGradients

namespace LongTails.Proofs.LocalAcceleration

noncomputable section

def duration (p : Params) : ℕ :=
  let k := (p.K : ℝ)
  ⌈32 * Real.sqrt (((p.L / k + p.V) * p.D^2 + Real.sqrt k * p.σ * p.D) / (k * p.ε)) +
    2048 * (p.V + p.σ^2 / p.ε) * p.D^2 / (p.m * k * p.ε)⌉₊

def tuning (p : Params) : ℝ :=
  2 * p.D^2 / ((duration p : ℝ)^2 * p.ε)

variable {p : Params}

lemma durations (hp : Valid p) :
    let R := (duration p : ℝ)
    let K := (p.K : ℝ)
    0 < R ∧
    256*p.L*p.D^2 ≤ K^2*R^2*p.ε ∧
    640*p.V*p.D^2 ≤ K*R^2*p.ε ∧
    512*p.V*p.D^2 ≤ p.m*K*R*p.ε ∧
    8192*p.D^2*p.σ^2 ≤ R^4*p.ε^2*K ∧
    2048*p.D^2*p.σ^2 ≤ p.m*K*R*p.ε^2 := by
  intro R K
  have hK : 0 < K := by unfold K; exact_mod_cast hp.steps
  have hm := hp.workers
  have hD := hp.radius
  have hL := hp.smooth
  have hV := hp.variation
  have hσ := hp.noise
  have hε := hp.accuracy
  let A := ((p.L / K + p.V) * p.D^2 + Real.sqrt K * p.σ * p.D) / (K * p.ε)
  let B := 2048 * (p.V + p.σ^2 / p.ε) * p.D^2 / (p.m * K * p.ε)
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hc : 32 * Real.sqrt A + B ≤ R := Nat.le_ceil _
  have h1 : 32 * Real.sqrt A ≤ R := by linarith
  have h2 : B ≤ R := by linarith [Real.sqrt_nonneg A]
  have hR : 0 < R := lt_of_lt_of_le (by positivity) h1
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, Real.sq_sqrt ha.le] at h3
  have h4 : 1024 * ((p.L/K+p.V)*p.D^2 + Real.sqrt K*p.σ*p.D) ≤ R^2*(K*p.ε) := by
    rw [← le_div_iff₀' (by norm_num : (0:ℝ)<1024)]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).mpr
    unfold A at h3
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h3
    linarith only [h3]
  have h5 : 2048 * (p.V*p.ε + p.σ^2) * p.D^2 ≤ R*p.m*K*p.ε^2 := by
    unfold B at h2
    field_simp at h2
    linarith only [h2]
  have h6 : 1024 * (p.L/K)*p.D^2 ≤ R^2*(K*p.ε) ∧
      640*p.V*p.D^2 ≤ K*R^2*p.ε ∧
      1024*Real.sqrt K*p.σ*p.D ≤ R^2*(K*p.ε) := by
    have h7 : 0 ≤ p.L/K*p.D^2 := by positivity
    have h8 : 0 ≤ p.V*p.D^2 := by positivity
    have h9 : 0 ≤ Real.sqrt K*p.σ*p.D := by positivity
    exact ⟨by linarith only [h4,h8,h9], by linarith only [h4,h7,h8,h9],
      by linarith only [h4,h7,h8]⟩
  refine ⟨hR, ?_, h6.2.1, ?_, ?_, ?_⟩
  · have hu := mul_le_mul_of_nonneg_right h6.1 hK.le
    field_simp at hu
    linarith only [hu, show 0 < p.L*p.D^2 by positivity]
  · apply le_of_mul_le_mul_right _ hε
    linarith only [h5, show 0 ≤ p.σ^2*p.D^2 by positivity,
      show 0 ≤ p.V*p.ε*p.D^2 by positivity]
  · have hu := pow_le_pow_left₀ (by positivity) h6.2.2 2
    simp only [mul_pow, Real.sq_sqrt hK.le] at hu
    apply le_of_mul_le_mul_right _ hK
    linarith only [hu, show 0 ≤ K*p.σ^2*p.D^2 by positivity]
  · linarith only [h5, show 0 ≤ p.V*p.ε*p.D^2 by positivity]

lemma schedule (hp : Valid p) : Schedule p (tuning p) (duration p) := by
  obtain ⟨hr, hl, hv, hb, _, _⟩ := durations hp
  have hR : 0 < duration p := by exact_mod_cast hr
  have hε := hp.accuracy
  have hD := hp.radius
  refine ⟨⟨hp, ?_, ?_, ?_⟩, hR, ?_⟩
  · unfold tuning
    positivity
  · unfold tuning
    field_simp
    linarith only [hl]
  · unfold tuning
    field_simp
    linarith only [hv]
  · unfold tuning
    field_simp
    linarith only [hb]

lemma expense (hp : Valid p) :
    p.D^2 + (duration p : ℝ) * price p (tuning p) (duration p) +
      startCost p (tuning p) 0 / 2 ≤ tuning p * ((duration p : ℝ)+3)^2 * p.ε := by
  obtain ⟨hr, _, _, _, hi, hb⟩ := durations hp
  have hm := hp.workers
  have hk := hp.steps
  have hε := hp.accuracy
  have hD := hp.radius
  have ht : 0 < tuning p := (schedule hp).pos
  have h1 : (duration p : ℝ) * price p (tuning p) (duration p) ≤ p.D^2 / 2 := by
    unfold price tuning
    field_simp
    linarith only [hb]
  have h2 : startCost p (tuning p) 0 ≤ p.D^2 := by
    simp only [startCost, ↓reduceIte, tuning]
    field_simp
    linarith only [hi]
  have h3 : tuning p * (duration p : ℝ)^2 * p.ε = 2*p.D^2 := by
    unfold tuning
    field_simp
  have h4 : (duration p : ℝ)^2 ≤ ((duration p : ℝ)+3)^2 := by nlinarith
  linarith only [h1, h2, h3, mul_le_mul_of_nonneg_right h4 (show 0 ≤ tuning p*p.ε by positivity)]

end

end LongTails.Proofs.LocalAcceleration
