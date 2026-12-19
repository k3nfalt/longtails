import LongTails.Proofs.TimedLocalOuter

open MeasureTheory LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex (IID)

namespace LongTails.Proofs.TimedLocal

variable {p : Params} {f : Point p → ℝ} {g : Point p → p.Ω → Point p} {r : Point p}
  {μ : Measure p.Ω} {q : ℝ} {K R : ℕ}

lemma epoch_count (hp : Valid p) (hk : 0 < K) (he : R = epochs p K) :
    0 < R ∧ 256*p.L*p.D^2 ≤ (R : ℝ)^2 * p.ε * K^2 ∧
    1048576*p.S^2*p.D^4 ≤ (R : ℝ)^4 * p.ε^2 * K ∧
    512*p.σ^2*p.D^2 ≤ (R : ℝ) * p.ε^2 * p.m * K := by
  have hd := hp.radius
  have hl := hp.smooth
  have hs := hp.variation
  have hε := hp.accuracy
  have hm := hp.workers
  let a := 16 * Real.sqrt (p.L/p.ε) * p.D / K
  let b := 32 * Real.sqrt (p.S / (p.ε * Real.sqrt K)) * p.D
  let c := 512 * (p.σ*p.D/p.ε)^2 / (p.m * (K : ℝ))
  have h : a+b+c ≤ (R : ℝ) := he.symm ▸ Nat.le_ceil _
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨by exact_mod_cast (show 0 < (R : ℝ) by linarith),?_,?_,?_⟩
  · have hu := pow_le_pow_left₀ ha.le (show a ≤ (R : ℝ) by linarith) 2
    unfold a at hu
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hu
    field_simp at hu
    linarith
  · have hu := pow_le_pow_left₀ hb (show b ≤ (R : ℝ) by linarith) 4
    unfold b at hu
    rw [show 4 = 2*2 by norm_num, pow_mul] at hu
    simp only [mul_pow,Real.sq_sqrt (show 0 ≤ p.S / (p.ε * Real.sqrt K) by positivity),
      div_pow,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) K)] at hu
    field_simp at hu
    norm_num at hu
    linarith
  · have hu : c ≤ (R : ℝ) := by linarith
    unfold c at hu
    field_simp at hu
    linarith

lemma tuning (hp : Valid p) (hk : 0 < K) (he : R = epochs p K) :
    Tuning p K (factor p R) := by
  obtain ⟨hr,h1,h2,_⟩ := epoch_count hp hk he
  have hd := hp.radius
  have hε := hp.accuracy
  refine ⟨hp,hk,?_,?_,?_⟩ <;> unfold factor
  · positivity
  · field_simp
    linarith only [h1]
  · field_simp
    linarith only [h2,show 0 ≤ p.S^2*p.D^4 by positivity]

lemma total_cost (hp : Valid p) (hk : 0 < K) (he : R = epochs p K) :
    p.D^2 + R * penalty p K (factor p R) (R-1) ≤ anchor (factor p R) R * p.ε := by
  obtain ⟨hr,_,_,hn⟩ := epoch_count hp hk he
  have hd := hp.radius
  have hε := hp.accuracy
  have hm := hp.workers
  have hr' : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hA : speed (factor p R) (R-1) ≤ 16*p.D^2 / (R * p.ε) := by
    unfold speed height factor
    rw [Nat.cast_sub hr, Nat.cast_one]
    field_simp
    linarith
  let A := 16*p.D^2 / (R * p.ε)
  have hh : (R:ℝ)*penalty p K (factor p R) (R-1) ≤
      R*(2*A^2*(p.σ^2 / (p.m * (K : ℝ))) + 2*A*p.D*tolerance p + 4*A^2*tolerance p^2) := by
    have hs : 0 < speed (factor p R) (R-1) := by unfold speed height factor; positivity
    have ht := tol_pos hp
    unfold penalty
    gcongr
  have h1 : (R:ℝ)*(2*A^2*(p.σ^2 / (p.m * (K : ℝ)))) ≤ p.D^2 := by
    unfold A
    field_simp
    linarith only [hn]
  have h2 : (R:ℝ)*(2*A*p.D*tolerance p) ≤ p.D^2 := by
    unfold A tolerance
    field_simp
    norm_num
  have h3 : (R:ℝ)*(4*A^2*tolerance p^2) ≤ p.D^2 := by
    unfold A tolerance
    field_simp
    linarith
  have h4 : 4*p.D^2 ≤ anchor (factor p R) R * p.ε := by
    unfold anchor factor height
    field_simp
    linarith
  linarith only [h1,h2,h3,h4,hh]

lemma accuracy (h : Model p f g μ r) (hp : Valid p) [IsProbabilityMeasure μ]
    {ν : Measure (ℕ → p.Ω)} {η : Measure (ℕ → ℕ → p.Ω)} {P : Measure (Samples p)}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] [IsProbabilityMeasure P]
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν)
    (hw : IID (fun i (ξ : ℕ → ℕ → p.Ω) => ξ i) ν η)
    (hs : IID (fun i (ξ : Samples p) => ξ i) η P) :
    Measurable (output p g) ∧ Integrable (fun ξ => f (output p g ξ) - f r) P ∧
      (∫ ξ, f (output p g ξ) - f r ∂P) ≤ p.ε := by
  let K := depth p
  let R := epochs p K
  let q := factor p R
  have hk : 0 < K := Nat.succ_pos _
  have hr := (epoch_count hp hk (rfl : R = epochs p K)).1
  have ht := tuning hp hk (rfl : R = epochs p K)
  have hh := train_energy h ht hd hw hs R R 0 (by simp) (0,0)
    ⟨by simpa using hp.radius.le, by simpa using hp.radius.le⟩
  let G := fun ξ => outer p q R f r (train p K q g R 0 (0,0) ξ)
  have hm : Measurable (output p g) :=
    (train_meas h K q R 0 (s := fun _ => (0,0)) measurable_const measurable_id).fst
  have ha : 0 < anchor q R := by
    have hq : 0 < q := ht.pos
    unfold anchor height
    positivity
  have hu (ξ : Samples p) : f (output p g ξ) - f r ≤ G ξ / anchor q R := by
    rw [le_div_iff₀ ha,mul_comm]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hi := (hh.1.div_const (anchor q R)).mono_nonneg
    (((loss_meas h).comp hm).sub measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => gap_pos h _) (Filter.Eventually.of_forall hu)
  refine ⟨hm,hi,(integral_mono hi (hh.1.div_const (anchor q R)) hu).trans ?_⟩
  erw [integral_div,div_le_iff₀ ha,mul_comm p.ε]
  refine hh.2.trans ?_
  have h0 : outer p q 0 f r (0,0) ≤ p.D^2 := by
    simpa [outer,anchor] using pow_le_pow_left₀ (norm_nonneg _) h.radius 2
  exact (add_le_add_left h0 _).trans (total_cost hp hk rfl)

end LongTails.Proofs.TimedLocal
