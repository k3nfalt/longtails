import LongTails.Proofs.TimedLocalPrecision

open MeasureTheory LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex (IID)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedLocal

noncomputable section

lemma transfer {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure X} {ν : Measure Y} {u : X → Y}
    (h : MeasurePreserving u μ ν) {f : Y → E} (hm : Measurable f) :
    (∫ x, f (u x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hm.aestronglyMeasurable, h.map_eq]

variable {p : Params} {f : Point p → ℝ} {g : Point p → p.Ω → Point p} {r : Point p}
  {μ : Measure p.Ω} {q : ℝ} {K : ℕ}
  {ν : Measure (ℕ → p.Ω)} {η : Measure (ℕ → ℕ → p.Ω)}

lemma avg_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) (x : ℕ → E) (y : E) :
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i - y =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (x i - y) := by
  rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]

def raw (p : Params) (K : ℕ) (g : Point p → p.Ω → Point p) (c : Point p)
    (ξ : ℕ → ℕ → p.Ω) :=
  pool p fun i => batch p K g c (ξ (i+1))

lemma batch_meas (h : Model p f g μ r) (K : ℕ)
    {X : Type*} [MeasurableSpace X] {c : X → Point p} {ξ : X → ℕ → p.Ω}
    (hc : Measurable c) (hx : Measurable ξ) :
    Measurable (fun x => batch p K g (c x) (ξ x)) := by
  have hg (j : ℕ) : Measurable (fun x => g (c x) (ξ x j)) :=
    h.measurable.comp (hc.prodMk ((measurable_pi_apply j).comp hx))
  unfold batch
  exact (measurable_const (a := (K : ℝ)⁻¹)).smul (Finset.measurable_fun_sum _ (fun i _ => hg i))

lemma estimate_meas (h : Model p f g μ r) (K : ℕ)
    {X : Type*} [MeasurableSpace X] {c : X → Point p} {ξ : X → ℕ → ℕ → p.Ω}
    (hc : Measurable c) (hx : Measurable ξ) :
    Measurable (fun x => estimate p K g (c x) (ξ x)) := by
  have hh (i : ℕ) := (mean_meas p).comp (batch_meas h K hc ((measurable_pi_apply (i+1)).comp hx))
  simp only [Function.comp_def] at hh
  unfold estimate pool
  fun_prop

lemma raw_meas (h : Model p f g μ r) (K : ℕ) (c : Point p) :
    Measurable (raw p K g c) := by
  have hh (i : ℕ) := batch_meas h K (measurable_const (a := c))
    (measurable_pi_apply (i+1) (X := fun _ : ℕ => ℕ → p.Ω))
  unfold raw pool
  fun_prop

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]

lemma batch_stats (h : Model p f g μ r) (hK : 0 < K)
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν) (c : Point p) :
    let b := fun ξ => batch p K g c ξ - gradient f c
    Integrable b ν ∧ (∫ ξ, b ξ ∂ν) = 0 ∧ Integrable (fun ξ => ‖b ξ‖^2) ν ∧
      (∫ ξ, ‖b ξ‖^2 ∂ν) ≤ p.σ^2 / K := by
  simp only [batch, avg_sub hK]
  exact batch_noise hd ((oracle_meas h c).sub measurable_const)
    ((noise_mem h c).integrable (by norm_num)) (noise_zero h c) (h.second c) (h.noise c) hK

lemma raw_stats (h : Model p f g μ r) (hp : Tuning p K q)
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν)
    (hw : IID (fun i (ξ : ℕ → ℕ → p.Ω) => ξ i) ν η) (c : Point p) :
    let b := fun ξ => raw p K g c ξ - gradient f c
    Integrable b η ∧ (∫ ξ, b ξ ∂η) = 0 ∧ Integrable (fun ξ => ‖b ξ‖^2) η ∧
      (∫ ξ, ‖b ξ‖^2 ∂η) ≤ p.σ^2 / (p.m * (K : ℝ)) := by
  obtain ⟨hi,hz,hv,hb⟩ := batch_stats h hp.steps hd c
  let e := fun ξ => batch p K g c ξ - gradient f c
  have hm : Measurable e := (batch_meas h K measurable_const measurable_id).sub measurable_const
  obtain ⟨hi',hz',hv',hb'⟩ := batch_noise hw hm hi hz hv hb hp.workers
  let B := fun ξ : ℕ → ℕ → p.Ω => (p.m : ℝ)⁻¹ • ∑ i ∈ Finset.range p.m, e (ξ i)
  have hB : Measurable B := by unfold B; fun_prop
  have ht : MeasurePreserving (fun ξ : ℕ → ℕ → p.Ω => fun i => ξ (i+1)) η η :=
    measurePreserving_snd.comp (split_iid hw)
  simp only [raw,pool,avg_sub hp.workers]
  refine ⟨ht.integrable_comp_of_integrable hi', (transfer ht hB).trans hz',
    ht.integrable_comp_of_integrable hv', ?_⟩
  exact (transfer ht (f := fun ξ => ‖B ξ‖^2) (by fun_prop)).le.trans
    (hb'.trans (le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)))

lemma single_error (h : Model p f g μ r) (hp : Tuning p K q)
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν) {c : Point p} (hc : ‖c‖ ≤ p.D) :
    let d := fun ξ => ‖decodeMean p (batch p K g c ξ) - batch p K g c ξ‖
    Integrable d ν ∧ (∫ ξ, d ξ ∂ν) ≤ tolerance p := by
  intro d
  obtain ⟨_,_,hi,hb⟩ := batch_stats h hp.steps hd c
  have hm := batch_meas h K (measurable_const (a := c)) (measurable_id (α := ℕ → p.Ω))
  have hd' : Measurable d := ((mean_meas p |>.comp hm).sub hm).norm
  have hi' := (integrable_const (tolerance p/2)).add (hi.div_const (radius p/2))
  have hu := fun ξ => mean_error h hp.toValid hc (batch p K g c ξ)
  have hi'' := hi'.mono_nonneg hd'.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (Filter.Eventually.of_forall hu)
  refine ⟨hi'', (integral_mono hi'' hi' hu).trans ?_⟩
  erw [integral_add (integrable_const _) (hi.div_const _), integral_const, probReal_univ, one_smul,
    integral_div]
  have hr := radius_pos hp.toValid
  have ht := tol_pos hp.toValid
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hp.steps
  have hs := hp.smooth
  have hv := hp.variation
  have hD := hp.radius
  have hx : p.σ^2 ≤ tolerance p * radius p / 4 := by
    unfold radius
    rw [mul_add, mul_add, mul_div_cancel₀ _ ht.ne']
    nlinarith [show 0 ≤ tolerance p * (4*(p.L+p.S)*p.D) by positivity]
  have hh := hb.trans ((div_le_self (sq_nonneg _) hk).trans hx)
  rw [← sub_nonneg] at hh
  field_simp
  linarith only [hh]

omit [IsProbabilityMeasure η] in
lemma pool_error (h : Model p f g μ r) (hp : Tuning p K q)
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν)
    (hw : IID (fun i (ξ : ℕ → ℕ → p.Ω) => ξ i) ν η)
    {c : Point p} (hc : ‖c‖ ≤ p.D) :
    let d := fun ξ => ‖estimate p K g c ξ - raw p K g c ξ‖
    Integrable d η ∧ (∫ ξ, d ξ ∂η) ≤ tolerance p := by
  intro d
  let e := fun ξ => ‖decodeMean p (batch p K g c ξ) - batch p K g c ξ‖
  have hm := batch_meas h K (measurable_const (a := c)) (measurable_id (α := ℕ → p.Ω))
  have he : Measurable e := ((mean_meas p |>.comp hm).sub hm).norm
  have he' := single_error h hp hd hc
  have hp' (i : ℕ) : MeasurePreserving (fun ξ : ℕ → ℕ → p.Ω => ξ (i+1)) η ν :=
    ⟨hw.measurable _,hw.marginal _⟩
  let F := fun i (ξ : ℕ → ℕ → p.Ω) => e (ξ (i+1))
  have hi (i : ℕ) (_ : i ∈ Finset.range p.m) : Integrable (F i) η :=
    (hp' i).integrable_comp_of_integrable he'.1
  have hu (ξ : ℕ → ℕ → p.Ω) :
      d ξ ≤ (p.m : ℝ)⁻¹ * ∑ i ∈ Finset.range p.m, F i ξ := by
    unfold d estimate raw pool
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hm' : Measurable d := ((estimate_meas h K measurable_const measurable_id).sub
      (raw_meas h K c)).norm
  have hi' := (integrable_finsetSum _ hi).const_mul (p.m : ℝ)⁻¹
  have hi'' := hi'.mono_nonneg hm'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hu)
  refine ⟨hi'', (integral_mono hi'' hi' hu).trans ?_⟩
  erw [integral_const_mul, integral_finsetSum _ hi]
  have hw' := hp.workers
  rw [inv_mul_le_iff₀ (by positivity)]
  simpa using Finset.sum_le_card_nsmul (Finset.range p.m) (fun i => ∫ ξ, F i ξ ∂η)
    (tolerance p) (fun i _ => (transfer (hp' i) he).le.trans he'.2)

end

end LongTails.Proofs.TimedLocal
