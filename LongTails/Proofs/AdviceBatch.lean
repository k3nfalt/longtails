import LongTails.Proofs.AdviceClock
import LongTails.Proofs.AcceleratedStochastic
import LongTails.Proofs.FiniteVarianceBatch
import LongTails.Proofs.IIDBlocks

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

open MeasureTheory ProbabilityTheory StochasticGradient
open LongTails.Setups.StochasticSmoothAndConvex (IsStochasticGradient)

variable {Ω : Type} [MeasurableSpace Ω] {q : Data}

def batch (g : Point q → Ω → Point q) (n : ℕ) (x : Point q) (z : Fin n → Ω) :=
  (1 / (n : ℝ)) • ∑ i, g x (z i)

lemma batch_valid {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Point q → ℝ}
    {g : Point q → Ω → Point q} (hg : IsStochasticGradient _ _ μ f g q.σ)
    (n : ℕ) (hn : 0 < n) :
    IsStochasticGradient _ _ (Measure.pi fun _ : Fin n => μ) f (batch g n)
      (Real.sqrt (q.σ ^ 2 / n)) := by
  have hm (x : Point q) : Measurable (g x) := hg.measurable.comp measurable_prodMk_left
  have hv (x : Point q) := RobustGradient.finite_mean_variance (hm x) (hg.integrable x)
    (gradient f x) (hg.variance_integrable x) (hg.unbiased x) n hn
  have he (x : Point q) := LightTail.finite_mean_integral (hg.integrable x) n hn
  refine ⟨?_, fun x => (he x).1, fun x => (he x).2.trans (hg.unbiased x), fun x => (hv x).1, ?_⟩
  · unfold Function.uncurry batch
    apply Measurable.fun_const_smul
    apply Finset.measurable_fun_sum
    intro i _
    exact hg.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  · intro x
    unfold batch
    rw [(hv x).2, Real.sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right (hg.variance x) (Nat.cast_nonneg _)

lemma block_law (μ : Measure Ω) [IsProbabilityMeasure μ] {k n : ℕ}
    (ix : Fin k × Fin n → ℕ) (hinj : Function.Injective ix) :
    MeasurePreserving (fun z : ℕ → Ω => fun i r => z (ix (i,r)))
      (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin n => μ) := by
  have hi : iIndepFun (fun k : ℕ => fun z : ℕ → Ω => z k)
      (Measure.infinitePi fun _ : ℕ => μ) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hf : MeasurePreserving (fun z : ℕ → Ω => fun j => z (ix j))
      (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : Fin k × Fin n => μ) := by
    refine ⟨by fun_prop, ?_⟩
    have he := (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun j => measurable_pi_apply (ix j))).mp (hi.precomp hinj)
    simpa only [Measure.infinitePi_map_eval] using he
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin k) (Fin n) Ω)
      (Measure.infinitePi fun _ : Fin k × Fin n => μ)
      (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin n => μ) := by
    refine ⟨(MeasurableEquiv.curry (Fin k) (Fin n) Ω).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry (fun (_ : Fin k) (_ : Fin n) => μ))
  exact hc.comp hf

lemma epoch_bound {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Point q → ℝ}
    {g : Point q → Ω → Point q} (hg : IsStochasticGradient _ _ μ f g q.σ)
    (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hl : ∀ x y, ‖gradient f x - gradient f y‖ ≤ q.L * ‖x - y‖)
    (hL : 0 < q.L) {u : Point q} (hm : IsMinOn f Set.univ u) (hr : ‖q.x0 - u‖ ≤ q.R)
    (hR : 0 < q.R) (k : ℕ) (hk : 0 < k) :
    let V := fun z => f (acceleratedRun (batch g (size q k)) (2*q.L) k 0 q.x0 q.x0 z).1 - f u
    let m := Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin (size q k) => μ
    Integrable V m ∧ (∫ z, V z ∂m) ≤ 5 * q.L * q.R ^ 2 / (k : ℝ) ^ 2 := by
  have hb := batch_valid hg (size q k) (size_pos q k)
  obtain ⟨hi, he⟩ := accelerated_expected_rate (by positivity : 0 < 2 * q.L) le_rfl hc
    (fun x => (hd x).hasGradientAt) hl hb q.x0 u hm k hk
  refine ⟨hi, he.trans ?_⟩
  have hn : (0 : ℝ) < size q k := Nat.cast_pos.mpr (size_pos q k)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsize : q.σ ^ 2 * (k : ℝ) ^ 3 ≤ (size q k : ℝ) * (q.L * q.R) ^ 2 := by
    apply (div_le_iff₀ (by positivity)).mp
    unfold size
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  rw [Real.sq_sqrt (by positivity)]
  have hx : 2 * (2*q.L) * ‖q.x0 - u‖ ^ 2 / ((k : ℝ) * (k+1 : ℝ)) ≤
      4*q.L*q.R^2 / (k : ℝ)^2 := by
    rw [show 2 * (2*q.L) = 4*q.L by ring]
    gcongr
    nlinarith
  have hy : (k : ℝ) * (q.σ ^ 2 / (size q k : ℝ)) / (2*q.L) ≤
      q.L*q.R^2 / (k : ℝ)^2 := by
    field_simp
    nlinarith only [hsize, show 0 ≤ (size q k : ℝ) * (q.L * q.R)^2 by positivity]
  exact (add_le_add hx hy).trans (by rw [← add_div]; apply le_of_eq; ring)

end

end LongTails.Proofs.ScheduleAdvice
