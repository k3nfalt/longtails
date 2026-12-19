import LongTails.Setups.DelayedStochasticConvex
import LongTails.Proofs.DelayedStochasticConvex

open MeasureTheory

namespace OracleTemplate.DelayedStochasticConvex

open LongTails.Setups.DelayedStochasticConvex
open OracleTemplate.StochasticGradient

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun q _ =>
  (q.τ + 1) * max 1 ⌈4 * (q.L * q.R ^ 2 / q.ε + q.σ ^ 2 * q.R ^ 2 / q.ε ^ 2)⌉₊

lemma budget_zero_delay (q : Params) (hτ : q.τ = 0) (hε : 0 < q.ε) :
    budget q 0 =
      max 1 ⌈4 * q.L * q.R ^ 2 / q.ε + 4 * q.σ ^ 2 * q.R ^ 2 / q.ε ^ 2⌉₊ := by
  dsimp only [budget]
  rw [hτ]
  simp only [Nat.zero_add, Nat.one_mul]
  congr 2
  field_simp

theorem result : Convergence LongTails.Setups.DelayedStochasticConvex.spec budget := by
  apply convergence_of_public_budget (S := spec) (fun p => (p.τ + 1) *
    max 1 ⌈4 * (p.L * p.R ^ 2 / p.ε + p.σ ^ 2 * p.R ^ 2 / p.ε ^ 2)⌉₊)
  refine ⟨fun q => waitingSgd (1 / (2 * q.L + 2 * q.σ ^ 2 / q.ε)) q.x0 q.τ, ?_,
    fun _ _ => trivial⟩
  intro q hp f O h
  rcases hp with ⟨hL, hR, hσ, hε⟩
  rcases h with ⟨k, g, p, hkτ, rfl, hc, hg, hlip, ⟨xstar, hm, hdist⟩, ho⟩
  let η := 1 / (2 * q.L + 2 * q.σ ^ 2 / q.ε)
  let K := max 1 ⌈4 * (q.L * q.R ^ 2 / q.ε + q.σ ^ 2 * q.R ^ 2 / q.ε ^ 2)⌉₊
  let W := q.τ + 1
  let P := Measure.infinitePi (fun _ : ℕ => (p : Measure q.Ω))
  let select := fun ξ : ℕ → q.Ω => fun j : Fin K => ξ (j * W + q.τ)
  let out := fun ζ : Fin K → q.Ω => (K : ℝ)⁻¹ • (run g η K q.x0 ζ).2
  have hden : 0 < 2 * q.L + 2 * q.σ ^ 2 / q.ε := by positivity
  have hη : 0 < η := one_div_pos.mpr hden
  have hηeq : η * (2 * q.L + 2 * q.σ ^ 2 / q.ε) = 1 := by
    dsimp [η]
    field_simp
  have hηL : η * q.L ≤ 1 / 2 := by
    have := mul_nonneg hη.le (show 0 ≤ 2 * q.σ ^ 2 / q.ε by positivity)
    nlinarith [hηeq]
  have hnoise : η * q.σ ^ 2 ≤ q.ε / 2 := by
    have heq : η * (2 * q.L * q.ε + 2 * q.σ ^ 2) = q.ε := by
      calc
        _ = (η * (2 * q.L + 2 * q.σ ^ 2 / q.ε)) * q.ε := by field_simp
        _ = q.ε := by rw [hηeq, one_mul]
    nlinarith [mul_pos (mul_pos hη hL) hε]
  have hK : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hceil : 2 * q.R ^ 2 / (η * q.ε) ≤ (K : ℝ) := by
    have heq : 2 * q.R ^ 2 / (η * q.ε) =
        4 * (q.L * q.R ^ 2 / q.ε + q.σ ^ 2 * q.R ^ 2 / q.ε ^ 2) := by
      dsimp [η]
      field_simp
      ring
    rw [heq]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have haccuracy : ‖q.x0 - xstar‖ ^ 2 / (η * K) + η * q.σ ^ 2 ≤ q.ε := by
    have hR2 : ‖q.x0 - xstar‖ ^ 2 ≤ q.R ^ 2 := by nlinarith [norm_nonneg (q.x0 - xstar)]
    have hh := (div_le_iff₀ (mul_pos hη hε)).mp hceil
    have hinit : ‖q.x0 - xstar‖ ^ 2 / (η * K) ≤ q.ε / 2 := by
      apply (div_le_iff₀ (mul_pos hη hKr)).mpr
      nlinarith
    linarith
  have ha := expected_average hL hη hηL hc hg hlip hm ho K hK q.x0
  have hout : Measurable out :=
    (((measurable_run ho.measurable η K).comp
      (measurable_const.prodMk measurable_id : Measurable (fun ζ : Fin K → q.Ω => (q.x0, ζ)))).snd).const_smul _
  have hf : Measurable f := (continuous_iff_continuousAt.mpr
    (fun x => (hg x).continuousAt)).measurable
  have hsel := selected_measurePreserving (p : Measure q.Ω) q.τ K
  have houtsel : Measurable (fun ξ : ℕ → q.Ω => out (select ξ)) := hout.comp hsel.measurable
  have hi : Integrable (fun ξ : ℕ → q.Ω => f (out (select ξ)) - f xstar) P :=
    hsel.integrable_comp_of_integrable ha.1
  have he : (∫ ξ : ℕ → q.Ω, f (out (select ξ)) - f xstar ∂P) ≤ q.ε := by
    have hmout : Measurable (fun ζ : Fin K → q.Ω => f (out ζ) - f xstar) :=
      (hf.comp hout).sub_const _
    rw [← integral_map hsel.measurable.aemeasurable hmout.aestronglyMeasurable, hsel.map_eq]
    exact ha.2.trans haccuracy
  let result := fun seed : Unit × (ℕ → q.Ω) =>
    execute (delayedOracle p g q.x0 k) (waitingSgd η q.x0 q.τ) (fun _ => W * K) seed.1 seed.2
  dsimp only [spec]
  change Measurable result ∧ ∃ xstar, IsMinOn f Set.univ xstar ∧
    Integrable (fun seed => f (result seed) - f xstar) ((Measure.dirac ()).prod P) ∧
    (∫ seed, f (result seed) - f xstar ∂(Measure.dirac ()).prod P) ≤ q.ε
  have hexec : result = fun seed => out (select seed.2) := by
    funext seed
    exact execute_waitingSgd (p := p) (oracle := g) (x0 := q.x0) (k := k) (τ := q.τ)
      (η := η) hkτ K hK () seed.2
  rw [hexec]
  refine ⟨houtsel.comp measurable_snd, xstar, hm, ?_, ?_⟩
  · exact (measurePreserving_snd (μ := Measure.dirac ()) (ν := P)).integrable_comp_of_integrable hi
  · change (∫ seed : Unit × (ℕ → q.Ω), f (out (select seed.2)) - f xstar
      ∂(Measure.dirac ()).prod P) ≤ q.ε
    rw [integral_fun_snd (fun ξ : ℕ → q.Ω => f (out (select ξ)) - f xstar)]
    simpa using he

end OracleTemplate.DelayedStochasticConvex
