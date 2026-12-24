import LongTails.Proofs.SeparableLogisticSGDPingPongInstance
import LongTails.Proofs.AdaptiveIID
import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.TemplateLowerBound
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSGDLowerAssembly

open LongTails.Setups.SeparableLogisticLossSGD
open LongTails.Proofs.SeparableLogisticSGDSlowDrift
open LongTails.Proofs.SeparableLogisticSGDSlowDriftInstance
open LongTails.Proofs.SeparableLogisticSGDPingPongInstance
open LongTails.Proofs.SeparableLogisticSGDSampling

noncomputable def sampleOracle (p : Params) (D : Data p) : Oracle (Point p) (Point p) where
  Seed := fun _ => Fin p.n
  law := ⟨Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (Fin p.n)).toMeasure),
    inferInstance⟩
  answer := fun _ q seed => exampleGradient D seed q.2

lemma sampleOracle_iid (p : Params) (D : Data p) :
    LongTails.Setups.StochasticGeneralizedSmoothAndConvex.IID
      (fun k (ω : (j : ℕ) → (sampleOracle p D).Seed j) => ω k)
      (PMF.uniformOfFintype (Fin p.n)).toMeasure
      ((sampleOracle p D).law : Measure ((j : ℕ) → (sampleOracle p D).Seed j)) :=
  OracleTemplate.StochasticGeneralized.infinitePi_iid _

lemma sampleOracle_admissible (p : Params) (I : Instance p) :
    spec.admissible p I (sampleOracle p I.val) :=
  ⟨fun _ s => s, fun _ => measurable_id, sampleOracle_iid p I.val, fun _ _ _ => rfl⟩

lemma caseB_T {a k n ε κ L : ℝ} (ha : 0 ≤ a) (hn : 0 < n) (hε : 0 < ε) (hκ : 64 ≤ κ)
    (hL : 1 ≤ L) (hk : k < 4 * ε * n + 1)
    (hT : a < κ * min n (1 / (ε * L)) / 400) : a * (2 * k / n) < (κ - 2) / 16 / 2 := by
  have hκ0 : 0 < κ := by linarith
  have h1 : a * 400 < κ * n := by
    have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 400)).1 hT
    exact this.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hκ0.le)
  have h2 : a * 400 * ε < κ := by
    have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 400)).1 hT
    have h' : a * 400 < κ * (1 / (ε * L)) :=
      h.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ0.le)
    have hεL : 0 < ε * L := by positivity
    rw [mul_one_div, lt_div_iff₀ hεL] at h'
    nlinarith [mul_nonneg (mul_nonneg ha hε.le) (sub_nonneg.2 hL)]
  rw [show a * (2 * k / n) = 2 * a * k / n by ring, div_lt_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_left hk.le ha, mul_lt_mul_of_pos_right h2 hn]

lemma caseA_eps {u a n ε κ L : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hκ : 64 ≤ κ) (hL : 1 ≤ L) (huκ : u * κ * 31 < 128 * L)
    (hT : a < κ * min n (1 / (ε * L)) / 400) :
    ε < 1 / (4 * (1 + Real.exp 1 * u * a)) := by
  have hκ0 : 0 < κ := by linarith
  have hL0 : 0 < L := by linarith
  have h2 : a * 400 * (ε * L) < κ := by
    have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 400)).1 hT
    have h' : a * 400 < κ * (1 / (ε * L)) :=
      h.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ0.le)
    have hεL : 0 < ε * L := by positivity
    rwa [mul_one_div, lt_div_iff₀ hεL] at h'
  have h3 : u * κ * 31 * (a * 400 * (ε * L)) < 128 * L * κ :=
    mul_lt_mul'' huκ h2 (by positivity) (by positivity)
  have h4 : u * a * ε * 12400 < 128 := by
    have hκL : 0 < κ * L := by positivity
    have : u * a * ε * 12400 * (κ * L) < 128 * (κ * L) := by nlinarith
    exact lt_of_mul_lt_mul_right this hκL.le
  have he := Real.exp_one_lt_three
  have he0 := Real.exp_pos 1
  have huaε : 0 ≤ u * a * ε := by positivity
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

lemma drift_failure (p : Params) (hd : 2 ≤ (p.d : ℕ)) (hn : 2 ≤ (p.n : ℕ)) (hγ : 0 < p.γ)
    (hγR : p.γ ≤ p.R) {η : ℝ} (hη : 0 < η) (hηγ : η * p.γ ^ 2 ≤ 1) (T : ℕ)
    (hε : p.ε < 1 / (4 * (1 + Real.exp 1 * (η * p.γ ^ 2) * T))) :
    ∃ I : Instance p, p.ε < ∫ ω, loss I.val
      (execute (sampleOracle p I.val) (sgd p η) (fun _ => T) () ω)
      ∂((sampleOracle p I.val).law : Measure ((j : ℕ) → (sampleOracle p I.val).Seed j)) := by
  refine ⟨⟨drift p hd, drift_margin hγ.le hn, drift_radius hγR hγ.le hn⟩, ?_⟩
  have hO : ∀ history q seed, (sampleOracle p (drift p hd)).answer history q seed =
      exampleGradient (drift p hd)
        ((fun (_ : ℕ) (s : Fin p.n) => s) history.length seed) q.2 := fun _ _ _ => rfl
  have hpt := fun ξ => drift_execute_loss_ge (hd := hd) hn hγ hη.le hηγ
    (sampleOracle p (drift p hd)) (fun _ s => s) hO T ξ
  have hnorm : ∀ i, ‖signed (drift p hd) i‖ ≤ p.R := by
    intro i
    rw [drift_signed]
    have h := drift_norm_sq (hd := hd) hγR hγ.le i
    have : ‖(drift p hd).x i‖ ^ 2 ≤ p.R ^ 2 := by
      rw [h]; split_ifs <;> nlinarith
    nlinarith [norm_nonneg ((drift p hd).x i), hγ.le.trans hγR]
  have heq : (fun ω => execute (sampleOracle p (drift p hd)) (sgd p η) (fun _ => T) () ω) =
      fun ω => iterate η (signed (drift p hd)) (fun s => ω s) T := by
    funext ω
    exact LongTails.Proofs.SeparableLogisticSGDExecution.execute_sgd_eq_iterate p _ η
      (sampleOracle p (drift p hd)) (fun _ s => s) hO T ω
  have hint := integrable_loss_iterate (drift p hd) hη.le hnorm
    ((sampleOracle p (drift p hd)).law : Measure ((j : ℕ) → (sampleOracle p (drift p hd)).Seed j))
    (fun s ω => ω s) (fun s => measurable_pi_apply s) T
  have hint' : Integrable (fun ω => loss (drift p hd)
      (execute (sampleOracle p (drift p hd)) (sgd p η) (fun _ => T) () ω))
      ((sampleOracle p (drift p hd)).law :
        Measure ((j : ℕ) → (sampleOracle p (drift p hd)).Seed j)) := by
    have := congrFun heq
    simp only [this]
    exact hint
  calc p.ε < 1 / (4 * (1 + Real.exp 1 * (η * p.γ ^ 2) * T)) := hε
    _ = ∫ _ω, 1 / (4 * (1 + Real.exp 1 * (η * p.γ ^ 2) * T))
        ∂((sampleOracle p (drift p hd)).law :
          Measure ((j : ℕ) → (sampleOracle p (drift p hd)).Seed j)) := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ _ := integral_mono (integrable_const _) hint' hpt

lemma pingpong_failure (p : Params) (hd : 3 ≤ (p.d : ℕ)) (hγ : 0 < p.γ) (hR0 : 0 ≤ p.R)
    (hR : 2 * p.γ ^ 2 < p.R ^ 2) (k : ℕ) (hk : 0 < k) (hkn : 2 * k < (p.n : ℕ)) {η c : ℝ}
    (hη : 0 < η) (hε : 0 < p.ε) (hc : 0 < c) (hkε : 2 * p.ε * p.n ≤ k * Real.log 2)
    (h1 : 2 * p.γ ^ 2 * η * c ≤ (p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 4)
    (h2 : c * (2 * ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2) *
      Real.exp (-((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 2))) ≤ (p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 4)
    (T : ℕ) (hT : T * ((2 * k : ℕ) / (p.n : ℝ)) < c / 2) :
    ∃ I : Instance p, p.ε < ∫ ω, loss I.val
      (execute (sampleOracle p I.val) (sgd p η) (fun _ => T) () ω)
      ∂((sampleOracle p I.val).law : Measure ((j : ℕ) → (sampleOracle p I.val).Seed j)) :=
  ⟨⟨pingpong p hd k, pp_margin hγ.le hR.le hk hkn, pp_radius hR0 hR.le hk⟩,
    pingpong_execute_gt (hd := hd) hγ hR0 hR hkn hη hε hc hkε h1 h2
      (sampleOracle p (pingpong p hd k)) (fun _ s => s) (sampleOracle_iid p _)
      (fun _ _ _ => rfl) T hT⟩

lemma exists_failure (p : Params) (hv : spec.valid p) {η : ℝ} (hη : 0 < η) (T : ℕ)
    (hT : (T : ℝ) < (p.R / p.γ) ^ 2 *
      min (p.n : ℝ) (1 / (p.ε * Real.log ((p.R / p.γ) ^ 2))) / 400) :
    ∃ I : Instance p, p.ε < ∫ ω, loss I.val
      (execute (sampleOracle p I.val) (sgd p η) (fun _ => T) () ω)
      ∂((sampleOracle p I.val).law : Measure ((j : ℕ) → (sampleOracle p I.val).Seed j)) := by
  obtain ⟨hn, hd, hκ, hε, hε1, hγ, hγR⟩ := hv
  have hR0 : 0 < p.R := hγ.trans_le hγR
  have hγ2 : 0 < p.γ ^ 2 := by positivity
  have hRκ : p.R ^ 2 = (p.R / p.γ) ^ 2 * p.γ ^ 2 := by rw [div_pow]; field_simp
  generalize (p.R / p.γ) ^ 2 = κ at hκ hT hRκ
  have hκγ : 64 * p.γ ^ 2 ≤ κ * p.γ ^ 2 := mul_le_mul_of_nonneg_right hκ hγ2.le
  have hα : 0 < p.R ^ 2 - 2 * p.γ ^ 2 := by nlinarith
  have hL : 1 ≤ Real.log κ := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_three]
  have hnR : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  have hn5 : (5 : ℝ) ≤ p.n := by exact_mod_cast hn
  by_cases hcase : (p.R ^ 2 - 2 * p.γ ^ 2) / (2 * p.γ ^ 2) ≤
      Real.exp ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 2)
  · have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    have hlog2pos : 0 < Real.log 2 := by linarith
    have hq0 : 0 < 2 * p.ε * p.n / Real.log 2 := by positivity
    have hk : 0 < ⌈2 * p.ε * p.n / Real.log 2⌉₊ := Nat.ceil_pos.2 hq0
    have hkR : (⌈2 * p.ε * p.n / Real.log 2⌉₊ : ℝ) < 2 * p.ε * p.n / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one hq0.le
    have hq : 2 * p.ε * p.n / Real.log 2 ≤ 4 * p.ε * p.n := by
      rw [div_le_iff₀ hlog2pos]; nlinarith [mul_pos hε hnR]
    have hkn : 2 * ⌈2 * p.ε * p.n / Real.log 2⌉₊ < (p.n : ℕ) := by
      have : (2 * ⌈2 * p.ε * p.n / Real.log 2⌉₊ : ℝ) < p.n := by nlinarith
      exact_mod_cast this
    refine pingpong_failure p hd hγ hR0.le (by linarith) _ hk hkn hη hε
      (c := (p.R ^ 2 - 2 * p.γ ^ 2) / (16 * p.γ ^ 2)) (by positivity) ?_ ?_ ?_ T ?_
    · have := Nat.le_ceil (2 * p.ε * p.n / Real.log 2)
      rwa [div_le_iff₀ hlog2pos] at this
    · have : 2 * p.γ ^ 2 * η * ((p.R ^ 2 - 2 * p.γ ^ 2) / (16 * p.γ ^ 2)) =
          (p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 4 := by field_simp; ring
      exact this.le
    · rw [Real.exp_neg]
      have hE : 0 < Real.exp ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 2) := Real.exp_pos _
      have hc8 : (p.R ^ 2 - 2 * p.γ ^ 2) / (16 * p.γ ^ 2) ≤
          Real.exp ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 2) / 8 := by
        have : (p.R ^ 2 - 2 * p.γ ^ 2) / (16 * p.γ ^ 2) =
            (p.R ^ 2 - 2 * p.γ ^ 2) / (2 * p.γ ^ 2) / 8 := by field_simp; ring
        rw [this]; linarith
      have hcE : (p.R ^ 2 - 2 * p.γ ^ 2) / (16 * p.γ ^ 2) *
          (Real.exp ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 2))⁻¹ ≤ 1 / 8 := by
        rw [mul_inv_le_iff₀ hE]; linarith
      have hαη : 0 < (p.R ^ 2 - 2 * p.γ ^ 2) * η := by positivity
      calc (p.R ^ 2 - 2 * p.γ ^ 2) / (16 * p.γ ^ 2) * (2 * ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2) *
            (Real.exp ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 2))⁻¹)
          = (p.R ^ 2 - 2 * p.γ ^ 2) * η * ((p.R ^ 2 - 2 * p.γ ^ 2) / (16 * p.γ ^ 2) *
            (Real.exp ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 2))⁻¹) := by ring
        _ ≤ (p.R ^ 2 - 2 * p.γ ^ 2) * η * (1 / 8) := mul_le_mul_of_nonneg_left hcE hαη.le
        _ = (p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 4 := by ring
    · have hc : (p.R ^ 2 - 2 * p.γ ^ 2) / (16 * p.γ ^ 2) = (κ - 2) / 16 := by
        rw [hRκ]; field_simp
      rw [hc]
      push_cast
      exact caseB_T (Nat.cast_nonneg T) hnR hε hκ hL (by linarith) hT
  · push Not at hcase
    have hy : 0 < (p.R ^ 2 - 2 * p.γ ^ 2) / (2 * p.γ ^ 2) := by positivity
    have hlt := (Real.lt_log_iff_exp_lt hy).2 hcase
    have hyκ : (p.R ^ 2 - 2 * p.γ ^ 2) / (2 * p.γ ^ 2) ≤ κ := by
      rw [div_le_iff₀ (by positivity), hRκ]; nlinarith
    have hlogκ := Real.log_le_log hy hyκ
    have hlogy : Real.log ((p.R ^ 2 - 2 * p.γ ^ 2) / (2 * p.γ ^ 2)) ≤
        (p.R ^ 2 - 2 * p.γ ^ 2) / (2 * p.γ ^ 2) / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (half_pos hy)
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 : Real.log ((p.R ^ 2 - 2 * p.γ ^ 2) / (2 * p.γ ^ 2)) =
          Real.log ((p.R ^ 2 - 2 * p.γ ^ 2) / (2 * p.γ ^ 2) / 2) + Real.log 2 := by
        rw [← Real.log_mul (half_pos hy).ne' (by norm_num)]; congr 1; ring
      linarith
    have hηγ : η * p.γ ^ 2 ≤ 1 := by
      have h : (p.R ^ 2 - 2 * p.γ ^ 2) * η < (p.R ^ 2 - 2 * p.γ ^ 2) / p.γ ^ 2 := by
        have h2y : (p.R ^ 2 - 2 * p.γ ^ 2) / p.γ ^ 2 =
            2 * ((p.R ^ 2 - 2 * p.γ ^ 2) / (2 * p.γ ^ 2)) := by field_simp
        rw [h2y]; linarith
      rw [lt_div_iff₀ hγ2] at h
      by_contra hc
      push Not at hc
      nlinarith
    have huκ : η * p.γ ^ 2 * κ * 31 < 128 * Real.log κ := by
      have h : (p.R ^ 2 - 2 * p.γ ^ 2) * η < 4 * Real.log κ := by linarith
      have h31 : 31 * (κ * p.γ ^ 2) ≤ 32 * (p.R ^ 2 - 2 * p.γ ^ 2) := by rw [hRκ]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h31 hη.le]
    exact drift_failure p (by omega) (by omega) hγ hγR hη hηγ T
      (caseA_eps (by positivity) (Nat.cast_nonneg T) hε hε1 hκ hL huκ hT)

lemma failure (p : Params) (hv : spec.valid p) (A : Algorithm (Point p) (Point p) (Point p))
    (hA : spec.allowedAlgorithm p A) (T : ℕ)
    (hT : (T : ℝ) < (p.R / p.γ) ^ 2 *
      min (p.n : ℝ) (1 / (p.ε * Real.log ((p.R / p.γ) ^ 2))) / 400) :
    ∃ (I : Instance p) (oracle : Oracle (Point p) (Point p)),
      spec.admissible p I oracle ∧
        ¬ spec.successful p I
          (fun seed : A.Seed × ((k : ℕ) → oracle.Seed k) =>
            execute oracle A (fun _ => T) seed.1 seed.2)
          ⟨(A.law : Measure _).prod (oracle.law : Measure _), inferInstance⟩ := by
  obtain ⟨η, hη, rfl⟩ := hA
  obtain ⟨I, hI⟩ := exists_failure p hv hη T hT
  refine ⟨I, sampleOracle p I.val, sampleOracle_admissible p I, ?_⟩
  intro hs
  have key := integral_fun_snd
    (μ := ((sgd p η).law : Measure (sgd p η).Seed))
    (ν := ((sampleOracle p I.val).law : Measure ((k : ℕ) → (sampleOracle p I.val).Seed k)))
    (fun ω => loss I.val (execute (sampleOracle p I.val) (sgd p η) (fun _ => T) () ω))
  rw [probReal_univ, one_smul] at key
  exact absurd (key.symm.trans_le hs.2) (not_le.2 hI)

end LongTails.Proofs.SeparableLogisticSGDLowerAssembly
