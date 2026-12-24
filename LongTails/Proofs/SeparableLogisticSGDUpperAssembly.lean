import LongTails.Algorithms.SeparableLogisticSGD
import LongTails.Proofs.SeparableLogisticSGDExpectation
import LongTails.Proofs.SeparableLogisticSGDSampling
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSGDUpperAssembly

open LongTails.Setups.SeparableLogisticLossSGD
open LongTails.Algorithms.SeparableLogisticSGD
open LongTails.Proofs.SeparableLogisticSGDSlowDrift
open LongTails.Proofs.SeparableLogisticSGDLastIterate
open LongTails.Proofs.SeparableLogisticSGDExpectation
open LongTails.Proofs.SeparableLogisticSGDSampling

lemma horizon_ge {B T : ℝ} (hB : 1 ≤ B) (hT : B * (1 + Real.log B) ≤ T) :
    B / 2 * (1 + Real.log T) ≤ T := by
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hM : 0 < 1 + Real.log B := by linarith
  have hT0 : 0 < B * (1 + Real.log B) := by positivity
  have hTpos : 0 < T := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hTpos hT0)
  rw [Real.log_div hTpos.ne' hT0.ne', Real.log_mul hB0.ne' hM.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos hM
  have h3 : B * (T / (B * (1 + Real.log B)) - 1) ≤ T - B * (1 + Real.log B) := by
    rw [show T / (B * (1 + Real.log B)) - 1 = (T - B * (1 + Real.log B)) / (B * (1 + Real.log B)) by
      field_simp, mul_div_assoc', div_le_iff₀ hT0]
    nlinarith [mul_nonneg (sub_nonneg.2 hT) (mul_nonneg hB0.le hlogB)]
  have e1 := mul_le_mul_of_nonneg_left h1 hB0.le
  have e2 : B * Real.log (1 + Real.log B) ≤ B * Real.log B :=
    mul_le_mul_of_nonneg_left (by linarith) hB0.le
  nlinarith

lemma exp_half_le_two {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (-(1 / 2 : ℝ))]
  exact (Real.exp_le_exp.2 hx).trans h3

lemma tuned_bound {a L R γ ρ ε T hm : ℝ} (hR : 0 < R) (hγ : 0 < γ) (hε : 0 < ε) (hT1 : 1 ≤ T)
    (hh : hm ≤ 1 + Real.log T) (hL0 : 0 ≤ L) (hL : L ≤ ε / 8)
    (ha : a ≤ Real.exp (1 / (R ^ 2 * (1 + Real.log T)) * R ^ 2 / 2 * hm) *
      ((4 * ρ ^ 2 / γ ^ 2 + 2 * (1 / (R ^ 2 * (1 + Real.log T))) * (T + 1) * L) /
        ((2 * (1 / (R ^ 2 * (1 + Real.log T))) - (1 / (R ^ 2 * (1 + Real.log T))) ^ 2 * R ^ 2) *
          (T + 1))))
    (hTB : 16 * (R / γ) ^ 2 * ρ ^ 2 / ε * (1 + Real.log T) ≤ T) : a ≤ ε := by
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  generalize hΛ : 1 + Real.log T = Λ at *
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hT0 : 0 < T + 1 := by linarith
  generalize hη : 1 / (R ^ 2 * Λ) = η at *
  have hηpos : 0 < η := by rw [← hη]; positivity
  have hηR : η * R ^ 2 = 1 / Λ := by rw [← hη]; field_simp
  have harg : η * R ^ 2 / 2 * hm ≤ 1 / 2 := by
    rw [hηR]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div,
      div_le_iff₀ hΛ0]
    linarith
  have hE := exp_half_le_two harg
  have hE0 := Real.exp_pos (η * R ^ 2 / 2 * hm)
  have hden : η * (T + 1) ≤ (2 * η - η ^ 2 * R ^ 2) * (T + 1) := by
    have : η ^ 2 * R ^ 2 ≤ η := by
      have h1 : η ^ 2 * R ^ 2 = η * (η * R ^ 2) := by ring
      rw [h1, hηR]
      have : 1 / Λ ≤ 1 := by rw [div_le_one hΛ0]; exact hΛ1
      nlinarith
    nlinarith
  have hηT : 0 < η * (T + 1) := by positivity
  have hN : 0 ≤ 4 * ρ ^ 2 / γ ^ 2 + 2 * η * (T + 1) * L := by positivity
  have hfrac : (4 * ρ ^ 2 / γ ^ 2 + 2 * η * (T + 1) * L) / ((2 * η - η ^ 2 * R ^ 2) * (T + 1)) ≤
      (4 * ρ ^ 2 / γ ^ 2 + 2 * η * (T + 1) * L) / (η * (T + 1)) :=
    div_le_div_of_nonneg_left hN hηT hden
  have hfrac0 : 0 ≤ (4 * ρ ^ 2 / γ ^ 2 + 2 * η * (T + 1) * L) /
      ((2 * η - η ^ 2 * R ^ 2) * (T + 1)) := div_nonneg hN (hηT.le.trans hden)
  have hval : (4 * ρ ^ 2 / γ ^ 2 + 2 * η * (T + 1) * L) / (η * (T + 1)) =
      4 * (ρ ^ 2 * R ^ 2 * Λ / γ ^ 2) / (T + 1) + 2 * L := by
    rw [← hη]; field_simp
  have hX : 16 * (ρ ^ 2 * R ^ 2 * Λ / γ ^ 2) ≤ ε * T := by
    have : 16 * (R / γ) ^ 2 * ρ ^ 2 / ε * Λ = 16 * (ρ ^ 2 * R ^ 2 * Λ / γ ^ 2) / ε := by
      rw [div_pow]; field_simp
    rw [this, div_le_iff₀ hε] at hTB
    linarith
  have hX2 : 4 * (ρ ^ 2 * R ^ 2 * Λ / γ ^ 2) / (T + 1) ≤ ε / 4 := by
    rw [div_le_iff₀ hT0]; nlinarith
  calc a ≤ Real.exp (η * R ^ 2 / 2 * hm) * ((4 * ρ ^ 2 / γ ^ 2 + 2 * η * (T + 1) * L) /
        ((2 * η - η ^ 2 * R ^ 2) * (T + 1))) := ha
    _ ≤ 2 * ((4 * ρ ^ 2 / γ ^ 2 + 2 * η * (T + 1) * L) / (η * (T + 1))) :=
        mul_le_mul hE hfrac hfrac0 (by norm_num)
    _ = 2 * (4 * (ρ ^ 2 * R ^ 2 * Λ / γ ^ 2) / (T + 1) + 2 * L) := by rw [hval]
    _ ≤ ε := by linarith

lemma exists_separator' {p : Params} (I : Instance p) (hγ : 0 < p.γ) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, p.γ / 2 ≤ ⟪u, signed I.val i⟫ := by
  let e : Point p := EuclideanSpace.single (⟨0, p.d.pos⟩ : Fin p.d) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e, he⟩⟩
  have hm : p.γ / 2 < margin I.val := by rw [I.property.1]; linarith
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup hm
  refine ⟨u.val, u.property, fun i => hu.le.trans ?_⟩
  exact ciInf_le (Finite.bddBelow_range (fun j => ⟪u.val, signed I.val j⟫)) i

lemma norm_signed_le' {p : Params} (I : Instance p) (i : Fin p.n) :
    ‖signed I.val i‖ ≤ p.R := by
  have h : ‖I.val.x i‖ ≤ radius I.val :=
    le_ciSup (Finite.bddAbove_range (fun j => ‖I.val.x j‖)) i
  rw [I.property.2] at h
  unfold signed
  split <;> simpa using h

lemma loss_eq_avgLoss {p : Params} (D : Data p) (w : Point p) :
    loss D w = avgLoss (signed D) w := rfl

lemma comparator_loss {p : Params} (D : Data p) (u0 : Point p) {ρ : ℝ} (hγ : 0 < p.γ)
    (hρ : 0 ≤ ρ) (hu : ∀ i, p.γ / 2 ≤ ⟪u0, signed D i⟫) :
    avgLoss (signed D) ((2 * ρ / p.γ) • u0) ≤ Real.exp (-ρ) := by
  unfold avgLoss
  have hn : (0 : ℝ) < ((p.n : ℕ) : ℝ) := by exact_mod_cast p.n.pos
  rw [div_le_iff₀ hn]
  calc ∑ i, Real.log (1 + Real.exp (-⟪(2 * ρ / p.γ) • u0, signed D i⟫))
      ≤ ∑ _i : Fin p.n, Real.exp (-ρ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hm : ρ ≤ ⟪(2 * ρ / p.γ) • u0, signed D i⟫ := by
          rw [real_inner_smul_left]
          have h1 : (2 * ρ / p.γ) * (p.γ / 2) ≤ (2 * ρ / p.γ) * ⟪u0, signed D i⟫ :=
            mul_le_mul_of_nonneg_left (hu i) (by positivity)
          have h2 : (2 * ρ / p.γ) * (p.γ / 2) = ρ := by field_simp
          linarith
        have hpos : 0 < 1 + Real.exp (-⟪(2 * ρ / p.γ) • u0, signed D i⟫) := by positivity
        have h3 := Real.log_le_sub_one_of_pos hpos
        have h4 : Real.exp (-⟪(2 * ρ / p.γ) • u0, signed D i⟫) ≤ Real.exp (-ρ) :=
          Real.exp_le_exp.2 (by linarith)
        linarith
    _ = Real.exp (-ρ) * ((p.n : ℕ) : ℝ) := by simp [mul_comm]

lemma stepSize_pos (p : Params) (hv : spec.valid p) : 0 < stepSize p := by
  obtain ⟨-, -, -, -, -, hγ, hγR⟩ := hv
  have hR : 0 < p.R := hγ.trans_le hγR
  have := Real.log_natCast_nonneg (horizon p)
  unfold stepSize
  positivity

lemma success (p : Params) (hv : spec.valid p) (I : Instance p)
    (oracle : Oracle (Point p) (Point p)) (hadm : spec.admissible p I oracle) :
    spec.successful p I
      (fun seed : (lastIterate p).Seed × ((k : ℕ) → oracle.Seed k) =>
        execute oracle (lastIterate p) (fun _ => horizon p) seed.1 seed.2)
      ⟨((lastIterate p).law : Measure _).prod (oracle.law : Measure _), inferInstance⟩ := by
  obtain ⟨hn, hd, hκ, hε, hε1, hγ, hγR⟩ := hv
  obtain ⟨index, hidx, hiid, hO⟩ := hadm
  have hR : 0 < p.R := hγ.trans_le hγR
  have hρ1 : 1 ≤ Real.log (8 / p.ε) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h4 : Real.exp 1 ≤ 4 := by
      have := exp_half_le_two (le_refl (1 / 2 : ℝ))
      have h2 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have : (4 : ℝ) ≤ 8 / p.ε := by rw [le_div_iff₀ hε]; linarith
    linarith
  have hB1 : 1 ≤ 32 * (p.R / p.γ) ^ 2 * Real.log (8 / p.ε) ^ 2 / p.ε := by
    rw [le_div_iff₀ hε]
    have : 1 ≤ Real.log (8 / p.ε) ^ 2 := by nlinarith
    nlinarith
  have hTceil : 32 * (p.R / p.γ) ^ 2 * Real.log (8 / p.ε) ^ 2 / p.ε *
      (1 + Real.log (32 * (p.R / p.γ) ^ 2 * Real.log (8 / p.ε) ^ 2 / p.ε)) ≤ (horizon p : ℝ) :=
    Nat.le_ceil _
  have hT1 : (1 : ℝ) ≤ (horizon p : ℝ) := by
    have := Real.log_nonneg hB1
    nlinarith
  have hTB := horizon_ge hB1 hTceil
  have hTB' : 16 * (p.R / p.γ) ^ 2 * Real.log (8 / p.ε) ^ 2 / p.ε *
      (1 + Real.log (horizon p : ℝ)) ≤ (horizon p : ℝ) := by
    have : 32 * (p.R / p.γ) ^ 2 * Real.log (8 / p.ε) ^ 2 / p.ε / 2 =
        16 * (p.R / p.γ) ^ 2 * Real.log (8 / p.ε) ^ 2 / p.ε := by ring
    rw [← this]; exact hTB
  obtain ⟨u0, hu0, hsep⟩ := exists_separator' I hγ
  have hnorm : ‖(2 * Real.log (8 / p.ε) / p.γ) • u0‖ ^ 2 =
      4 * Real.log (8 / p.ε) ^ 2 / p.γ ^ 2 := by
    rw [norm_smul, hu0, mul_one, Real.norm_eq_abs, sq_abs]; field_simp; ring
  have hL := comparator_loss I.val u0 hγ (by linarith : (0 : ℝ) ≤ Real.log (8 / p.ε)) hsep
  have hexp : Real.exp (-Real.log (8 / p.ε)) = p.ε / 8 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hlogT : 0 ≤ Real.log (horizon p : ℝ) := Real.log_nonneg hT1
  have hηpos : 0 < 1 / (p.R ^ 2 * (1 + Real.log (horizon p : ℝ))) := by positivity
  have hηR : 1 / (p.R ^ 2 * (1 + Real.log (horizon p : ℝ))) * p.R ^ 2 < 2 := by
    have h1 : 1 / (p.R ^ 2 * (1 + Real.log (horizon p : ℝ))) * p.R ^ 2 =
        1 / (1 + Real.log (horizon p : ℝ)) := by field_simp
    have h2 : 1 / (1 + Real.log (horizon p : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have hbound := last_iterate_bound
    (P := (oracle.law : Measure ((k : ℕ) → oracle.Seed k)))
    (η := 1 / (p.R ^ 2 * (1 + Real.log (horizon p : ℝ)))) (z := signed I.val) hηpos hηR
    (norm_signed_le' I) (fun s ω => index s (ω s)) hiid.measurable hiid.independent
    hiid.marginal ((2 * Real.log (8 / p.ε) / p.γ) • u0) (horizon p)
  rw [hnorm] at hbound
  have hfinal := tuned_bound hR hγ hε hT1 (harm_le (horizon p) (by exact_mod_cast hT1))
    (avgLoss_nonneg _ _) (hL.trans hexp.le) hbound hTB'
  have key := integral_fun_snd
    (μ := ((lastIterate p).law : Measure (lastIterate p).Seed))
    (ν := (oracle.law : Measure ((k : ℕ) → oracle.Seed k)))
    (fun ω => loss I.val (execute oracle (lastIterate p) (fun _ => horizon p) () ω))
  rw [probReal_univ, one_smul] at key
  have heq : (fun ω => loss I.val (execute oracle (lastIterate p) (fun _ => horizon p) () ω)) =
      fun ω => avgLoss (signed I.val) (iterate (1 / (p.R ^ 2 * (1 + Real.log (horizon p : ℝ))))
        (signed I.val) (fun s => index s (ω s)) (horizon p)) := by
    funext ω
    rw [loss_eq_avgLoss]
    congr 1
    exact LongTails.Proofs.SeparableLogisticSGDExecution.execute_sgd_eq_iterate p I.val
      (stepSize p) oracle index hO (horizon p) ω
  have hexec : ∀ ω, execute oracle (lastIterate p) (fun _ => horizon p) () ω =
      iterate (1 / (p.R ^ 2 * (1 + Real.log (horizon p : ℝ)))) (signed I.val)
        (fun s => index s (ω s)) (horizon p) := fun ω =>
    LongTails.Proofs.SeparableLogisticSGDExecution.execute_sgd_eq_iterate p I.val
      (stepSize p) oracle index hO (horizon p) ω
  have hint0 := integrable_loss_iterate I.val hηpos.le (norm_signed_le' I)
    (oracle.law : Measure ((k : ℕ) → oracle.Seed k))
    (fun s ω => index s (ω s)) hiid.measurable (horizon p)
  have hint : Integrable
      (fun ω => loss I.val (execute oracle (lastIterate p) (fun _ => horizon p) () ω))
      (oracle.law : Measure ((k : ℕ) → oracle.Seed k)) := by
    simp only [hexec]
    exact hint0
  have hprod : Integrable
      (fun seed : (lastIterate p).Seed × ((k : ℕ) → oracle.Seed k) =>
        loss I.val (execute oracle (lastIterate p) (fun _ => horizon p) seed.1 seed.2))
      (((lastIterate p).law : Measure (lastIterate p).Seed).prod
        (oracle.law : Measure ((k : ℕ) → oracle.Seed k))) :=
    hint.comp_snd ((lastIterate p).law : Measure (lastIterate p).Seed)
  rw [heq] at key
  exact ⟨hprod, key.le.trans hfinal⟩

end LongTails.Proofs.SeparableLogisticSGDUpperAssembly
