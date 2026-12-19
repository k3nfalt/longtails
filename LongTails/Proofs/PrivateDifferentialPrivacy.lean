import LongTails.TemplatePrivate

open MeasureTheory
open scoped ENNReal

namespace OracleTemplate

variable {Ω : Type} [MeasurableSpace Ω]

lemma dp_of_eq {ε δ : ℝ} (hε : 0 ≤ ε) {μ ν : Measure Ω}
    (h : μ = ν) : DP ε δ μ ν := by
  intro S hS
  rw [h]
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  calc ν S = 1 * ν S := (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.exp ε) * ν S := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp ε) * ν S + ENNReal.ofReal δ := le_self_add

lemma dp_zero_zero_eq (P P' : ProbabilityMeasure Ω)
    (h : DP 0 0 (P : Measure Ω) (P' : Measure Ω)) :
    (P : Measure Ω) = (P' : Measure Ω) := by
  apply Measure.ext
  intro S hS
  have hle : (P : Measure Ω) S ≤ (P' : Measure Ω) S := by
    simpa using h S hS
  have hle' : (P' : Measure Ω) S ≤ (P : Measure Ω) S := by
    have hc := h Sᶜ hS.compl
    have hc' : (P : Measure Ω) Sᶜ ≤ (P' : Measure Ω) Sᶜ := by
      simpa using hc
    rw [prob_compl_eq_one_sub hS, prob_compl_eq_one_sub hS] at hc'
    exact (ENNReal.sub_le_sub_iff_left (prob_le_one (μ := (P' : Measure Ω)))
      ENNReal.one_ne_top).mp hc'
  exact le_antisymm hle hle'

lemma dp_zero_zero_iff (P P' : ProbabilityMeasure Ω) :
    DP 0 0 (P : Measure Ω) (P' : Measure Ω) ↔ (P : Measure Ω) = (P' : Measure Ω) :=
  ⟨dp_zero_zero_eq P P', fun h => h ▸ dp_of_eq le_rfl rfl⟩

lemma dp_trivial {ε δ : ℝ} (hδ : 1 ≤ δ) (P P' : ProbabilityMeasure Ω) :
    DP ε δ (P : Measure Ω) (P' : Measure Ω) := by
  intro S _
  have h1 : (P : Measure Ω) S ≤ 1 := prob_le_one
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hδ
  exact h1.trans (h2.trans le_add_self)

lemma dp_reverse {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (P P' : ProbabilityMeasure Ω)
    (h : DP ε δ (P : Measure Ω) (P' : Measure Ω)) :
    DP ε (1 - Real.exp (-ε) + Real.exp (-ε) * δ) (P' : Measure Ω) (P : Measure Ω) := by
  have hαpos : 0 < Real.exp ε := Real.exp_pos ε
  have hα1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hepos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hαe : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add]
    simp
  have heαe : Real.exp (-ε) * Real.exp ε = 1 := by rw [mul_comm, hαe]
  have heα : Real.exp (-ε) ≤ Real.exp ε := by
    nlinarith [hepos, hα1, heαe]
  intro S hS
  have hPS : (P : Measure Ω) S ≤ 1 := prob_le_one
  have hPS' : (P' : Measure Ω) S ≤ 1 := prob_le_one
  have hPc : (P' : Measure Ω) Sᶜ ≤ 1 := prob_le_one
  have hfin : ENNReal.ofReal (Real.exp ε) * (P' : Measure Ω) Sᶜ + ENNReal.ofReal δ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top hPc), ENNReal.ofReal_ne_top⟩
  have hreal : ((P : Measure Ω) Sᶜ).toReal ≤
      Real.exp ε * ((P' : Measure Ω) Sᶜ).toReal + δ := by
    refine (ENNReal.toReal_mono hfin (h Sᶜ hS.compl)).trans_eq ?_
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top hPc)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hαpos.le, ENNReal.toReal_ofReal hδ]
  have hca : ((P : Measure Ω) Sᶜ).toReal = 1 - ((P : Measure Ω) S).toReal := by
    rw [prob_compl_eq_one_sub hS, ENNReal.toReal_sub_of_le hPS ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hca' : ((P' : Measure Ω) Sᶜ).toReal = 1 - ((P' : Measure Ω) S).toReal := by
    rw [prob_compl_eq_one_sub hS, ENNReal.toReal_sub_of_le hPS' ENNReal.one_ne_top,
      ENNReal.toReal_one]
  rw [hca, hca'] at hreal
  set a : ℝ := ((P : Measure Ω) S).toReal
  set b : ℝ := ((P' : Measure Ω) S).toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have ha1 : a ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hPS
  have hb1 : b ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hPS'
  have hmain : b ≤ Real.exp ε * a + (1 - Real.exp (-ε) + Real.exp (-ε) * δ) := by
    have hmul : Real.exp (-ε) * (1 - a) ≤ (1 - b) + Real.exp (-ε) * δ := by
      have h1 := mul_le_mul_of_nonneg_left hreal hepos.le
      calc Real.exp (-ε) * (1 - a) ≤
            Real.exp (-ε) * (Real.exp ε * (1 - b) + δ) := h1
        _ = (Real.exp (-ε) * Real.exp ε) * (1 - b) + Real.exp (-ε) * δ := by ring
        _ = (1 - b) + Real.exp (-ε) * δ := by rw [heαe]; ring
    have hea : Real.exp (-ε) * a ≤ Real.exp ε * a :=
      mul_le_mul_of_nonneg_right heα ha0
    linarith
  have hb_eq : (P' : Measure Ω) S = ENNReal.ofReal b := by
    rw [show (P' : Measure Ω) S = ENNReal.ofReal ((P' : Measure Ω) S).toReal from
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hPS')).symm]
  have ha_eq : ENNReal.ofReal a = (P : Measure Ω) S := by
    rw [show a = ((P : Measure Ω) S).toReal from rfl]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hPS)
  have hδ' : 0 ≤ 1 - Real.exp (-ε) + Real.exp (-ε) * δ := by
    have h1 := mul_nonneg hepos.le hδ
    nlinarith [hepos, heαe, hα1]
  calc (P' : Measure Ω) S
      = ENNReal.ofReal b := hb_eq
    _ ≤ ENNReal.ofReal (Real.exp ε * a + (1 - Real.exp (-ε) + Real.exp (-ε) * δ)) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal a +
          ENNReal.ofReal (1 - Real.exp (-ε) + Real.exp (-ε) * δ) := by
        rw [ENNReal.ofReal_add (mul_nonneg hαpos.le ha0) hδ', ENNReal.ofReal_mul hαpos.le]
    _ = ENNReal.ofReal (Real.exp ε) * (P : Measure Ω) S +
          ENNReal.ofReal (1 - Real.exp (-ε) + Real.exp (-ε) * δ) := by rw [ha_eq]

end OracleTemplate
