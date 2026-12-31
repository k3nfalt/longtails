import Mathlib.Analysis.MeanInequalitiesPow
import LongTails.Setups.PowerMarginConvex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Real LongTails.Setups.PowerMarginConvex

namespace LongTails.Proofs.PowerMarginLink

variable {p : Params} {ψ : ℝ → ℝ}

lemma chord {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h : b ≤ a) :
    arcsin ((a - b) / 2) ≤ (arcsin a - arcsin b) / 2 := by
  have h₁ := monotone_arcsin h
  have hl : -(π / 2) ≤ (arcsin a - arcsin b) / 2 := by linarith [pi_pos]
  have hu : (arcsin a - arcsin b) / 2 ≤ π / 2 := by
    linarith [arcsin_le_pi_div_two a, neg_pi_div_two_le_arcsin b]
  have hs := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (arcsin a - arcsin b) / 2 by linarith) (by linarith [pi_pos])
  have he := sin_sub_sin (arcsin a) (arcsin b)
  rw [sin_arcsin (abs_le.mp ha).1 (abs_le.mp ha).2,
    sin_arcsin (abs_le.mp hb).1 (abs_le.mp hb).2] at he
  have hc := mul_le_mul_of_nonneg_right (cos_le_one ((arcsin a + arcsin b) / 2)) hs
  have ht : (a - b) / 2 ≤ sin ((arcsin a - arcsin b) / 2) := by
    nlinarith only [he, hc]
  exact (monotone_arcsin ht).trans_eq (arcsin_sin (by linarith) hu)

lemma margin_le_one (hψ : Transfer p ψ) {t : ℝ} (ht : t ∈ Set.Ioc 0 p.ρ) :
    p.κ * t ^ p.β ≤ 1 := by
  linarith only [hψ.margin t ht, (abs_le.mp (hψ.bounded t)).2, (abs_le.mp (hψ.bounded (-t))).1]

lemma margin_angle (hκ : 0 < p.κ) (hψ : Transfer p ψ) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 p.ρ) (hz : t ≤ p.z₀) :
    arcsin (p.κ * t ^ p.β) ≤ p.K * t ^ p.β := by
  have he := hψ.margin t ht
  have ht0 := ht.1
  have hp : 0 ≤ p.κ * t ^ p.β := by positivity
  have h₁ := hψ.angle t (by rwa [abs_of_pos ht0])
  have h₂ := hψ.angle (-t) (by rwa [abs_neg, abs_of_pos ht0])
  rw [abs_of_pos ht0] at h₁
  rw [abs_neg, abs_of_pos ht0] at h₂
  refine (monotone_arcsin he).trans ((chord (hψ.bounded t) (hψ.bounded (-t))
    (by linarith only [he, hp])).trans ?_)
  linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1]

lemma local_bound (hψ : Transfer p ψ) {t : ℝ} (ht : |t| ≤ p.z₀) :
    |ψ t - ψ 0| ≤ p.K * |t| ^ p.β := by
  have h := abs_sin_sub_sin_le (arcsin (ψ t)) (arcsin (ψ 0))
  rw [sin_arcsin (abs_le.mp (hψ.bounded t)).1 (abs_le.mp (hψ.bounded t)).2,
    sin_arcsin (abs_le.mp (hψ.bounded 0)).1 (abs_le.mp (hψ.bounded 0)).2] at h
  exact h.trans (hψ.angle t ht)

lemma scaled_angle {a b κ K : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (hκ : 0 ≤ κ) (hcap : κ * b ≤ 1) (h : arcsin (κ * b) ≤ K * b) :
    arcsin (κ * a) ≤ K * a := by
  let t := a / b
  let θ := arcsin (κ * b)
  have ht : 0 ≤ t := div_nonneg ha hb.le
  have ht' : t ≤ 1 := (div_le_one hb).mpr hab
  have hθ : 0 ≤ θ := arcsin_nonneg.mpr (by positivity)
  have hπ : θ ≤ π / 2 := arcsin_le_pi_div_two _
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show θ ∈ Set.Icc 0 π from ⟨hθ, by linarith⟩)
    (sub_nonneg.mpr ht') ht (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hs
  have he : sin θ = κ * b := sin_arcsin (by linarith [mul_nonneg hκ hb.le]) hcap
  rw [he, show t * (κ * b) = κ * a by dsimp [t]; field_simp] at hs
  have hu : t * θ ≤ θ := mul_le_of_le_one_left hθ ht'
  have hl : 0 ≤ t * θ := mul_nonneg ht hθ
  calc
    arcsin (κ * a) ≤ arcsin (sin (t * θ)) := monotone_arcsin hs
    _ = t * θ := arcsin_sin (by linarith [pi_pos]) (hu.trans hπ)
    _ ≤ t * (K * b) := mul_le_mul_of_nonneg_left h ht
    _ = K * a := by dsimp [t]; field_simp

noncomputable def power (p : Params) (t : ℝ) : ℝ :=
  if |t| ≤ p.ρ then if t < 0 then -(p.κ * |t| ^ p.β) else p.κ * |t| ^ p.β else 0

lemma power_transfer (hβ : 0 < p.β) (hκ : 0 < p.κ) (hK : 0 < p.K)
    (hr : 0 < p.ρ) (hz : 0 < p.z₀) (hcap : p.κ * p.ρ ^ p.β ≤ 1)
    (hk : arcsin (p.κ * (min p.ρ p.z₀) ^ p.β) ≤ p.K * (min p.ρ p.z₀) ^ p.β) :
    Transfer p (power p) := by
  have bound {a : ℝ} (ha : 0 ≤ a) (har : a ≤ p.ρ) : p.κ * a ^ p.β ≤ 1 :=
    (mul_le_mul_of_nonneg_left (rpow_le_rpow ha har hβ.le) hκ.le).trans hcap
  refine ⟨?_, ?_, ?_⟩
  · intro t
    by_cases ht : |t| ≤ p.ρ
    · have hn : 0 ≤ p.κ * |t| ^ p.β := by positivity
      by_cases hs : t < 0 <;>
        simpa [power, ht, hs, abs_of_nonneg hn] using bound (abs_nonneg t) ht
    · simp [power, ht]
  · rintro t ⟨ht, ht'⟩
    simp only [power, abs_neg, abs_of_pos ht, ite_eq_left ht', ite_eq_right (not_lt.mpr ht.le),
      ite_eq_left (neg_neg_of_pos ht)]
    linarith
  · intro t ht
    have hzero : power p 0 = 0 := by simp [power, hr.le, Real.zero_rpow hβ.ne']
    rw [hzero, arcsin_zero, sub_zero]
    by_cases htr : |t| ≤ p.ρ
    · have hm := lt_min hr hz
      have ha := scaled_angle (rpow_nonneg (abs_nonneg t) p.β)
        (rpow_le_rpow (abs_nonneg t) (le_min htr ht) hβ.le)
        (rpow_pos_of_pos hm p.β) hκ.le (bound hm.le (min_le_left _ _)) hk
      have hn : 0 ≤ arcsin (p.κ * |t| ^ p.β) := arcsin_nonneg.mpr (by positivity)
      by_cases hs : t < 0 <;> simpa [power, htr, hs, arcsin_neg, abs_of_nonneg hn] using ha
    · rw [power, ite_eq_right htr, arcsin_zero, abs_zero]
      positivity

lemma feasible_iff (hp : parameterRange p) :
    (∃ ψ, Transfer p ψ) ↔
      p.κ * p.ρ ^ p.β ≤ 1 ∧
      arcsin (p.κ * (min p.ρ p.z₀) ^ p.β) ≤ p.K * (min p.ρ p.z₀) ^ p.β := by
  obtain ⟨_, ⟨hβ, _⟩, hκ, hK, ⟨hr, _⟩, ⟨hz, _⟩, _⟩ := hp
  constructor
  · rintro ⟨ψ, hψ⟩
    exact ⟨margin_le_one hψ ⟨hr, le_rfl⟩,
      margin_angle hκ hψ ⟨lt_min hr hz, min_le_left _ _⟩ (min_le_right _ _)⟩
  rintro ⟨hcap, hk⟩
  exact ⟨power p, power_transfer hβ hκ hK hr hz hcap hk⟩

lemma power_change {x y β h : ℝ} (hβ : β ∈ Set.Ioo (0:ℝ) 2) (hn : 0 ≤ x) (hy : 0 ≤ y)
    (hx : x ≤ 1) (hxy : x - y ≤ h) (hh : 0 ≤ h) :
    x ^ β - y ^ β ≤ 2 * h ^ min β 1 := by
  have hb := hβ.1
  by_cases he : x ≤ y
  · exact (sub_nonpos.mpr (rpow_le_rpow hn he hb.le)).trans (by positivity)
  have hx' : 0 < x := by linarith
  rcases le_total β 1 with h₁ | h₁
  · rw [min_eq_left h₁]
    have ht := rpow_add_le_add_rpow hy hh hb.le h₁
    linarith only [ht, rpow_le_rpow hx'.le (show x ≤ y+h by linarith) hb.le, rpow_nonneg hh β]
  rw [min_eq_right h₁, rpow_one]
  have hu := rpow_le_rpow_of_exponent_ge' (div_nonneg hy hx'.le)
    (div_le_one_of_le₀ (by linarith : y ≤ x) hx'.le) hb.le hβ.2.le
  rw [rpow_two, div_rpow hy hx'.le] at hu
  have ht := (le_div_iff₀ (rpow_pos_of_pos hx' β)).mp hu
  have hu' : x ^ β ≤ x := by simpa using rpow_le_rpow_of_exponent_ge hx' hx h₁
  have hv := mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr
    (pow_le_one₀ (div_nonneg hy hx'.le) (div_le_one_of_le₀ (by linarith : y ≤ x) hx'.le) (n:=2)))
  have hw := sq_nonneg (1-y/x)
  have hw' := mul_nonneg hx'.le hw
  have he' : x * (y / x) = y := by field_simp
  nlinarith only [ht, hv, hw', he', hxy]

lemma power_continuity (hp : parameterRange p) {x y h : ℝ}
    (hx : |x| ≤ p.ρ) (hy : |y| ≤ p.ρ) (hd : |x-y| ≤ h) :
    |power p x - power p y| ≤ 2 * p.κ * h ^ min p.β 1 := by
  obtain ⟨_, hb, hk, _, ⟨_, hr⟩, _⟩ := hp
  have hh := (abs_nonneg _).trans hd
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  have h₁ := mul_le_mul_of_nonneg_left (power_change hb (abs_nonneg x) (abs_nonneg y)
    (hx.trans hr) ((abs_sub_abs_le_abs_sub x y).trans hd) hh) hk.le
  have h₂ := mul_le_mul_of_nonneg_left (power_change hb (abs_nonneg y) (abs_nonneg x)
    (hy.trans hr) ((abs_sub_abs_le_abs_sub y x).trans (by rw [abs_sub_comm]; exact hd)) hh) hk.le
  have h₃ (t : ℝ) (ht₁ : |t| ≤ 1) (ht : |t| ≤ h) : p.κ * |t| ^ p.β ≤ p.κ * h ^ min p.β 1 := by
    exact mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ht₁ (le_min hb.1.le zero_le_one) (min_le_left _ _)).trans
        (rpow_le_rpow (abs_nonneg _) ht (le_min hb.1.le zero_le_one))) hk.le
  simp only [power, ite_eq_left hx, ite_eq_left hy]
  by_cases he : |x| ≤ h ∧ |y| ≤ h
  · have h₄ := h₃ x (hx.trans hr) he.1
    have h₅ := h₃ y (hy.trans hr) he.2
    have h₆ : 0 ≤ p.κ * |x| ^ p.β := by positivity
    have h₇ : 0 ≤ p.κ * |y| ^ p.β := by positivity
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith only [h₄,h₅,h₆,h₇]
  have hs : x < 0 ↔ y < 0 := by
    constructor
    · intro h₄
      by_contra! h₅
      exact he ⟨abs_le.mpr (by constructor <;> linarith), abs_le.mpr (by constructor <;> linarith)⟩
    · intro h₄
      by_contra! h₅
      exact he ⟨abs_le.mpr (by constructor <;> linarith), abs_le.mpr (by constructor <;> linarith)⟩
  simp only [hs]
  split <;> apply abs_le.mpr <;> constructor <;> linarith only [h₁,h₂]

end LongTails.Proofs.PowerMarginLink
