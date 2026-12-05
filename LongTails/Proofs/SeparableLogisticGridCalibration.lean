import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LongTails.Proofs.SeparableLogisticGridCalibration

lemma penalty {g d j : ℝ} (hg : 0<g) (hd : 0<d) (hj : 0<j) (h : 2^38≤g^2*d^3*j) :
    (16384/d^2)*(Real.sqrt (64*d*j)/g) ≤ j/4 := by
  have hroot := Real.sq_sqrt (by positivity : 0≤64*d*j)
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (sq_pos_of_pos hd) hg) (by norm_num)]
  by_contra! hf
  have hsq := pow_lt_pow_left₀ hf (by positivity) (by decide : 2≠0)
  have hh := mul_le_mul_of_nonneg_right h (mul_pos hd hj).le
  nlinarith only [hsq,hh,hroot]

lemma calibration {X g : ℝ} (hX : 1≤X) (hg : 0<g) :
    let L := Real.log X
    let V := X^(min 1 (g*Real.sqrt L)/2^30)
    let J := ⌊L/Real.log 2⌋₊
    1≤V ∧ V≤X ∧ ∃ d j : ℕ,64≤d ∧ 2*d*j≤J ∧
      Real.exp ((16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g))*V^2 ≤ 2*(2:ℝ)^j := by
  let L := Real.log X
  let δ := min 1 (g*Real.sqrt L)
  let V := X^(δ/2^30)
  let J := ⌊L/Real.log 2⌋₊
  let W := max 1 (J:ℝ)
  let R := Real.sqrt W
  let a := (2:ℝ)^20
  let d := max 64 ⌈a/(g*R)⌉₊
  let j := J/(2*d)
  have hxp := zero_lt_one.trans_le hX
  have hl : 0≤L := Real.log_nonneg hX
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0≤δ := le_min zero_le_one (mul_nonneg hg.le (Real.sqrt_nonneg _))
  have hδ' : δ≤1 := min_le_left _ _
  have hV : 1≤V := Real.one_le_rpow hX (by positivity)
  have hV' : V≤X := by
    calc
      V ≤ X^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by nlinarith only [hδ'])
      _ = X := Real.rpow_one _
  have hW : 1≤W := le_max_left _ _
  have hW' : (J:ℝ)≤W := le_max_right _ _
  have hR : 0<R := Real.sqrt_pos.mpr (zero_lt_one.trans_le hW)
  have hRsq : R^2=W := Real.sq_sqrt (zero_le_one.trans hW)
  have hJ := Nat.lt_floor_add_one (L/Real.log 2)
  change L/Real.log 2 < (J:ℝ)+1 at hJ
  have hL := (div_lt_iff₀ hlog).mp hJ
  have hLR : Real.sqrt L≤2*R := by
    have hL' := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9])
      (by positivity : 0≤(J:ℝ)+1)
    have hh := Real.sq_sqrt hl
    by_contra! h
    have hsq := pow_lt_pow_left₀ h (by positivity) (by decide : 2≠0)
    nlinarith only [hL,hL',hh,hRsq,hW,hW',hsq]
  have hd : 64≤d := le_max_left _ _
  have hdp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hq := mul_pos hg hR
  have hda : a≤(d:ℝ)*(g*R) := (div_le_iff₀ hq).mp ((Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right 64 ⌈a/(g*R)⌉₊)))
  have hdu : (d:ℝ)≤65+a/(g*R) := by
    rw [show (d:ℝ)=max (64:ℝ) (⌈a/(g*R)⌉₊:ℝ) by norm_cast]
    apply max_le
    · have hpos : 0≤a/(g*R) := by positivity
      linarith
    · linarith only [Nat.ceil_lt_add_one (by positivity : 0≤a/(g*R))]
  have hδq : δ≤2*(g*R) := (min_le_right _ _).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hLR hg.le])
  have hδd : δ*(d:ℝ) ≤ 65+2*a := by
    have h₁ := mul_le_mul_of_nonneg_left hdu hδ
    have h₂ := mul_le_mul_of_nonneg_right hδq (by positivity : 0≤a/(g*R))
    have he : 2*(g*R)*(a/(g*R))=2*a := by field_simp
    nlinarith only [h₁,h₂,he,hδ']
  have hJj : 2*d*j ≤ J := Nat.mul_div_le _ _
  have hJj' : J+1 ≤ 2*d*(j+1) := by
    have hh := Nat.mod_add_div J (2*d)
    have hh' := Nat.mod_lt J (by omega : 0<2*d)
    dsimp only [j]; rw [Nat.mul_succ]; omega
  have hJr : (J:ℝ)+1≤2*(d:ℝ)*((j:ℝ)+1) := by exact_mod_cast hJj'
  have hVL : Real.log V ≤ ((j:ℝ)+1)*Real.log 2/8 := by
    change Real.log (X^(δ/2^30))≤_
    rw [Real.log_rpow hxp]
    have hLδ := mul_le_mul_of_nonneg_left hL.le hδ
    have hJδ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJr hδ) hlog.le
    have hwide := mul_le_mul_of_nonneg_right hδd (mul_nonneg (show 0≤(j:ℝ)+1 by positivity) hlog.le)
    dsimp only [a] at hwide
    nlinarith only [hLδ,hJδ,hwide,Real.log_pos (by norm_num : (1:ℝ)<2),
      mul_nonneg (show 0≤(j:ℝ) by positivity) hlog.le]
  let P := (16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g)
  have hpen : P≤(j:ℝ)/4 := by
    by_cases hz : j=0
    · simp [P,hz]
    · have hj : (0:ℝ)<j := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hJpos : 1≤J := by have hh : 0<2*d*j := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hz); omega
      have hWJ : W=(J:ℝ) := max_eq_right (by exact_mod_cast hJpos)
      have hJlo : (J:ℝ)≤4*(d:ℝ)*j := by
        have h1 : (1:ℝ)≤j := by exact_mod_cast Nat.pos_of_ne_zero hz
        nlinarith only [hJr,mul_le_mul_of_nonneg_left h1 hdp.le]
      have hsq := pow_le_pow_left₀ (by positivity : 0≤a) hda 2
      rw [mul_pow,mul_pow,hRsq,hWJ] at hsq
      have hc := mul_le_mul_of_nonneg_left hJlo (mul_nonneg (sq_nonneg g) (sq_nonneg (d:ℝ)))
      have hh : 2^38 ≤ g^2*(d:ℝ)^3*j := by dsimp only [a] at hsq; nlinarith only [hsq,hc]
      change _*(Real.sqrt (32*(2*d*j:ℕ))/g) ≤ _
      push_cast
      convert penalty hg hdp hj hh using 1; ring_nf
  refine ⟨hV,hV',d,j,hd,hJj,?_⟩
  change Real.exp P*V^2 ≤ 2*(2:ℝ)^j
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_pow,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  have hh := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤Real.log 2 by linarith only [Real.log_two_gt_d9])
    (by positivity : 0≤(j:ℝ))
  nlinarith only [hVL,hpen,hh,hlog]

end LongTails.Proofs.SeparableLogisticGridCalibration
