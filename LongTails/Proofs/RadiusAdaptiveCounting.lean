import LongTails.Proofs.RadiusAdaptiveEnergy

namespace LongTails.Proofs.RadiusAdaptiveCounting

open Algorithms.RadiusAdaptiveDamping RadiusAdaptiveEnergy

noncomputable def progress (C T A : ℝ) : ℝ :=
  4 * T * Real.log ((floorWeight C T + A) / floorWeight C T) + 4 * Real.sqrt (A / C)

lemma progress_mono {C T A B : ℝ} (hc : 0 < C) (hT : 0 < T) (hA : 0 ≤ A) (h : A ≤ B) :
    progress C T A ≤ progress C T B := by
  have hτ : 0 < floorWeight C T := by unfold floorWeight; positivity
  unfold progress
  gcongr

lemma progress_nonneg {C T A : ℝ} (hc : 0 < C) (hT : 0 < T) (hA : 0 ≤ A) :
    0 ≤ progress C T A := by
  have hτ : 0 < floorWeight C T := by unfold floorWeight; positivity
  have hh := progress_mono hc hT (A := 0) le_rfl hA
  simpa [progress, hτ.ne'] using hh

lemma full_progress {C T θ A : ℝ} (hc : 0 < C) (hT : 1 ≤ T) (hθ : 1 ≤ θ)
    (hle : θ ≤ T) (hA : 0 ≤ A) :
    1 + progress C T A ≤ progress C T (A + trial C θ A) := by
  let t := trial C θ A
  let τ := floorWeight C T
  have hτ : 0 < τ := by dsimp [τ, floorWeight]; positivity
  have ht : 0 < t := trial_pos hc
  have hTp : 0 < T := by linarith
  have ht0 : 0 < θ := by linarith
  have hm : floorWeight C T ≤ floorWeight C θ := by
    unfold floorWeight; gcongr
  have hlogmono : Real.log ((τ + A) / τ) ≤ Real.log ((τ + (A + t)) / τ) := by
    apply Real.log_le_log (by positivity); gcongr; linarith
  have hsm : Real.sqrt (A / C) ≤ Real.sqrt ((A + t) / C) := by gcongr; linarith
  change 1 + (4*T*Real.log ((τ+A)/τ) + 4*Real.sqrt (A/C)) ≤
    4*T*Real.log ((τ+(A+t))/τ) + 4*Real.sqrt ((A+t)/C)
  rcases le_total (max (floorWeight C θ) (A / θ)) (max C (Real.sqrt (C * A))) with hh | hh
  · have he : t = max (floorWeight C θ) (A / θ) := min_eq_left hh
    have hlow : τ ≤ t := hm.trans (he ▸ le_max_left _ _)
    have hAf : A ≤ θ * t := by
      have hat : A / θ ≤ t := he ▸ le_max_right _ _
      linarith only [(div_le_iff₀ ht0).mp hat]
    have hb : τ + A ≤ 2 * T * t := by
      nlinarith only [hlow, hAf, mul_nonneg (sub_nonneg.mpr hle) ht.le,
        mul_nonneg (sub_nonneg.mpr hT) ht.le]
    let v := 1 / (2 * T)
    have hv : 0 < v := by dsimp [v]; positivity
    have hv1 : v ≤ 1 := by dsimp [v]; apply (div_le_one (by positivity)).mpr; linarith
    have hratio : (1 + v) * ((τ+A)/τ) ≤ (τ+(A+t))/τ := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hτ]
      dsimp [v]
      field_simp
      linarith
    have h1 := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 := Real.le_log_one_add_of_nonneg hv.le
    have hv2 : v / 2 ≤ 2 * v / (v + 2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hv1) hv.le]
    have heq : 4 * T * (v / 2) = 1 := by dsimp [v]; field_simp; ring
    nlinarith only [hsm, heq, mul_le_mul_of_nonneg_left (hv2.trans h2)
      (show 0 ≤ 4*T by positivity), mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*T by positivity)]
  · have he : t = max C (Real.sqrt (C*A)) := min_eq_right hh
    have hC : C ≤ t := he ▸ le_max_left _ _
    have hS : Real.sqrt (C * A) ≤ t := he ▸ le_max_right _ _
    have hs : Real.sqrt (A/C) ≤ t / C := by
      rw [Real.sqrt_div hA, div_le_div_iff₀ (Real.sqrt_pos.mpr hc) hc]
      have hc2 := Real.mul_self_sqrt hc.le
      rw [Real.sqrt_mul hc.le] at hS
      nlinarith only [mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg C),
        congrArg (· * Real.sqrt A) hc2]
    have htC : 1 ≤ t/C := (one_le_div hc).mpr hC
    have hinc : Real.sqrt (A/C) + 1/4 ≤ Real.sqrt ((A+t)/C) := by
      apply Real.le_sqrt_of_sq_le
      rw [add_div]
      nlinarith only [Real.sq_sqrt (div_nonneg hA hc.le), hs, htC]
    nlinarith only [hinc, mul_le_mul_of_nonneg_left hlogmono (show 0 ≤ 4*T by positivity)]

lemma damped_movement {L0 L1 θ A G : ℝ} (h0 : 0 < L0) (h1 : 0 ≤ L1) (hθ : 1 ≤ θ)
    (hA : 0 ≤ A) (hG : 0 ≤ G)
    (t := trial (1 / (16 * L0)) θ A) (b := accepted L0 L1 θ A t G)
    (htdef : t = trial (1 / (16 * L0)) θ A := by rfl)
    (hbdef : b = accepted L0 L1 θ A t G := by rfl) (hbad : b < t) :
    θ ≤ 16 * L1 * (b * G) := by
  let C := 1 / (16 * L0)
  let L := L0 + L1 * G
  let P := rebate L0 L1 θ G
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : 0 < L := add_pos_of_pos_of_nonneg h0 (mul_nonneg h1 hG)
  have ht : 0 < t := htdef ▸ trial_pos hC
  have hθp : 0 < θ := by linarith
  have hP : 0 ≤ P := rebate_nonneg h1 hθp.le hG
  have hb : b = (A/t + 1)/(8*L) + P := by
    rw [hbdef, accepted]
    apply min_eq_right
    by_contra! h
    rw [hbdef, accepted, min_eq_left h.le] at hbad
    exact (lt_irrefl _ hbad)
  have hfrac : (A/t+1)/(8*L) ≤ b := by linarith [hb]
  have hprod : A+t ≤ 8*L*b*t := by
    have hh := (div_le_iff₀ (by positivity : 0 < 8*L)).mp hfrac
    have := mul_le_mul_of_nonneg_right hh ht.le
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at this
    linarith
  have hquad : t^2 ≤ C*(A+t) := by
    have hcap : t ≤ max C (Real.sqrt (C*A)) := htdef ▸ min_le_right _ _
    rcases le_max_iff.mp hcap with hh | hh
    · nlinarith only [mul_le_mul_of_nonneg_right hh ht.le, mul_nonneg hC.le hA]
    · nlinarith only [pow_le_pow_left₀ ht.le hh 2, Real.sq_sqrt (mul_nonneg hC.le hA),
        mul_nonneg hC.le ht.le]
  have hlarge : L0 < L1 * G := by
    by_contra! h
    have h8 : 8*L*C ≤ 1 := by dsimp [L,C]; field_simp; linarith
    have hh := mul_le_mul_of_nonneg_left hprod hC.le
    have hbpos : 0 < b := hbdef ▸ accepted_pos h0 h1 hθp.le hA ht hG
    nlinarith only [hquad, hh, mul_le_mul_of_nonneg_right h8 (mul_nonneg hbpos.le ht.le),
      mul_lt_mul_of_pos_right hbad ht]
  by_cases hweight : t ≤ A / θ
  · have htθ := (le_div_iff₀ hθp).mp hweight
    have hbudget : θ ≤ 8*L*b := by
      apply (le_of_mul_le_mul_right · ht)
      nlinarith only [htθ, hprod, ht]
    have hbpos : 0 < b := hbdef ▸ accepted_pos h0 h1 hθp.le hA ht hG
    dsimp [L] at hbudget
    nlinarith only [hbudget, mul_le_mul_of_nonneg_right hlarge.le hbpos.le]
  · have htmax : t ≤ max (floorWeight C θ) (A/θ) := htdef ▸ min_le_left _ _
    have htf := (le_max_iff.mp htmax).resolve_right hweight
    have hm : 1 ≤ 8*L*b := by
      have hh := (div_le_iff₀ (by positivity : 0 < 8*L)).mp hfrac
      linarith [div_nonneg hA ht.le]
    have hsmall : 1 < 8*L*floorWeight C θ := by
      exact hm.trans_lt (mul_lt_mul_of_pos_left (hbad.trans_le htf) (by positivity))
    have hex : 2 * L0 * Real.exp (2*θ) ≤ L1 * G := by
      dsimp [floorWeight, C, L] at hsmall
      rw [Real.exp_neg] at hsmall
      field_simp at hsmall
      have hE : 1 ≤ Real.exp (2*θ) := Real.one_le_exp (by linarith)
      have hE2 : 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
      rw [mul_add, mul_one, Real.exp_add] at hsmall
      nlinarith only [hsmall, mul_le_mul_of_nonneg_left hE2 (mul_nonneg h0.le (Real.exp_pos (2*θ)).le),
        mul_le_mul_of_nonneg_left hE h0.le, h0.le]
    have hPg : P * (L1*G) = θ := by
      dsimp [P, rebate]; rw [ite_eq_left hex, div_mul_cancel₀ _ (h0.trans hlarge).ne']
    have hpb : P ≤ b := by rw [hb]; exact le_add_of_nonneg_left (by positivity)
    nlinarith only [hPg, mul_le_mul_of_nonneg_right hpb (mul_nonneg h1 hG), hθ]

end LongTails.Proofs.RadiusAdaptiveCounting
