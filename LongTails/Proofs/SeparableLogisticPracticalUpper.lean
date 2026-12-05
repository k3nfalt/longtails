import LongTails.Proofs.SeparableLogisticPracticalScale
import LongTails.Proofs.SeparableLogisticTuning
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticPracticalUpper

open LongTails.Setups.SeparableLogisticLossGD LongTails.Algorithms.SeparableLogisticLossGD
open SeparableLogisticPracticalScale SeparableLogisticExecution SeparableLogisticAccuracyRange

lemma radius {R γ : ℝ} (hR : 0<R) (hγ : 0<γ) :
    2/((R/γ)^2)=2*(γ/R)^2 := by field_simp

lemma cutoff {R γ : ℝ} (hR : 0<R) (hγ : 0<γ) :
    7*R≤10*γ ↔ (R/γ)^2≤100/49 := by
  have hp := div_pos hR hγ
  have he : 7*R≤10*γ ↔ R/γ≤10/7 := by rw [div_le_iff₀ hγ]; constructor <;> intro h <;> linarith only [h]
  rw [he]
  constructor
  · intro h; convert pow_le_pow_left₀ hp.le h 2 using 1; norm_num
  · intro h; by_contra! hh
    have eq := pow_lt_pow_left₀ hh (by norm_num : (0:ℝ)≤10/7) (by decide : 2≠0)
    linarith only [h,eq]

lemma hit {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε)
    (he : p.ε<Real.log 2) (hw : 1≤(p.n:ℝ)^2*p.ε ∨ 7*p.R≤10*p.γ) :
    let S := SeparableLogisticPracticalScale.scale p.n ((p.R/p.γ)^2) p.ε
    loss D.val ((stoppedStep D.val (rate p))^[128+⌈2^30*S⌉₊] 0)≤p.ε := by
  let n := (p.n:ℝ)
  let c := (p.R/p.γ)^2
  let S := SeparableLogisticPracticalScale.scale n c p.ε
  have hn : 1≤n := by dsimp only [n]; exact_mod_cast p.n.pos
  have hc : 0<c := sq_pos_of_pos (div_pos hR hγ)
  have ha := SeparableLogisticTuning.accuracy D hε hγ
  dsimp only at ha
  rw [ite_eq_right (not_le.mpr he)] at ha
  apply stopped_later _ _ _ ha
  change _≤128+⌈2^30*S⌉₊
  by_cases hfirst : p.R^2≤2*p.γ^2
  · rw [ite_eq_left hfirst]; omega
  rw [ite_eq_right hfirst]
  by_cases hcoarse : Real.log 2-p.ε≤1/32
  · rw [ite_eq_left hcoarse]
    have h : ⌈1024*c*(Real.log 2-p.ε)⌉₊≤⌈(128:ℕ)+2^30*S⌉₊ := Nat.ceil_mono (near_upper hn hc hε he hcoarse)
    have hs : 0≤S := by
      dsimp only [S,SeparableLogisticPracticalScale.scale]
      exact mul_nonneg (mul_nonneg (le_max_left _ _) (sub_pos.mpr he).le) (zero_le_one.trans (sample_bounds hn hc hε he).1)
    rw [add_comm,Nat.ceil_add_natCast (by positivity : 0≤2^30*S),Nat.add_comm] at h
    exact h
  rw [ite_eq_right hcoarse]
  by_cases hang : 7*p.R≤10*p.γ
  · rw [ite_eq_left hang]
    have hc₂ : 2≤c := by
      dsimp only [c]; rw [div_pow,le_div_iff₀ (sq_pos_of_pos hγ)]; linarith only [lt_of_not_ge hfirst]
    have H := angular_upper hn hc₂ hε he (le_of_not_ge hcoarse)
    have eq : angular c=1-2*(p.γ/p.R)^2 := (angular_eq hc₂).trans (by rw [radius hR hγ])
    dsimp only [samples] at H
    rw [eq] at H
    have h : ⌈2^24*(1-2*(p.γ/p.R)^2)*min n (max 1 ((1-2*(p.γ/p.R)^2)*Real.log (2/p.ε))/p.ε)⌉₊≤⌈2^30*S⌉₊ := Nat.ceil_mono H
    dsimp only [n] at h
    omega
  rw [ite_eq_right hang]
  apply (min_le_right _ _).trans ((min_le_right _ _).trans _)
  change ⌈2144*c*min (max n (1/Real.sqrt p.ε)) (Real.log (2/p.ε)/p.ε)⌉₊≤_
  have Hu : 1/Real.sqrt p.ε≤n := by
    have hh : (1/Real.sqrt p.ε)^2≤n^2 := by
      rw [div_pow,one_pow,Real.sq_sqrt hε.le,div_le_iff₀ hε]; exact hw.resolve_right hang
    exact (sq_le_sq₀ (by positivity) (zero_le_one.trans hn)).mp hh
  rw [max_eq_left Hu]
  have H := Nat.ceil_mono (ordinary_upper hn (le_of_not_ge (fun (hc' : c≤100/49) => hang ((cutoff hR hγ).mpr hc'))) hε he (le_of_not_ge hcoarse))
  exact H.trans (Nat.le_add_left _ _)

end LongTails.Proofs.SeparableLogisticPracticalUpper
