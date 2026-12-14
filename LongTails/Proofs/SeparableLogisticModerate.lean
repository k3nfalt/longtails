import LongTails.Proofs.SeparableLogisticComparator
import LongTails.Proofs.SeparableLogisticFiring
import Mathlib.Analysis.Complex.ExponentialBounds

open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticModerate

lemma exp_chord {q Δ C : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hΔ : Δ ≤ C*q) :
    Real.exp Δ ≤ 1-q+q*Real.exp C := by
  have chord := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ C)
    (sub_nonneg.mpr hu) hq (show 1-q+q=1 by ring)
  apply (Real.exp_le_exp.mpr hΔ).trans
  simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm q C] using chord

lemma choose_angle {g b : ℝ} (k : ℕ) (hk : 0 < k) (hg : 0 < g) (hg' : g ≤ 1/8)
    (hb : 1/2 ≤ b) (B : ℝ) (hB : 0 < B) (target : ℝ → ℝ) (cont : Continuous target)
    (range : ∀ s, 0 ≤ target s ∧ target s ≤ B*(g^2+s^2)/2) :
    ∃ s : ℝ, 0 < s ∧ g^2-b*s ≤ 0 ∧ g^2+s^2 ≤ 2*g^2 ∧
      B*(g^2+s^2+k*(g^2-b*s))/2 = target s := by
  let lo := g^2/b
  let hi := (1+2/(k : ℝ))*g^2/b
  let f := fun s : ℝ => B*(g^2+s^2+k*(g^2-b*s))/2
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkb : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb' : 0 < b := by linarith
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : lo ≤ hi := by
    dsimp only [lo,hi]
    apply div_le_div_of_nonneg_right _ hb'.le
    nlinarith [mul_nonneg (show 0 ≤ 2/(k : ℝ) by positivity) (sq_nonneg g)]
  have hbound : hi ≤ g := by
    dsimp [hi]
    rw [div_le_iff₀ hb']
    have h₂ : 2/(k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk']; linarith
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg g),
      mul_le_mul_of_nonneg_left hg' hg.le,mul_le_mul_of_nonneg_left hb hg.le]
  have helo : b*lo=g^2 := by dsimp [lo]; field_simp
  have hehi : k*(g^2-b*hi) = -2*g^2 := by dsimp [hi]; field_simp; ring
  have hleft : 0 ≤ f lo - target lo := by
    dsimp only [f]; rw [helo,sub_self,mul_zero,add_zero]; exact sub_nonneg.mpr (range lo).2
  have hright : f hi - target hi ≤ 0 := by
    dsimp only [f]; rw [hehi]
    nlinarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hlo.le.trans hhi) hbound 2) hB.le,(range hi).1]
  obtain ⟨s,hsm,hs⟩ := intermediate_value_Icc' hhi
    (show ContinuousOn (fun s => f s - target s) (Set.Icc lo hi) by dsimp [f]; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f hi-target hi) (f lo-target lo) from ⟨hright,hleft⟩)
  refine ⟨s,hlo.trans_le hsm.1,?_,?_,sub_eq_zero.mp hs⟩
  · linarith [mul_le_mul_of_nonneg_left hsm.1 hb'.le]
  · nlinarith [pow_le_pow_left₀ (hlo.le.trans hsm.1) (hsm.2.trans hbound) 2]

end LongTails.Proofs.SeparableLogisticModerate
