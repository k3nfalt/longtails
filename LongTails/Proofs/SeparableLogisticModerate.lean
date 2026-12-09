import LongTails.Proofs.SeparableLogisticComparator
import LongTails.Proofs.SeparableLogisticFiring
import Mathlib.Analysis.Complex.ExponentialBounds

open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticModerate

lemma exp_increment {x b X : ℝ} (hX : 0 ≤ X)
    (hb : b ≤ X*Real.sigmoid (-x)) :
    Real.exp (x+b) ≤ Real.exp x+(Real.exp X-1) := by
  let q := Real.sigmoid (-x)
  have hq : 0 ≤ q := Real.sigmoid_nonneg _
  have hq' : q ≤ 1 := Real.sigmoid_le_one _
  have hh := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ X) (sub_nonneg.mpr hq') hq
    (show 1-q+q=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hh
  have hxb : Real.exp b ≤ Real.exp (q*X) := Real.exp_le_exp.mpr (by simpa [q,mul_comm] using hb)
  have hprod : Real.exp x*q ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (sigmoid_neg_le_exp x) (Real.exp_pos x).le
    simpa [q,Real.exp_neg] using hh
  rw [Real.exp_add]
  have hpos := Real.one_le_exp_iff.mpr hX
  nlinarith only [mul_le_mul_of_nonneg_left (hxb.trans hh) (Real.exp_pos x).le,
    mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hpos)]

lemma small_step {X : ℝ} (hx : 0 ≤ X) (z : ℕ → ℝ) (hz : z 0=0)
    (hstep : ∀ j,z (j+1) ≤ z j+X*Real.sigmoid (-(z j))) (t : ℕ) :
    Real.exp (z t) ≤ 1+t*(Real.exp X-1) := by
  induction t with
  | zero => simp [hz]
  | succ j ih =>
    have hh := exp_increment (x := z j) (b := z (j+1)-z j) (X := X) hx (by linarith [hstep j])
    rw [add_sub_cancel] at hh
    rw [Nat.cast_succ]; linarith

lemma mass_increment {v Δ C : ℝ} (hv : 0 ≤ v) (hΔ : Δ ≤ C*Real.exp (-v)) :
    Real.exp (v+Δ) ≤ Real.exp v+(Real.exp C-1) := by
  let q := Real.exp (-v)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hh := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ C) (sub_nonneg.mpr hq') hq
    (show 1-q+q=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hh
  have hxb : Real.exp Δ ≤ Real.exp (q*C) := Real.exp_le_exp.mpr (by simpa [q,mul_comm] using hΔ)
  have he : Real.exp v*q=1 := by simp [q,Real.exp_neg]
  rw [Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left (hxb.trans hh) (Real.exp_pos v).le,
    he,congrArg (fun z : ℝ => z*Real.exp C) he]

lemma tune {g b : ℝ} (k : ℕ) (hk : 0 < k) (hg : 0 < g) (hg' : g ≤ 1/8)
    (hb : 1/2 ≤ b) (B : ℝ) (hB : 0 < B) (hX : 1 ≤ B*g^2) :
    ∃ s : ℝ, 0 < s ∧ g^2-b*s ≤ 0 ∧ g^2+s^2 ≤ 2*g^2 ∧
      B*(g^2+s^2+k*(g^2-b*s))/2 = Real.log (B*g^2) := by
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
  have hleft : Real.log (B*g^2) ≤ f lo := by
    dsimp only [f]; rw [helo,sub_self,mul_zero,add_zero]
    have h := Real.log_le_sub_one_of_pos (show 0 < B*g^2/2 by positivity)
    rw [Real.log_div (by positivity : B*g^2≠0) (by norm_num : (2:ℝ)≠0)] at h
    nlinarith [Real.log_two_lt_d9,mul_nonneg hB.le (sq_nonneg lo)]
  have hright : f hi ≤ Real.log (B*g^2) := by
    dsimp only [f]; rw [hehi]
    have hh := pow_le_pow_left₀ (hlo.le.trans hhi) hbound 2
    nlinarith [mul_le_mul_of_nonneg_left hh hB.le,Real.log_nonneg hX]
  obtain ⟨s,hsm,hs⟩ := intermediate_value_Icc' hhi (show ContinuousOn f (Set.Icc lo hi) by
    dsimp [f]; fun_prop) (show Real.log (B*g^2) ∈ Set.Icc (f hi) (f lo) from ⟨hright,hleft⟩)
  refine ⟨s,hlo.trans_le hsm.1,?_,?_,hs⟩
  · linarith [mul_le_mul_of_nonneg_left hsm.1 hb'.le]
  · nlinarith [pow_le_pow_left₀ (hlo.le.trans hsm.1) (hsm.2.trans hbound) 2]

end LongTails.Proofs.SeparableLogisticModerate
