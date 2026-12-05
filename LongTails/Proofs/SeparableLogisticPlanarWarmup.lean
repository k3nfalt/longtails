import LongTails.Proofs.SeparableLogisticPlanarStrips

namespace LongTails.Proofs.SeparableLogisticPlanarWarmup

open LongTails.Proofs.SeparableLogisticPlanarStrips

noncomputable def drift (B r v A h : ℝ) := v*(r*q B (A-r*h)-q B (A+h))

lemma separated {B s e : ℝ} (hB : 0 ≤ B) (he : Real.exp (-(B*(1/512))) ≤ e) :
    (1/512 ≤ s → q B s ≤ e) ∧ (s ≤ -(1/512) → 1-e ≤ q B s) := by
  have pos (z : ℝ) (hz : 1/512 ≤ z) : q B z ≤ e :=
    (@q_tail B z).trans ((Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hz hB))).trans he)
  refine ⟨pos s,fun hs => ?_⟩
  have h := pos (-s) (by linarith)
  have heq : q B (-s)=1-q B s := by
    rw [q,q,show -(B * -s) = -(-(B*s)) by ring,Real.sigmoid_neg]
  rw [heq] at h; linarith

lemma sides {B r v A h : ℝ} (hB : 0 ≤ B) (he : Real.exp (-(B*(1/512))) ≤ 1/4096)
    (hr : 57/100 ≤ r) (hr' : r ≤ 63/100) (hv : 99/100 ≤ v) (hv' : v ≤ 1)
    (hA : 0 ≤ A) (hA' : A ≤ 1/256) :
    (1/64 ≤ h → v*r-1/1024 ≤ drift B r v A h ∧ drift B r v A h ≤ v*r ∧ 1/2 ≤ q B (A-r*h)) ∧
    (h ≤ -(1/64) → -v ≤ drift B r v A h ∧ drift B r v A h ≤ -v+1/1024 ∧ 1/2 ≤ q B (A+h)) := by
  let p := q B (A+h)
  let m := q B (A-r*h)
  have hv₀ : 0 ≤ v := by linarith
  have hr₀ : 0 ≤ r := by linarith
  have hp : 0 ≤ p := Real.sigmoid_nonneg _
  have hm : 0 ≤ m := Real.sigmoid_nonneg _
  have hp' : p ≤ 1 := Real.sigmoid_le_one _
  have hm' : m ≤ 1 := Real.sigmoid_le_one _
  have hvr : v*r ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left hr' hv₀,hv']
  change (1/64 ≤ h → v*r-1/1024 ≤ v*(r*m-p) ∧ _ ∧ _) ∧ _
  constructor
  · intro hh
    have hre := mul_le_mul hr hh (by norm_num) hr₀
    have hm'' : 1-1/4096 ≤ m := (separated hB he).2 (by linarith)
    have hp'' : p ≤ 1/4096 := (separated hB he).1 (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hm'' (mul_nonneg hv₀ hr₀)
    have h₂ := mul_le_mul_of_nonneg_left hp'' hv₀
    change _ ∧ v*(r*m-p) ≤ v*r ∧ 1/2 ≤ m
    refine ⟨by nlinarith only [h₁,h₂,hv',hvr],?_,by linarith⟩
    nlinarith only [mul_le_mul_of_nonneg_left hm' (mul_nonneg hv₀ hr₀),mul_nonneg hv₀ hp]
  · intro hh
    have hre := mul_le_mul hr (show 1/64 ≤ -h by linarith) (by norm_num) hr₀
    have hp'' : 1-1/4096 ≤ p := (separated hB he).2 (by linarith)
    have hm'' : m ≤ 1/4096 := (separated hB he).1 (by linarith)
    change -v ≤ v*(r*m-p) ∧ v*(r*m-p) ≤ -v+1/1024 ∧ 1/2 ≤ p
    refine ⟨?_,?_,by linarith⟩
    · nlinarith only [mul_nonneg (mul_nonneg hv₀ hr₀) hm,mul_le_mul_of_nonneg_left hp' hv₀]
    · nlinarith only [mul_le_mul_of_nonneg_left hm'' (mul_nonneg hv₀ hr₀),
        mul_le_mul_of_nonneg_left hp'' hv₀,hvr,hv']

lemma cycle {B r v A₀ A₁ A₂ h : ℝ} (hB : 0 ≤ B) (he : Real.exp (-(B*(1/512))) ≤ 1/4096)
    (hr : 57/100 ≤ r) (hr' : r ≤ 63/100) (hv : 99/100 ≤ v) (hv' : v ≤ 1)
    (h₀ : 0 ≤ A₀) (h₀' : A₀ ≤ 1/256) (h₁ : 0 ≤ A₁) (h₁' : A₁ ≤ 1/256)
    (h₂ : 0 ≤ A₂) (h₂' : A₂ ≤ 1/256)
    (hlow : 1/4 ≤ drift B r v A₀ h) (hhigh : drift B r v A₀ h ≤ 1/2) :
    let D := drift B r v A₀ h
    let h₁ := h-D
    let h₂ := h₁-drift B r v A₁ h₁
    let h₃ := h₂-drift B r v A₂ h₂
    1/4 ≤ q B (A₀-r*h) ∧ 1/2 ≤ q B (A₁+h₁) ∧ 1/2 ≤ q B (A₂-r*h₂) ∧
      (D=1/4 → 1/32 ≤ h₃) ∧ (D=1/2 → h₃ ≤ -(1/32)) := by
  let D := drift B r v A₀ h
  let a := h-D
  let b := a-drift B r v A₁ a
  have hvr : 99/100*(57/100) ≤ v*r := mul_le_mul hv hr (by norm_num) (by linarith)
  have hs := sides (h := h) hB he hr hr' hv hv' h₀ h₀'
  have hmid : -(1/64) < h ∧ h < 1/64 := by
    constructor
    · by_contra! hn; linarith only [(hs.2 hn).2.1,hlow,hv]
    · by_contra! hn; linarith only [(hs.1 hn).1,hhigh,hvr]
  obtain ⟨ha,ha',haq⟩ := (sides (h := a) hB he hr hr' hv hv' h₁ h₁').2
    (by change h-drift B r v A₀ h ≤ _; linarith only [hmid.2,hlow])
  have hb : 1/64 ≤ b := by
    change _ ≤ h-drift B r v A₀ h-drift B r v A₁ a
    linarith only [hmid.1,hhigh,ha',hv]
  obtain ⟨hb',hb'',hbq⟩ := (sides (h := b) hB he hr hr' hv hv' h₂ h₂').1 hb
  have hvr' : v*r ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left hr' (show 0 ≤ v by linarith),hv']
  have hq : 0 ≤ q B (A₀-r*h) := Real.sigmoid_nonneg _
  have hl : 0 ≤ q B (A₀+h) := Real.sigmoid_nonneg _
  refine ⟨?_,haq,hbq,?_,?_⟩
  · dsimp [drift] at hlow
    nlinarith only [hlow,mul_le_mul_of_nonneg_right hvr' hq,mul_nonneg (show 0 ≤ v by linarith) hl]
  · intro heq
    change 1/32 ≤ h-drift B r v A₀ h-drift B r v A₁ a-drift B r v A₂ b
    change drift B r v A₀ h=1/4 at heq
    nlinarith only [heq,hmid.1,ha',hb'',mul_le_mul_of_nonneg_left hr' (show 0 ≤ v by linarith),hv]
  · intro heq
    change h-drift B r v A₀ h-drift B r v A₁ a-drift B r v A₂ b ≤ -(1/32)
    change drift B r v A₀ h=1/2 at heq
    nlinarith only [heq,hmid.2,ha,hb',mul_le_mul_of_nonneg_left hr (show 0 ≤ v by linarith),hv']

end LongTails.Proofs.SeparableLogisticPlanarWarmup
