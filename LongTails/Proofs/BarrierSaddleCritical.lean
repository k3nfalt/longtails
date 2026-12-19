import LongTails.Proofs.BarrierSaddleBounds

namespace LongTails.Proofs.BarrierSaddleCritical

open BarrierSaddleSwitch BarrierSaddleProfiles

noncomputable def slope (t u z : ℝ) := t + B₁ t - u * P₁ t - A₁ t * z

lemma slope_neg (t u z : ℝ) : slope (-t) u z = -slope t u z := by
  obtain ⟨i,_,_,l,_,_,k⟩ := parity t
  rw [slope, i, l, k, slope]
  ring

lemma frontier {t : ℝ} (ht : |t| ≤ 5 / 2) : B₂ t ≤ 0 ∧ P₂ t = 4 := by
  have aux (s : ℝ) (hs : 0 ≤ s) (hb : s ≤ 5 / 2) : B₂ s ≤ 0 ∧ P₂ s = 4 := by
    obtain ⟨_,j,_,_,m,_⟩ := nonneg_form hs
    obtain ⟨a,c,_,_⟩ := flat (show s ≤ 3 by linarith)
    obtain ⟨_,d,_,_⟩ := flat (show s ≤ 5 by linarith)
    rw [j,m,b₁,a,c,d]
    refine ⟨?_, by ring⟩
    rcases le_total s 1 with h | h
    · rw [(flat h).1, (flat h).2.1]
      linarith
    · nlinarith [(range 1 s).1, (jets 1 s).1]
  rcases le_total 0 t with h | h
  · exact aux t h (le_trans (le_abs_self _) ht)
  · obtain ⟨_,j,_,_,m,_,_⟩ := parity t
    simpa only [j,m] using aux (-t) (by linarith) ((neg_le_abs t).trans ht)

lemma gate_force {t u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hl : 9 / 4 ≤ t) (hr : t ≤ 11 / 4) : slope t u z ≤ -1 / 4 := by
  obtain ⟨i,_,_,l,_,_⟩ := nonneg_form (show 0 ≤ t by linarith)
  obtain ⟨a,_,_,_⟩ := full (show 1 + 1 / 2 ≤ t by linarith)
  obtain ⟨c,_,_,_⟩ := flat (show t ≤ 3 by linarith)
  obtain ⟨e,_,_,_⟩ := flat (show t ≤ 5 by linarith)
  have ha : 0 ≤ A₁ t := by
    rw [A₁, (flat (by linarith : -t ≤ 9 / 4)).2.1, sub_zero]
    exact (jets _ _).1
  rw [slope,i,l,b,a,c,e]
  nlinarith [mul_nonneg ha hz]

lemma stable_gate {t u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hs : |slope t u z| < 1 / 4) :
    (A t = 0 ∨ A t = 1) ∧ A₁ t = 0 ∧ A₂ t = 0 ∧ A₃ t = 0 := by
  by_cases hl : |t| ≤ 9 / 4
  · exact ⟨Or.inl (A_flat hl).1, (A_flat hl).2⟩
  by_cases hr : 11 / 4 ≤ |t|
  · exact ⟨Or.inr (A_full hr).1, (A_full hr).2⟩
  have h := gate_force hu hz (le_of_not_ge hl) (le_of_not_ge hr)
  rcases le_total 0 t with h₀ | h₀
  · rw [abs_of_nonneg h₀] at h
    linarith [(abs_lt.mp hs).1]
  · rw [abs_of_nonpos h₀, slope_neg] at h
    linarith [(abs_lt.mp hs).2]

lemma inactive_jets {t u : ℝ} (ht : 0 ≤ t) (hu : u = 0 ∨ u = 1)
    (hs : |t + B₁ t - u * P₁ t| < 1 / 4) : B₃ t = 0 ∧ P₃ t = 0 := by
  obtain ⟨i,_,k,l,_,n⟩ := nonneg_form ht
  rw [i,l,b] at hs
  rw [k,n,b₂]
  have hA := range 1 t
  have hC := range 3 t
  have hE := range 5 t
  by_cases h₁ : t ≤ 1
  · obtain ⟨_,a,b',_⟩ := flat h₁
    obtain ⟨_,c,d,_⟩ := flat (show t ≤ 3 by linarith)
    obtain ⟨_,_,e,_⟩ := flat (show t ≤ 5 by linarith)
    simp [a,b',c,d,e]
  by_cases h₂ : t ≤ 3 / 2
  · rw [(flat (by linarith : t ≤ 3)).1, (flat (by linarith : t ≤ 5)).1] at hs
    rcases hu with h | h <;> rw [h,abs_lt] at hs <;> nlinarith
  obtain ⟨a,b',c,_⟩ := full (show 1 + 1 / 2 ≤ t by linarith)
  rw [a] at hs
  by_cases h₃ : t ≤ 3
  · obtain ⟨_,d,e,_⟩ := flat h₃
    obtain ⟨_,_,f,_⟩ := flat (show t ≤ 5 by linarith)
    simp [b',c,d,e,f]
  by_cases h₄ : t ≤ 7 / 2
  · rw [(flat (by linarith : t ≤ 5)).1] at hs
    rcases hu with h | h <;> rw [h,abs_lt] at hs <;> nlinarith
  obtain ⟨d,e,f,_⟩ := full (show 3 + 1 / 2 ≤ t by linarith)
  rw [d] at hs
  by_cases h₅ : t ≤ 5
  · simp [b',c,e,f,(flat h₅).2.2.1]
  by_cases h₆ : t ≤ 11 / 2
  · rw [abs_lt] at hs
    linarith
  simp [b',c,e,f,(full (show 5 + 1 / 2 ≤ t by linarith)).2.2.1]

lemma stable_jets {t u z : ℝ} (hu : u = 0 ∨ u = 1) (hz : 0 ≤ z)
    (hs : |slope t u z| < 1 / 4) : B₃ t = 0 ∧ P₃ t = 0 := by
  have ha := stable_gate (by rcases hu with h | h <;> linarith : 0 ≤ u) hz hs
  have h : |t + B₁ t - u * P₁ t| < 1 / 4 := by simpa only [slope,ha.2.1,zero_mul,sub_zero] using hs
  rcases le_total 0 t with ht | ht
  · exact inactive_jets ht hu h
  · obtain ⟨i,_,k,l,_,n,_⟩ := parity t
    have hn : |-t + B₁ (-t) - u * P₁ (-t)| < 1 / 4 := by
      rw [i,l,show -t + -B₁ t - u * -P₁ t = -(t + B₁ t - u * P₁ t) by ring,abs_neg]
      exact h
    simpa only [k,n,neg_eq_zero] using inactive_jets (by linarith : 0 ≤ -t) hu hn

end LongTails.Proofs.BarrierSaddleCritical
