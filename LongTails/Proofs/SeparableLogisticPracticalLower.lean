import LongTails.Proofs.SeparableLogisticPracticalScale
import LongTails.Proofs.SeparableLogisticLowerExecution
import LongTails.Proofs.SeparableLogisticMinority

namespace LongTails.Proofs.SeparableLogisticPracticalLower

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticPracticalScale SeparableLogisticExecution SeparableLogisticLowerExecution

lemma bounded_size {n c ε : ℝ} (hn : 1≤n) (hc : 0<c) (he : 0<ε) (he' : ε<Real.log 2)
    (hh : n≤512 ∨ 1/512≤ε) : samples n c ε≤8192 := by
  rcases hh with h|h
  · exact (min_le_left _ _).trans (h.trans (by norm_num))
  apply (sample_bounds hn hc he he').2.1.trans ((min_le_right _ _).trans _)
  apply (div_le_iff₀ he).mpr
  have hz : 2/ε≤(2:ℝ)^10 := (div_le_iff₀ he).mpr (by linarith only [h])
  have H := Real.log_le_log (by positivity) hz
  rw [Real.log_pow] at H
  linarith only [H,h,Real.log_two_lt_d9]

lemma hard {p : Params} (P : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε)
    (he : p.ε<Real.log 2) (hn₂ : 2≤(p.n:ℕ)) {η : ℝ} (hη : 0<η) (t : ℕ)
    (ht : t≤⌊scale p.n ((p.R/p.γ)^2) p.ε/2^40⌋₊) :
    ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let c := (p.R/p.γ)^2
  let n := (p.n:ℝ)
  let β := angular c
  let Δ := Real.log 2-p.ε
  let M := samples n c p.ε
  let S := scale n c p.ε
  have hn : 1≤n := by dsimp only [n]; exact_mod_cast p.n.pos
  have hc : 0<c := sq_pos_of_pos (div_pos hR hγ)
  have hβ := angular_range hc
  have dm : 0≤Δ := (sub_pos.mpr he).le
  have du : Δ≤1 := by dsimp only [Δ]; linarith only [Real.log_two_lt_d9,hε]
  have Sform : S=c*β*Δ*M := by dsimp only [S,scale,β,M,Δ]; rw [factor hc]
  have S' : S≤c*Δ*M := by
    rw [Sform]; gcongr
    · exact zero_le_one.trans (sample_bounds hn hc hε he).1
    · exact (mul_le_mul_of_nonneg_left hβ.2 hc.le).trans_eq (mul_one _)
  have MP : 0≤M := zero_le_one.trans (sample_bounds hn hc hε he).1
  have zero (h : t=0) : ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
    subst t; exact ⟨P,by simpa [loss_zero] using he⟩
  change t≤⌊S/2^40⌋₊ at ht
  by_cases lo : c≤2
  · have hS : S=0 := by dsimp only [S,scale]; rw [max_eq_left (sub_nonpos.mpr lo)]; ring
    rw [hS] at ht; norm_num at ht; exact zero ht
  have hβ' : β=1-2*(p.γ/p.R)^2 := by
    dsimp only [β]; rw [angular_eq (le_of_not_ge lo)]
    dsimp only [c]; field_simp
  by_cases high : 7*p.R≤10*p.γ
  · apply SeparableLogisticMinority.critical_at_budget P hε he hγ hR hη high t
    change t≤⌊(1-2*(p.γ/p.R)^2)*min n (max 1 ((1-2*(p.γ/p.R)^2)*Real.log (2/p.ε))/p.ε)/2^17⌋₊
    rw [←hβ']; change t≤⌊β*M/2^17⌋₊
    apply ht.trans (Nat.floor_mono _)
    have small : p.R/p.γ≤10/7 := (div_le_iff₀ hγ).mpr (by linarith only [high])
    have hcl : c≤3 := (pow_le_pow_left₀ (div_pos hR hγ).le small 2).trans (by norm_num)
    have H := mul_le_mul hcl du dm (by norm_num : (0:ℝ)≤3)
    have hB : 0≤β*M := mul_nonneg hβ.1 MP
    rw [Sform]; nlinarith only [mul_le_mul_of_nonneg_right H hB,hB]
  have hg : p.γ/p.R≤7/10 := (div_le_iff₀ hR).mpr (by linarith only [lt_of_not_ge high])
  by_cases rare : 512≤(p.n:ℕ) ∧ p.ε≤1/512
  · have hcomp : t≤⌊c*min n (Real.log (2/p.ε)/p.ε)/2^35⌋₊ := by
      apply ht.trans (Nat.floor_mono _)
      have H := mul_le_mul_of_nonneg_left (sample_bounds hn hc hε he).2.1 hc.le
      have HD := mul_le_mul_of_nonneg_right du (mul_nonneg hc.le MP)
      nlinarith only [S',H,HD,mul_nonneg hc.le MP]
    by_cases hs : p.γ/p.R≤1/8
    · apply instance_at_budget p hε he hγ ⟨P⟩ η hη t
      rw [ite_eq_left ⟨rare.1,rare.2,hs⟩]
      exact hcomp.trans (profile_floor (by positivity) hε rare.2 hR hγ)
    · exact SeparableLogisticMinority.at_budget P rare.1 hε he hγ hR (le_of_not_ge hs) hg hη t hcomp
  have hM : M≤8192 := bounded_size hn hc hε he (by
    by_cases hs : 512≤(p.n:ℕ)
    · exact Or.inr (le_of_not_ge fun h => rare ⟨hs,h⟩)
    · exact Or.inl (by dsimp only [n]; exact_mod_cast (le_of_not_ge hs)))
  have Sbound : S≤8192*(c*Δ) := S'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hM (mul_nonneg hc.le dm)])
  by_cases hs : p.γ/p.R≤1/8
  · apply instance_at_budget p hε he hγ ⟨P⟩ η hη t
    rw [ite_eq_right (show ¬(512≤(p.n:ℕ) ∧ p.ε≤1/512 ∧ p.γ/p.R≤1/8) from
      fun h => rare ⟨h.1,h.2.1⟩),ite_eq_left ⟨hn₂,hs⟩]
    apply ht.trans (Nat.floor_mono _)
    change S/2^40≤Δ*c/1048576
    nlinarith only [Sbound,mul_nonneg hc.le dm]
  · have r : p.R/p.γ≤8 := (div_le_iff₀ hγ).mpr (by
      have h := (lt_div_iff₀ hR).mp (lt_of_not_ge hs); linarith only [h])
    have hcc : c≤64 := (pow_le_pow_left₀ (div_pos hR hγ).le r 2).trans (by norm_num)
    have hS : S/2^40<1 := by nlinarith only [Sbound,mul_le_mul hcc du dm (by norm_num : (0:ℝ)≤64)]
    rw [Nat.floor_eq_zero.mpr hS] at ht
    exact zero (Nat.eq_zero_of_le_zero ht)

end LongTails.Proofs.SeparableLogisticPracticalLower
