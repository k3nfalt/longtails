import LongTails.Algorithms.EmpiricalLogisticExcessGD
import LongTails.Proofs.EmpiricalLogisticEndpoint
import LongTails.Proofs.SeparableLogisticFineProfile
import LongTails.Proofs.SeparableLogisticUpperExecution

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Setups.EmpiricalLogisticExcessGD (optimum excess regime)
open LongTails.Algorithms.EmpiricalLogisticExcessGD (stepSize)
open LongTails.Proofs.SeparableLogisticExecution (step stoppedStep)

open LongTails.Setups.EmpiricalLogisticExcessGDLower (Rows dataset logistic risk Certificate Compatible envelope)

namespace LongTails.Proofs.EmpiricalLogisticExcess

lemma stopped_later {p : Params} (D : Data p) (η : ℝ) {k K : ℕ} (hk : k ≤ K)
    (h : loss D ((stoppedStep D η)^[k] 0) ≤ p.ε) :
    loss D ((stoppedStep D η)^[K] 0) ≤ p.ε := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed (by simp [stoppedStep, h])]
  exact h

lemma positive_upper {p : Params} (D : Instance p) (hp : regime p) (hg : 0 < p.γ) :
    let H := 1 / Real.sqrt p.ε
    let M := Real.log (2/p.ε) / p.ε
    let Δ := Real.log 2 - p.ε
    let K := ⌈2^17 * (p.R/p.γ)^2 * Δ * min (max (p.n : ℝ) H) M⌉₊
    excess D.val ((stoppedStep D.val (stepSize p))^[K] 0) ≤ p.ε := by
  obtain ⟨hR, _⟩ := SeparableLogisticNormalization.rows_scaled D hg
  let H := 1 / Real.sqrt p.ε
  let M := Real.log (2/p.ε) / p.ε
  let c := (p.R/p.γ)^2
  let Δ := Real.log 2 - p.ε
  let A := min (max (p.n : ℝ) H) M
  have h₁ : 1 ≤ M := by
    apply (le_div_iff₀ hp.1).mpr
    rw [one_mul]
    apply hp.2.1.le.trans
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hp.1).mpr
    linarith only [hp.2.1, Real.log_two_lt_d9]
  have hA : 1 ≤ A := le_min ((scale_bounds hp).1.trans (le_max_right ..)) h₁
  have hd : 0 < Δ := sub_pos.mpr hp.2.1
  have hc : 0 < c := sq_pos_of_pos (div_pos hR hg)
  change loss D.val _ - optimum D.val ≤ p.ε
  rw [positive_optimum _ (D.property.1.trans_gt hg), sub_zero]
  change loss D.val ((stoppedStep D.val (stepSize p))^[⌈2^17*c*Δ*A⌉₊] 0) ≤ p.ε
  by_cases near : Δ ≤ 1/32
  · rw [stepSize, ite_eq_right hg.ne', ite_eq_left near]
    apply SeparableLogisticExecution.stopped_reaches _ _ _ (SeparableLogisticInitialAccuracy.near_horizon D hg hp.2.1 near)
    apply Nat.ceil_mono
    change 1024 * c * Δ ≤ _
    calc
      _ ≤ 2^17 * c * Δ := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hA
  · rw [stepSize, ite_eq_right hg.ne', ite_eq_right near]
    have h := SeparableLogisticUpperExecution.succeeds D hp.1 hg
    rw [ite_eq_right hp.2.1.not_ge] at h
    apply stopped_later _ _ (Nat.ceil_mono _) h
    change 2144*c*A ≤ _
    apply mul_le_mul_of_nonneg_right _ (by linarith only [hA])
    have ht : 2144 ≤ (2:ℝ)^17 * Δ := by norm_num; linarith only [lt_of_not_ge near]
    simpa only [mul_right_comm (2^17 : ℝ) Δ c] using mul_le_mul_of_nonneg_right ht hc.le

set_option exponentiation.threshold 20000 in
lemma positive_lower {p : Params} (P : Instance p) (hp : regime p) (hg : 0 < p.γ)
    (η : ℝ) (hη : 0 < η) (t : ℕ) :
    let H := 1 / Real.sqrt p.ε
    let M := Real.log (2/p.ε) / p.ε
    let c := (p.R/p.γ)^2
    let Δ := Real.log 2 - p.ε
    t ≤ (if (p.n : ℝ) < H then ⌊c*H/2^18000⌋₊ else ⌊c*Δ*min (p.n : ℝ) M/2^35⌋₊) →
      ∃ D : Instance p, p.ε < excess D.val ((stoppedStep D.val η)^[t] 0) := by
  let H := 1 / Real.sqrt p.ε
  let M := Real.log (2/p.ε)/p.ε
  let c := (p.R/p.γ)^2
  let Δ := Real.log 2-p.ε
  let g := p.γ/p.R
  have hR := (SeparableLogisticNormalization.rows_scaled P hg).1
  have hgp : 0 < g := div_pos hg hR
  have cp : 0 < c := sq_pos_of_pos (div_pos hR hg)
  have he := hp.1
  have hb := hp.2.1
  have hH : 1 ≤ H := (scale_bounds hp).1
  have hlog := Real.log_nonneg hH
  have hC : 2^76*(1+Real.log H)^3 ≤ c := hp.2.2.2.2.resolve_left hg.ne'
  have hlarge : 64 ≤ c := by
    apply le_trans _ hC
    calc
      (64:ℝ) ≤ 2^76 := by norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith) )
  have hcg : c = 1/g^2 := by dsimp [c, g]; field_simp
  have hg₈ : g ≤ 1/8 := by
    have h := (le_div_iff₀ (sq_pos_of_pos hgp)).mp (hcg ▸ hlarge)
    nlinarith only [h, sq_nonneg (g - 1/8), hgp]
  have hγ : p.R*g = p.γ := by dsimp [g]; field_simp
  have hn : 128*(1+Real.log H) ≤ p.n := hp.2.2.2.1
  have hn₂ : 2 ≤ (p.n : ℕ) := by exact_mod_cast (show (2:ℝ) ≤ p.n by linarith only [(scale_bounds hp).2])
  have hm₀ : 0 ≤ M := div_nonneg (Real.log_nonneg ((le_div_iff₀ he).mpr
    (by linarith only [hb, Real.log_two_lt_d9]))) he.le
  have dpos : 0 ≤ Δ := (sub_pos.mpr hb).le
  have dlt : Δ ≤ 1 := by dsimp [Δ]; linarith only [he, Real.log_two_lt_d9]
  change t ≤ (if (p.n : ℝ) < H then ⌊c*H/2^18000⌋₊ else ⌊c*Δ*min (p.n : ℝ) M/2^35⌋₊) → _
  intro ht
  suffices ∃ D : Instance p, p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) by
    obtain ⟨D, h⟩ := this
    exact ⟨D, by simpa [excess, positive_optimum _ (D.property.1.trans_gt hg)] using h⟩
  by_cases small : (p.n : ℝ) < H
  · rw [ite_eq_left small] at ht
    have hs : p.ε*H^2 = 1 := by dsimp [H]; rw [div_pow, one_pow, Real.sq_sqrt he.le]; field_simp
    have hf : t ≤ ⌊H/(2^18000*g^2)⌋₊ := by
      rwa [← show c * H / 2^18000 = H/(2^18000*g^2) by rw [hcg]; ring]
    rcases le_total H ((2:ℝ)^16384) with h | h
    · exact SeparableLogisticFineProfile.small_at P hgp hR hγ hη he hb hs small.le hn h t hf
    · obtain ⟨D, hD⟩ := SeparableLogisticFineProfile.dense P hgp (by linarith only [hg₈])
        hR hγ hη he hb hs small.le hn h (hcg ▸ hC)
      exact ⟨D, hD t hf⟩
  · rw [ite_eq_right small] at ht
    apply SeparableLogisticLowerExecution.instance_at_budget p he hb hg ⟨P⟩ η hη t
    by_cases rare : 512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512
    · rw [ite_eq_left ⟨rare.1, rare.2, hg₈⟩]
      apply ht.trans ((Nat.floor_mono _).trans (SeparableLogisticLowerExecution.profile_floor
        (by positivity) he rare.2 hR hg))
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (le_min (by positivity) hm₀)
      exact mul_le_of_le_one_right cp.le dlt
    · rw [ite_eq_right (fun h => rare ⟨h.1, h.2.1⟩), ite_eq_left ⟨hn₂, hg₈⟩]
      have hbound : min (p.n : ℝ) M ≤ 8192 := by
        by_cases hcount : (p.n : ℕ) < 512
        · exact (min_le_left ..).trans (by exact_mod_cast (show (p.n:ℕ) ≤ 8192 by omega))
        · have hacc : 1/512 < p.ε := lt_of_not_ge fun hh => rare ⟨by omega, hh⟩
          have hs : 2/p.ε ≤ (2:ℝ)^10 := (div_le_iff₀ he).mpr (by norm_num; linarith)
          have hl := Real.log_le_log (div_pos (by norm_num) he) hs
          rw [Real.log_pow] at hl
          apply (min_le_right ..).trans ((div_le_iff₀ he).mpr _)
          linarith only [hl, Real.log_two_lt_d9, hacc]
      apply ht.trans (Nat.floor_mono _)
      change c * Δ * min (p.n : ℝ) M / 2^35 ≤ Δ*c/1048576
      have h := mul_le_mul_of_nonneg_left hbound (mul_nonneg cp.le dpos)
      nlinarith only [h, mul_nonneg cp.le dpos]

end LongTails.Proofs.EmpiricalLogisticExcess
