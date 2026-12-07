import LongTails.Proofs.EmpiricalLogisticNormalDrift

open Filter Set Topology
open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Setups.EmpiricalLogisticExcessGD (optimum excess regime belowThreshold)

open LongTails.Setups.EmpiricalLogisticExcessGDLower (Rows dataset logistic risk Certificate Compatible envelope)

namespace LongTails.Proofs.EmpiricalLogisticExcess

lemma scale_bounds {p : Params} (hp : regime p) :
    1 ≤ 1 / Real.sqrt p.ε ∧ 128 ≤ (p.n : ℝ) := by
  have he : p.ε < 1 := hp.2.1.trans (by linarith [Real.log_two_lt_d9])
  have h : 1 ≤ 1 / Real.sqrt p.ε := (le_div_iff₀ (Real.sqrt_pos.mpr hp.1)).mpr (by
    simp only [one_mul]; exact (Real.sqrt_le_one.mpr he.le))
  have hn := hp.2.2.2.1
  exact ⟨h, by linarith only [hn, Real.log_nonneg h]⟩

lemma endpoint_hard {p : Params} (hp : regime p) (hf : belowThreshold p) (η : ℝ) (T : ℕ) :
    ∃ D : Instance p, ∀ t ≤ T, p.ε < excess D.val ((SeparableLogisticExecution.stoppedStep
      D.val η)^[t] 0) := by
  classical
  obtain ⟨hg, hR, he⟩ := hf
  have hn := (scale_bounds hp).2
  have h₃ : 3 ≤ (p.n : ℕ) := by exact_mod_cast (show (3 : ℝ) ≤ p.n by linarith)
  let i₀ : Fin p.n := ⟨0, by omega⟩
  let i₁ : Fin p.n := ⟨1, by omega⟩
  let i₂ : Fin p.n := ⟨2, by omega⟩
  have h₀₁ : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₀, i₁] at this
  have h₂₀ : i₂ ≠ i₀ := fun h => by have := congrArg Fin.val h; simp [i₂, i₀] at this
  have h₂₁ : i₂ ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₂, i₁] at this
  let v : Point p := EuclideanSpace.single i₀ p.R
  have hv : ‖v‖ = p.R := by simp [v, abs_of_pos hR]
  let z : Rows p := fun i => (if i = i₀ then v else 0) - (if i = i₁ then v else 0)
  have hnorm : ‖z‖ = p.R := by
    apply le_antisymm ((pi_norm_le_iff_of_nonempty z).mpr ?_)
    · simpa [z, h₀₁, hv] using norm_le_pi_norm z i₀
    · intro i
      by_cases hi : i = i₀
      · subst i; simp [z, h₀₁, hv]
      · by_cases hj : i = i₁
        · subst i; simp [z, hi, hv]
        · simp [z, hi, hj, hR.le]
  let a : Fin p.n → ℝ := fun i => if i = i₂ then 1 else 0
  have ha : Certificate z a := by
    refine ⟨fun i => by dsimp [a]; split <;> positivity, by simp [a], ?_⟩
    simp [a, ite_smul, z, h₂₀, h₂₁]
  have hmargin := certificate_margin ha
  have hsum : ∑ i, z i = 0 := by simp [z, Finset.sum_sub_distrib]
  have hgrad : gradient (dataset z) 0 = 0 := by
    simp [gradient, ← Finset.smul_sum, hsum]
  have hopt : optimum (dataset z) = Real.log 2 := by
    refine le_antisymm ((optimum_le _ 0).trans_eq (loss_zero _)) (le_ciInf fun w => ?_)
    have h := SeparableLogisticInitialAccuracy.compare (dataset z) 0 w
    rw [hgrad, inner_zero_right, loss_zero] at h
    linarith
  let d := ((1 - 1/(p.n : ℝ))*Real.log 2 - p.ε)/2
  have hd : 0 < d := by dsimp [d]; linarith
  let s : Fin p.n → ℝ := fun i => if i = i₂ then 0 else -Real.log d
  have hs : Compatible z s := by
    refine ⟨a, ha, ?_⟩
    simp only [a, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, s]
    exact le_rfl
  have hlog : logistic (-Real.log d) ≤ d := by
    simp only [logistic, neg_neg, Real.exp_log hd]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + d by linarith)]
  have bound : risk (p := p) s ≤ Real.log 2 / p.n + d := by
    apply (div_le_iff₀ (npos p)).mpr
    have hh (i : Fin p.n) : logistic (s i) ≤ (if i = i₂ then Real.log 2 else 0) + d := by
      by_cases hi : i = i₂
      · simp [s, hi, logistic]; norm_num; linarith
      · simpa [s, hi] using hlog
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [add_mul, div_mul_cancel₀ _ (npos p).ne', mul_comm d]
    exact h
  have hex : p.ε < optimum (dataset z) - envelope z := by
    rw [hopt]
    have h := (envelope_le hs).trans bound
    dsimp only [d] at h
    rw [sub_mul, one_mul, one_div_mul_eq_div] at h he
    linarith
  obtain ⟨y, _, hRy, hmy, fail⟩ := local_failure z (hnorm ▸ hR) hmargin hex η T univ_mem
  refine ⟨⟨dataset y, hmy.trans hg.symm, hRy.trans ((radius_eq_norm _).trans hnorm)⟩, fail⟩

end LongTails.Proofs.EmpiricalLogisticExcess
