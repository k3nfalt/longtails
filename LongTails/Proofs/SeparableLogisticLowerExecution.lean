import LongTails.Proofs.SeparableLogisticNormalization
import LongTails.TemplateLowerBound
import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticHardInstance
import LongTails.Proofs.SeparableLogisticCoarseInstance
import LongTails.Proofs.SeparableLogisticCriticalLower

open MeasureTheory OracleTemplate
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticHardInstance
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticLowerExecution

noncomputable def exactOracle {p : Params} (D : Instance p) : Oracle (Point p) (Point p × Bool) where
  answer _ q _ := answer D.val q.2

lemma misses {p : Params} (D : Instance p) (η : ℝ) (b : Fin 1 → ℕ)
    (hf : p.ε < loss D.val ((stoppedStep D.val η)^[b 0] 0)) :
    let O := exactOracle D
    let A := gd p η
    let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
    ¬ spec.successful p D out ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have hb : b = fun _ => b 0 := funext fun i => by fin_cases i; rfl
  have hO : spec.admissible p D (exactOracle D) := fun _ _ _ => rfl
  dsimp only
  intro hh
  change ∀ᵐ s ∂((gd p η).law : Measure _).prod ((exactOracle D).law : Measure _),
    loss D.val (execute (exactOracle D) (gd p η) b s.1 s.2) ≤ p.ε at hh
  obtain ⟨s,hs⟩ := hh.exists
  change loss D.val (execute (exactOracle D) (gd p η) b s.1 s.2) ≤ p.ε at hs
  rw [hb] at hs
  have he := congrArg (loss D.val) (execute_stopped p D η _ hO (b 0) s.1 s.2)
  exact hf.not_ge (he.symm.le.trans hs)

lemma profile_floor {n ε R γ : ℝ} (hn : 0 ≤ n) (hε : 0 < ε) (he : ε ≤ 1/512)
    (hR : 0 < R) (hγ : 0 < γ) :
    ⌊(R/γ)^2*min n (Real.log (2/ε)/ε)/2^35⌋₊ ≤
      ⌊min n (Real.log (1/(16*ε))/ε)/(17179869184*(γ/R)^2)⌋₊ := by
  have hlog : Real.log (2/ε) ≤ 2*Real.log (1/(16*ε)) := by
    change Real.log (2/ε) ≤ ((2:ℕ):ℝ)*_
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [div_pow,one_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right he hε.le]
  have hmin : min n (Real.log (2/ε)/ε) ≤ 2*min n (Real.log (1/(16*ε))/ε) := by
    by_cases h : n ≤ Real.log (1/(16*ε))/ε
    · rw [min_eq_left h]
      linarith only [min_le_left n (Real.log (2/ε)/ε),hn]
    · rw [min_eq_right (le_of_not_ge h)]
      exact (min_le_right _ _).trans (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog hε.le)
  apply Nat.floor_le_floor
  rw [show (R/γ)^2=1/(γ/R)^2 by field_simp]
  have hg : 0 < (γ/R)^2 := by positivity
  field_simp
  rw [mul_comm ε 16]
  linarith

lemma instance_at_budget (p : Params) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hγ : 0 < p.γ) (hI : Nonempty (Instance p)) (η : ℝ) (hη : 0 < η) (t : ℕ)
    (ht : t ≤ if 512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512 ∧ p.γ/p.R ≤ 1/8 then
      ⌊min (p.n : ℝ) (Real.log (1/(16*p.ε))/p.ε)/(17179869184*(p.γ/p.R)^2)⌋₊
      else if 2 ≤ (p.n : ℕ) ∧ p.γ/p.R ≤ 1/8 then
        ⌊(Real.log 2-p.ε)*(p.R/p.γ)^2/1048576⌋₊
      else if 2 ≤ (p.n : ℕ) ∧ (p.n : ℝ)*p.ε < Real.log 2 ∧ 2*(p.γ/p.R)^2 ≤ 1 then
        ⌊((p.n : ℝ)-1)*(1-2*(p.γ/p.R)^2)/2⌋₊ else 0) :
    ∃ D : Instance p, p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  obtain ⟨I⟩ := hI
  split at ht
  next h =>
    obtain ⟨hn,hacc,hr⟩ := h
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hγ
    obtain ⟨D,hD⟩ := exists_hard p hn hε hacc hR hγ hr
    refine ⟨D,hD η hη t ((Nat.cast_le.mpr ht).trans (Nat.floor_le ?_))⟩
    have hL : 0 ≤ Real.log (1/(16*p.ε)) := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]; linarith)
    exact div_nonneg (le_min (by positivity) (div_nonneg hL hε.le)) (by positivity)
  next _ =>
    split at ht
    next h =>
      obtain ⟨hn,hr⟩ := h
      obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hγ
      apply LongTails.Proofs.SeparableLogisticCoarseInstance.exists_coarse p hn hγ hR hr he hε η hη t
      have hδ := sub_pos.mpr he
      exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
    next _ =>
      split at ht
      next h =>
        obtain ⟨hn,hs,hg⟩ := h
        obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hγ
        let k := (p.n : ℕ)-1
        let B := η*p.R^2/(p.n : ℝ)
        have hn' : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
        have hk : 0 < k := by dsimp [k]; omega
        have hk' : k+1=(p.n : ℕ) := by dsimp [k]; omega
        have hkr : (k : ℝ)=(p.n : ℝ)-1 := by dsimp only [k]; rw [Nat.cast_sub p.n.pos,Nat.cast_one]
        have hT : (t : ℝ) ≤ k*(1-2*(p.γ/p.R)^2)/2 := by
          rw [hkr]
          have htwo : 2 ≤ (p.n : ℝ) := by exact_mod_cast hn
          exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hg)) (by norm_num)))
        obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticCriticalLower.rare_delay hk hk'
          (div_pos hγ hR) hg hR (by field_simp) (show 0 < B by dsimp [B]; positivity) he hs t hT
        have hrate : B*(p.n : ℝ)/p.R^2=η := by dsimp only [B]; field_simp
        refine ⟨D,?_⟩
        simpa only [hrate] using hD t le_rfl
      next _ =>
        obtain rfl : t=0 := by omega
        exact ⟨I,by simpa only [Function.iterate_zero_apply,loss_zero] using he⟩

end LongTails.Proofs.SeparableLogisticLowerExecution
