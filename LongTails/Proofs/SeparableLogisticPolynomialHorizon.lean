import LongTails.Proofs.SeparableLogisticPolynomialCoupling
import LongTails.Proofs.SeparableLogisticPolynomialModerate

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticPairFrame
open LongTails.Proofs.SeparableLogisticPairData
open LongTails.Proofs.SeparableLogisticPairParameters
open LongTails.Proofs.SeparableLogisticPairSchedule
open LongTails.Proofs.SeparableLogisticPolynomialTrace
open LongTails.Proofs.SeparableLogisticPolynomialCoupling
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticRepeatedExecution
open LongTails.Proofs.SeparableLogisticActiveData
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPolynomialHorizon

lemma large {R γ ε g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^128) (hR : 0 < R) (hγ : R*g=γ)
    (hB : 1 ≤ B*g^11) (he : ε < Real.log 2) (hε : ε ≤ g^17/65536) :
    ∃ I : Instance (params R γ ε),∀ j ≤ (turns g)^4, ε <
      loss I.val ((stoppedStep I.val (B*10/R^2))^[j] 0) := by
  obtain ⟨P,hp,hP,walk⟩ := witness hg hg' hB
  let D := LongTails.Proofs.SeparableLogisticPairData.data R γ ε g P
  let I := realInstance (ε := ε) hg (by linarith) hR hγ P hp hP
  let x := fun i : Fin 10 => LongTails.Proofs.SeparableLogisticPairData.row g P (index.symm i)
  have hr (i : Fin 10) : signed D i=R • x i := signed_at _ _ _ _ _ i
  have hpath (t : ℕ) : (step D (B*10/R^2))^[t] 0=(B/R) • point x B t :=
    path_scaled D x hR.ne' hr B t
  have hlen : (turns g)^4 ≤ (nested (turns g) levels).length :=
    size_le_length (turns g) levels (by decide)
  have hfail (j : ℕ) (hj : j ≤ (turns g)^4) : ε < loss D ((step D (B*10/R^2))^[j] 0) := by
    cases j with
    | zero => simpa only [Function.iterate_zero_apply,loss_zero] using he
    | succ t =>
      obtain ⟨i,hi⟩ := coupled hg hg' hB P hp hP walk t (by omega)
      let k := index (.inl i)
      let w := (B/R) • point x B (t+1)
      have hscore : ⟪w,signed D k⟫=B*scores g B P t (.inl i) := by
        rw [show ⟪w,signed D k⟫=_ from score_scaled D x hR.ne' hr B _ k]
        simp only [scores,x,k,Equiv.symm_apply_apply]
        rfl
      have hh := row_loss D w k
      have hh' : Real.sigmoid (-(B*scores g B P t (.inl i)))/10 ≤ loss D w :=
        (congrArg (fun v : ℝ => Real.sigmoid (-v)/10) hscore).symm.le.trans hh
      rw [hpath]
      apply lt_of_lt_of_le _ hh'
      have hε' : ε < cut g/40 := by
        have ha := pow_le_pow_of_le_one hg.le (show g ≤ 1 by linarith) (show 1 ≤ 9 by decide)
        norm_num at ha
        have hm := mul_le_mul_of_nonneg_right (ha.trans hg') (pow_nonneg hg.le 8)
        dsimp only [cut]
        nlinarith only [hm,hε,pow_pos hg 8]
      linarith
  refine ⟨I,?_⟩
  intro j hj
  change ε < loss D ((stoppedStep D _)^[j] 0)
  rw [stopped_of_miss D _ j (fun k hk => hfail _ (by omega))]
  exact hfail _ hj

lemma hard {p : Params} (hn : 10 ∣ (p.n : ℕ)) {g η : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^128)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (he : p.ε < Real.log 2)
    (hε : 0 < p.ε) (htarget : p.ε ≤ g^17/65536) :
    ∃ I : Instance p,∀ j ≤ (turns g)^4,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let p₀ := params p.R p.γ p.ε
  let B := η*p.R^2/10
  have hB : 0 < B := by dsimp only [B]; positivity
  have hβ : B*10/p.R^2=η := by dsimp only [B]; field_simp
  have haux : ∃ I : Instance p₀, ∀ j ≤ (turns g)^4,
      p.ε < loss I.val ((stoppedStep I.val (B*10/p.R^2))^[j] 0) := by
    by_cases h : 1 ≤ B*g^11
    · exact large hg hg' hR hγ h he htarget
    · have ht := horizon hg (by linarith)
      have hs : (turns g)^4 ≤ (nested (turns g) levels).length := size_le_length (turns g) levels (by decide)
      apply LongTails.Proofs.SeparableLogisticPolynomialModerate.polynomial (p := p₀) rfl hg (by linarith)
        hR hγ hB (le_of_not_ge h) hε htarget he ((turns g)^4)
      have hr : ((turns g)^4 : ℕ) ≤ (nested (turns g) levels).length+1 := by omega
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (pow_nonneg hg.le 8)).trans ht
  rw [hβ] at haux
  obtain ⟨D,hD⟩ := haux
  obtain ⟨m,hm⟩ := hn
  have hm' : 0 < m := by have := p.n.pos; omega
  let e : Fin p₀.n × Fin m ≃ Fin p.n := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin]; exact hm.symm)
  obtain ⟨I,hI⟩ := repeat_instance (p := p₀) e hm' (by change 0 < p.γ; rw [← hγ]; positivity) rfl rfl rfl D η
  exact ⟨I,fun j hj => (hD j hj).trans_eq (hI j).symm⟩

end LongTails.Proofs.SeparableLogisticPolynomialHorizon
