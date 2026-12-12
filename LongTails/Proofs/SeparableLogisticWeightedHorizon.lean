import LongTails.Proofs.SeparableLogisticAttenuatedDuration
import LongTails.Proofs.SeparableLogisticLiftedInverse
import LongTails.Proofs.SeparableLogisticFiringDistribution
import LongTails.Proofs.SeparableLogisticEmpiricalEmbedding
import LongTails.Proofs.SeparableLogisticWeightedParameters
import LongTails.Proofs.SeparableLogisticPolynomialModerate

namespace LongTails.Proofs.SeparableLogisticReservoirTrace

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticChainMass
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticSampleCounts
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticFullOrbit
open LongTails.Proofs.SeparableLogisticPackedCounts
open LongTails.Proofs.SeparableLogisticReplayRange
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace

set_option exponentiation.threshold 2048

variable {k : ℕ}

lemma start_energy (F : Model k) (D : ℝ) (hD : 0 ≤ D) (v : Node F)
    (hv : v.Y=SeparableLogisticInitialCharge.start F D) (hπ : (∑ i : Site k,F.π i.1)=1) :
    energy F v ≤ D+F.w 0 := by
  have hw (i : Fin (k+1)) : F.w i ≤ F.w 0 := by
    rw [Frame.w,compare_size F.M 0 i (Fin.zero_le _)]
    exact le_mul_of_one_le_right (F.wp _).le (one_le_pow₀ (by norm_num))
  calc
    _ ≤ ∑ i : Site k,F.π i.1*(D+F.w 0) := by
      apply Finset.sum_le_sum; intro i _
      apply mul_le_mul_of_nonneg_left _ (F.hp _).le
      rw [hv,SeparableLogisticInitialCharge.start]
      have hh := mul_le_mul_of_nonneg_right (show F.b ≤ 1 by linarith [F.small]) (F.wp i.1).le
      split <;> linarith [hw i.1,F.wp i.1]
    _ = _ := by rw [← Finset.sum_mul,hπ,one_mul]

lemma linear_accuracy {ε H : ℝ} (hH : 1≤H) (hε : ε*H^2=1) : ε*H≤1 := by
  have hp : 0<H := by linarith
  apply (mul_le_mul_iff_of_pos_right hp).mp
  nlinarith only [hε,hH]

end LongTails.Proofs.SeparableLogisticReservoirTrace

namespace LongTails.Proofs.SeparableLogisticShortStep

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticTwoTypeHorizon
open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticRareScalar
open LongTails.Proofs.SeparableLogisticActiveData

open LongTails.Proofs.SeparableLogisticModerateHorizon

lemma hard {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ)) {g B : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1/8) (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B)
    (hε : 0 < p.ε) (he : p.ε < Real.log 2) (hnε : (p.n:ℝ)*p.ε ≤ 1/16) (T : ℕ)
    (hbudget : ((p.n:ℝ)*p.ε)*(T:ℝ)*(B*g^2) ≤ 1/4096) :
    ∃ I : Instance p, ∀ j ≤ T,p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  apply linear_horizon hk hn hg hg' hR hγ hB hε he T
  nlinarith only [hnε,hbudget]

lemma below {p : Params} {g H η Z : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1/8)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hH : 16 ≤ H) (hn : 2 ≤ (p.n : ℕ))
    (hnH : (p.n:ℝ) ≤ H) (hε : 0 < p.ε) (he : p.ε < Real.log 2) (hscale : p.ε*H^2=1)
    (hZ : H ≤ Z) (hstep : η*p.R^2 ≤ Z) :
    ∃ I : Instance p, ∀ j ≤ ⌊H^2/(4096*g^2*Z)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let T := ⌊H^2/(4096*g^2*Z)⌋₊
  by_cases ht : T=0
  · refine ⟨P,fun j hj => ?_⟩
    change j ≤ T at hj
    have h : j=0 := by omega
    simpa only [h,Function.iterate_zero_apply,loss_zero] using he
  let B := η*p.R^2/(p.n:ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hB' : B*(p.n:ℝ)=η*p.R^2 := div_mul_cancel₀ _ (by positivity)
  have hHp : 0 < H := by linarith
  have hZp := hHp.trans_le hZ
  have hT' : (T:ℝ) ≤ H^2/(4096*g^2*Z) := Nat.floor_le (by positivity)
  have hlo := (le_div_iff₀ (show 0 < 4096*g^2*Z by positivity)).mp hT'
  have hεH : p.ε*H=1/H := (eq_div_iff hHp.ne').mpr (by linarith only [hscale])
  have hnε := mul_le_mul_of_nonneg_right hnH hε.le
  have hs : (p.n:ℝ)*p.ε ≤ 1/16 := by
    have hinv := one_div_le_one_div_of_le (show (0:ℝ)<16 by norm_num) hH
    linarith only [hnε,hεH,hinv]
  have hk : 0 < (p.n:ℕ)-1 := by omega
  have hkn : ((p.n:ℕ)-1:ℕ)+1=p.n := by omega
  obtain ⟨I,hI⟩ := hard hk hkn hg hg' hR hγ hB hε he hs T (by
    have h₁ := mul_le_mul_of_nonneg_right (hB'.le.trans hstep) (mul_nonneg hε.le (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg g)))
    have h₂ := mul_le_mul_of_nonneg_right hlo hε.le
    nlinarith only [h₁,h₂,hscale])
  have heq : B*(p.n:ℝ)/p.R^2=η := by rw [hB']; field_simp
  exact ⟨I,by simpa only [heq] using hI⟩

lemma at_scale {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1/8)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hH : 16 ≤ H) (hn : 2 ≤ (p.n : ℕ))
    (hnH : (p.n:ℝ) ≤ H) (hε : 0 < p.ε) (he : p.ε < Real.log 2) (hscale : p.ε*H^2=1)
    (hstep : η*p.R^2 ≤ H) :
    ∃ I : Instance p, ∀ j ≤ ⌊H/(4096*g^2)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  have hHp : 0 < H := by linarith
  have hr : H^2/(4096*g^2*H)=H/(4096*g^2) := by field_simp
  simpa only [hr] using below P hg hg' hR hγ hη hH hn hnH hε he hscale le_rfl hstep

end LongTails.Proofs.SeparableLogisticShortStep
