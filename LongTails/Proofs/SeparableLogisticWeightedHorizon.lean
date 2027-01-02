import LongTails.Proofs.SeparableLogisticAttenuatedDuration
import LongTails.Proofs.SeparableLogisticLiftedInverse
import LongTails.Proofs.SeparableLogisticFiringDistribution
import LongTails.Proofs.SeparableLogisticEmpiricalEmbedding
import LongTails.Proofs.SeparableLogisticWeightedParameters
import LongTails.Proofs.SeparableLogisticModerateHorizon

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
open LongTails.Proofs.SeparableLogisticSquare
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
