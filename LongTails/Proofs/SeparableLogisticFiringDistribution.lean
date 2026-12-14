import LongTails.Proofs.SeparableLogisticRelayGeometry
import LongTails.Proofs.SeparableLogisticChainDistribution
import Mathlib.Algebra.Order.Chebyshev

namespace LongTails.Proofs.SeparableLogisticLevelOccupancy

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticTraceMoments
open LongTails.Proofs.SeparableLogisticChainMass

variable {k : ℕ}

def hits {F : Model k} (x : ℕ → Node F) (T : ℕ) (j : Fin (k+1)) :=
  (Finset.range T).filter (fun t => (active x t).1.val=j.val)

lemma raw_pos (F : Model k) (x : ℕ → Node F) (t : ℕ) (hm : Move F (x t) (x (t+1))) :
    F.b*F.w (active x t).1/8 ≤ mass F (x (t+1)) (active x t) := by
  have h : F.b*F.w (active x t).1/4 ≤ (x t).Y (active x t) := amplitude F.env (x t).state hm.chosen
  linarith only [h,hm.lower]

lemma root_load (F : Model k) (x : ℕ → Node F) (t : ℕ) (hm : Move F (x t) (x (t+1)))
    (hr : root F x t) : 1/2 ≤ load F x t := by
  have h : F.w (active x t).1 ≤ (x t).Y (active x t) := hr.1
  rw [load,le_div_iff₀ (F.wp _)]
  linarith only [h,hm.lower]

lemma gross (F : Model k) (x : ℕ → Node F) (T : ℕ) (j : Fin (k+1))
    (hm : ∀ t < T,Move F (x t) (x (t+1))) :
    total F x T (j,true) ≤ (∑ t ∈ hits x T j,load F x t)*F.w j+T := by
  let q := fun t => mass F (x (t+1))
  have hmin (i : Site k) : F.M ≤ F.w i.1 := F.env.base _
  have hsub (t : ℕ) (ht : t < T) : q t (j,true) ≤ (if (active x t).1.val=j.val then load F x t*F.w j else 0)+1 := by
    have hcold (hi : (j,true) ≠ active x t) : q t (j,true) ≤ 1 := by
      apply ((hm t ht).cold (j,true) hi).trans
      apply (div_le_one (pow_pos (F.wp j) 8)).mpr
      exact one_le_pow₀ (by linarith [F.hM,hmin (j,true)])
    by_cases hi : (j,true)=active x t
    · have hlev : (active x t).1=j := hi ▸ rfl
      rw [ite_eq_left (congrArg Fin.val hlev),load,hlev,div_mul_cancel₀ _ (F.wp j).ne',← hi]
      dsimp only [q]; linarith
    · split
      · exact (hcold hi).trans (le_add_of_nonneg_left (mul_nonneg (div_nonneg (mass_pos F _ _).le (F.wp _).le : 0 ≤ load F x t) (F.wp j).le))
      · linarith only [hcold hi]
  have hsum := Finset.sum_le_sum (s := Finset.range T) fun t ht => hsub t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_mul] at hsum
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hsum
  exact hsum

end LongTails.Proofs.SeparableLogisticLevelOccupancy

namespace LongTails.Proofs.SeparableLogisticLeafMoment

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticCutEnvelope
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticTraceMoments
open LongTails.Proofs.SeparableLogisticLevelOccupancy
open LongTails.Proofs.SeparableLogisticChainMass
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticDistanceKernel

variable {k : ℕ}

lemma root_score (F : Model k) (x : ℕ → Node F) (t : ℕ) (j : Fin (k+1)) (hj : (active x t).1=j)
    (hm : Move F (x t) (x (t+1))) :
    load F x t ≤ 4*potential F.π F.w (x t).Y j := by
  let a := active x t
  have h := (terminal_cap F.env (x t).state F.π (fun i => (F.hp i).le) a).1
  rw [← hj,load,potential,mul_div_assoc',div_le_div_iff₀ (F.wp _) (mul_pos (F.hp _) (F.wp _))]
  have hu := mul_le_mul_of_nonneg_right hm.upper (F.hp a.1).le
  nlinarith only [mul_le_mul_of_nonneg_right h (F.wp a.1).le,mul_le_mul_of_nonneg_right hu (F.wp a.1).le]

end LongTails.Proofs.SeparableLogisticLeafMoment

namespace LongTails.Proofs.SeparableLogisticNominalHorizon

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticTraceMoments
open LongTails.Proofs.SeparableLogisticLevelOccupancy
open LongTails.Proofs.SeparableLogisticChainMass
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticLevelCut

variable {k : ℕ}

lemma initial_tail (F : Model k) (D : ℝ) (j : Fin (k+1)) (hj : 0 < j.val) :
    potential F.π F.w (SeparableLogisticInitialCharge.start F D) j ≤ 96 := by
  have hne : j ≠ 0 := fun h => by rw [h] at hj; exact (Nat.lt_irrefl 0 hj)
  rw [potential,SeparableLogisticInitialCharge.tail_value,ite_eq_right hne,add_zero,div_le_iff₀ (mul_pos (F.hp j) (F.wp j))]
  have h := weight_total (M := F.M) j (by linarith [F.hM]) F.π (fun i => (F.hp i).le) F.ratio
  change (∑ i ∈ tail j,F.π i.1*F.w i.1) ≤ 96*F.π j*F.w j at h
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ F.b/2 by linarith [F.hb])
  nlinarith only [h₁,mul_le_mul_of_nonneg_right (show F.b/2 ≤ 1 by linarith [F.small]) (mul_nonneg (F.hp j).le (F.wp j).le)]

end LongTails.Proofs.SeparableLogisticNominalHorizon
