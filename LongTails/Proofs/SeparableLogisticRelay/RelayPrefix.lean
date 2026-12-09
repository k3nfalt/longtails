import LongTails.Proofs.SeparableLogisticRelay.RelayScoreLip
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmAlgebra
namespace LogisticUniformCollision.RelayLip
open Replay LogisticUniformRelay Set
lemma update {f g:Frame} {w v:State} {D ρ B:ℝ} (GG:∀ i j,|gram f i j|≤1)
    (diff:∀ i j,|gram f i j-gram g i j|≤ρ) (last:∀ i,|scores f w i-scores g v i|≤D):
    ∀ i,|scores f (realStep B f w) i-scores g (realStep B g v) i|≤D+3*ρ+∑ j,|weights B f w j-weights B g v j|:=by
  intro i
  have term (j:Fin 3):|gram f i j*weights B f w j-gram g i j*weights B g v j|≤|weights B f w j-weights B g v j|+ρ:=by
    have :=product_change (GG i j) (show |weights B g v j|≤1 by rw [abs_of_nonneg (Reset.probabilities B g v j).1];exact (Reset.probabilities B g v j).2) (diff i j) (le_refl |weights B f w j-weights B g v j|)
    simpa only [one_mul] using this
  rw [physical,physical]
  have R:|∑ j,gram f i j*weights B f w j-∑ j,gram g i j*weights B g v j|≤(∑ j,|weights B f w j-weights B g v j|)+3*ρ:=by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum (fun j _=>term j)).trans_eq (by simp [Finset.sum_add_distrib])
  exact (diff_add (last i) R).trans_eq (by ring)
lemma through_time {f g:Frame} {w v:State} {D ρ B:ℝ} (rp:0≤ρ) (GG:∀ i j,|gram f i j|≤1)
    (diff:∀ i j,|gram f i j-gram g i j|≤ρ) (last:∀ i,|scores f w i-scores g v i|≤D)
    (j:ℕ) (jl:j≤3):
    let R:=fun (t:ℕ) i=>|Warm.r B f w t i-Warm.r B g v t i|
    ∀ i,|scores f (orbit B f w j) i-scores g (orbit B g v j) i|≤D+9*ρ+∑ t∈Finset.range 3,∑ i,R t i :=by
  intro R i
  have all (k:ℕ) (i:Fin 3):|scores f (orbit B f w k) i-scores g (orbit B g v k) i|≤D+3*(k:ℝ)*ρ+∑ t∈Finset.range k,∑ i,R t i:=by
    induction k generalizing i with
    | zero=>simpa [orbit] using last i
    | succ k ih=>
      have H:=update (B:=B) GG diff ih i
      have one (f:Frame) (w:State):orbit B f w (k+1)=realStep B f (orbit B f w k):=Function.iterate_succ_apply' ..
      rw [one,one,Finset.sum_range_succ,Nat.cast_succ]
      dsimp only [R,Warm.r] at *
      linarith only [H]
  have c:=mul_le_mul_of_nonneg_right (show (j:ℝ)≤3 by exact_mod_cast jl) rp
  have z:∑ t∈Finset.range j,∑ i,R t i≤∑ t∈Finset.range 3,∑ i,R t i:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono jl) (fun t _ _=>Finset.sum_nonneg (fun i _=>abs_nonneg _))
  nlinarith only [all j i,c,z]
end LogisticUniformCollision.RelayLip
