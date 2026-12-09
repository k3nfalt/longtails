import LongTails.Proofs.SeparableLogisticRelay.RelayChange
import LongTails.Proofs.SeparableLogisticRelay.RelayGhostSecant
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmAlgebra
import LongTails.Proofs.SeparableLogisticRelay.RelayReset
namespace LogisticUniformCollision
namespace RelayLip
open Replay LogisticUniformRelay
noncomputable def scores (f:Frame) (w:State):Fin 3→ℝ:=![w.first,w.second f,w.third f]
noncomputable def gram (f:Frame):Fin 3→Fin 3→ℝ:=![![1,-f.a,-f.b],![-f.a,1,f.d],![-f.b,f.d,f.z]]
lemma physical (f:Frame) (B:ℝ) (w:State) (i:Fin 3):
    scores f (realStep B f w) i=scores f w i+∑ j,gram f i j*weights B f w j :=by
  fin_cases i <;> simp [scores,gram,realStep,State.add,State.first,State.second,State.third,Frame.a,Frame.b,Frame.K,Frame.d,Frame.z,Fin.sum_univ_succ] <;> ring
lemma gates (f:Frame) (B:ℝ) (w:State) (i:Fin 3):weights B f w i=Real.sigmoid (-(B*scores f w i)):=by fin_cases i <;> rfl
lemma score_step {f g:Frame} {w v:State} {D ρ ν B:ℝ} (b:0≤B) (_dp:0≤D) (_rp:0≤ρ) (np:0≤ν)
    (GG:∀ i j,|gram f i j|≤1) (diff:∀ i j,|gram f i j-gram g i j|≤ρ)
    (last:∀ i,|scores f w i-scores g v i|≤D)
    (hotcold:∀ i,(weights B f w i≤ν ∧ weights B g v i≤ν) ∨
        (1-weights B f w i≤ν ∧ 1-weights B g v i≤ν)):
    ∀ i,|scores f (realStep B f w) i-scores g (realStep B g v) i|≤(1+3*B*ν)*D+3*ρ:=by
  have lip (i:Fin 3):|weights B f w i-weights B g v i|≤ν*(B*D):=by
    have ht:=hotcold i;rw [gates,gates] at ht ⊢
    have eq:|-(B*scores f w i)- -(B*scores g v i)|=B*|scores f w i-scores g v i|:=by
      rw [show -(B*scores f w i)- -(B*scores g v i)= -(B*(scores f w i-scores g v i)) by ring,abs_neg,abs_mul,abs_of_nonneg b]
    have tr:|Real.sigmoid (-(B*scores f w i))-Real.sigmoid (-(B*scores g v i))|≤ν*|-(B*scores f w i)- -(B*scores g v i)|:=by
      rcases ht with ⟨p,q⟩|⟨p,q⟩
      · exact cold_gate p q
      · exact hot_gate p q
    rw [eq] at tr;exact tr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (last i) b) np)
  intro i
  have term (j:Fin 3):|gram f i j*weights B f w j-gram g i j*weights B g v j|≤1*(ν*(B*D))+1*ρ:=by
    apply product_change (GG i j) _ (diff i j) (lip j)
    rw [abs_of_nonneg (Reset.probabilities B g v j).1]
    exact (Reset.probabilities B g v j).2
  rw [physical,physical]
  have S:|∑ j,gram f i j*weights B f w j-∑ j,gram g i j*weights B g v j|≤3*(1*(ν*(B*D))+1*ρ):=by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc ∑ j,|gram f i j*weights B f w j-gram g i j*weights B g v j|≤∑ _j:Fin 3,(1*(ν*(B*D))+1*ρ):=Finset.sum_le_sum (fun j _=>term j)
         _=3*(1*(ν*(B*D))+1*ρ):=by simp;ring
  apply (diff_add (last i) S).trans
  ring_nf;exact le_rfl
end RelayLip
end LogisticUniformCollision
