import LongTails.Proofs.SeparableLogisticRelay.RelayPrefix
import LongTails.Proofs.SeparableLogisticRelay.RelayTiny
namespace LogisticUniformCollision.RelayLip
open Replay LogisticUniformRelay Set
lemma ghost_sum {f g:Frame} {w v:State} {D ρ B:ℝ} (b:0<B) (rp:0≤ρ) (GG:∀ i j,|gram f i j|≤1)
    (diff:∀ i j,|gram f i j-gram g i j|≤ρ) (last:∀ i,|scores f w i-scores g v i|≤D)
    (A:Warm.Near B f w (1/(10^8*B))) (Z:Warm.Near B g v (1/(10^8*B))):
    let R:=fun (t:ℕ) i=>|Warm.r B f w t i-Warm.r B g v t i|
    let E:=R 0 0+R 0 2+R 1 0+R 1 1+R 2 0+R 2 1+R 2 2
    E≤(D+9*ρ+R 0 1+R 1 2)/1000000:=by
  intro R E
  let W:=D+9*ρ+∑ t∈Finset.range 3,∑ i,R t i
  have one (j:ℕ) (jl:j≤3) (i:Fin 3) (thermal:(Warm.r B f w j i≤1/(10^8*B) ∧ Warm.r B g v j i≤1/(10^8*B)) ∨
      (1-Warm.r B f w j i≤1/(10^8*B) ∧ 1-Warm.r B g v j i≤1/(10^8*B))):R j i≤W/10^8:=by
    let p:=orbit B f w j;let q:=orbit B g v j
    have clock:|scores f p i-scores g q i|≤W:=through_time rp GG diff last j jl i
    change (weights B f p i≤_ ∧ weights B g q i≤_) ∨ (1-weights B f p i≤_ ∧ 1-weights B g q i≤_) at thermal
    rw [gates,gates] at thermal
    have h:|weights B f p i-weights B g q i|≤1/(10^8*B)*|-(B*scores f p i)- -(B*scores g q i)|:=by
      rw [gates,gates];rcases thermal with ⟨a,c⟩|⟨a,c⟩
      · exact cold_gate a c
      · exact hot_gate a c
    rw [show -(B*scores f p i)- -(B*scores g q i)= -(B*(scores f p i-scores g q i)) by ring,abs_neg,abs_mul,abs_of_pos b] at h
    have eq:1/(10^8*B)*(B*|scores f p i-scores g q i|)=|scores f p i-scores g q i|/10^8:=by field_simp [b.ne']
    rw [eq] at h
    apply h.trans
    gcongr
  have p0:=one 0 (by decide) 0 (Or.inr ⟨A.first,Z.first⟩)
  have p1:=one 0 (by decide) 2 (Or.inl ⟨A.third,Z.third⟩)
  have p2:=one 1 (by decide) 0 (Or.inl ⟨A.middleFirst,Z.middleFirst⟩)
  have p3:=one 1 (by decide) 1 (Or.inr ⟨A.middleSecond,Z.middleSecond⟩)
  have p4:=one 2 (by decide) 0 (Or.inr ⟨A.lastFirst,Z.lastFirst⟩)
  have p5:=one 2 (by decide) 1 (Or.inl ⟨A.lastSecond,Z.lastSecond⟩)
  have p6:=one 2 (by decide) 2 (Or.inl ⟨A.lastThird,Z.lastThird⟩)
  have eq:W=D+9*ρ+E+R 0 1+R 1 2:=by dsimp only [W,E];simp [Finset.sum_range_succ,Fin.sum_univ_succ];ring
  rw [eq] at p0 p1 p2 p3 p4 p5 p6
  have en:0≤E:=by dsimp only [E,R];positivity
  dsimp only [E] at *
  linarith only [p0,p1,p2,p3,p4,p5,p6,en]
end LogisticUniformCollision.RelayLip
