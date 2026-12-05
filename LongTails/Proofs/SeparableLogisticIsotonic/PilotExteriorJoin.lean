import LongTails.Proofs.SeparableLogisticIsotonic.PilotFrozenStack

namespace LogisticRenewal.PilotFrontier.Frozen
open Weighted
noncomputable section

lemma joinAt (L : List Block) (B : Block) {H U : ℝ}
    (target : blockEnergy L+B.tree.energy=H*(blockMass L+B.tree.mass))
    (under : ∀ A ∈ L, A.tree.height ≤ H) (old : funded L U)
    (active : rent L+B.tree.fee ≤ U) (guard : space L B.tree.mass U) :
    ∃ G : Block, G.tree.word=word L++B.tree.word ∧
      G.tree.mass=blockMass L+B.tree.mass ∧ G.tree.energy=blockEnergy L+B.tree.energy ∧
      G.tree.height=H ∧ G.tree.fee ≤ U := by
  induction L generalizing B with
  | nil =>
    have id : B.tree.energy=H*B.tree.mass := by simpa [blockEnergy,blockMass] using target
    have ratio : B.tree.height=H := by rw [B.attained,id,mul_div_cancel_right₀ _ B.mass_pos.ne']
    exact ⟨B,by simp [word],by simp [blockMass],by simp [blockEnergy],ratio,by simpa [rent] using active⟩
  | cons A L ih =>
    have bound := totalsBelow (A::L) under
    have above : H ≤ B.tree.height := by
      rw [B.attained,le_div_iff₀ B.mass_pos]
      nlinarith only [bound,target]
    let G := glue A B ((under A (List.mem_cons_self ..)).trans above)
    have gm : G.tree.mass=A.tree.mass+B.tree.mass := rfl
    have ge : G.tree.energy=A.tree.energy+B.tree.energy := rfl
    have bill : rent L+G.tree.fee≤U := glue_funded A B _ old.2 active guard.2
    have balance : blockEnergy L+G.tree.energy=H*(blockMass L+G.tree.mass) := by
      simp only [blockEnergy,blockMass,List.map_cons,List.sum_cons] at target
      unfold blockEnergy blockMass
      rw [gm,ge];nlinarith only [target]
    obtain ⟨out,w,m,e,h,c⟩ := ih G balance (fun A h=>under A (List.mem_cons_of_mem _ h)) old.1 bill guard.1
    refine ⟨out,?_,?_,?_,h,c⟩
    · rw [w];change word L++(A.tree.word++B.tree.word)=(word L++A.tree.word)++B.tree.word
      exact (List.append_assoc ..).symm
    · rw [m,gm];simp only [blockMass,List.map_cons,List.sum_cons];ring
    · rw [e,ge];simp only [blockEnergy,List.map_cons,List.sum_cons];ring

lemma paidSuffix (L rest : List Block) {U : ℝ} (ok : funded (L++rest) U) :
    funded L (U-rent rest) := by
  induction L with
  | nil => trivial
  | cons A L ih =>
    have previous := ok.2
    change rent (L++rest)+A.tree.fee≤U at previous
    rw [rentAppend] at previous
    exact ⟨ih ok.1,by linarith only [previous]⟩

end
end LogisticRenewal.PilotFrontier.Frozen
