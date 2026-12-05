import LongTails.Proofs.SeparableLogisticIsotonic.PilotPhysicalPilot

namespace LogisticRenewal.PilotFrontier.Frozen
open MixedPilot Weighted
noncomputable section

def shrink (B : Block) {r : ℝ} (rp : 0<r) : Block where
  tree := Seal.scale r B.tree
  valid := Seal.sv rp _ B.valid
  mass_pos := by rw [Seal.sm];exact mul_pos rp B.mass_pos
  energy_pos := by rw [Seal.se];exact mul_pos (sq_pos_of_pos rp) B.energy_pos
  attained := by rw [Seal.sh rp,Seal.sm,Seal.se,Seal.rat _ _ rp,B.attained]
  one := by rw [Seal.sf rp];exact B.one

def shrunk (L : List Block) {r : ℝ} (rp : 0<r) := L.map (fun B=>shrink B rp)

lemma shrinkRent (B : Block) {r : ℝ} (rp : 0<r) : (shrink B rp).rent=B.rent := by
  rw [(shrink B rp).width,B.width];change (Seal.scale r B.tree).mass/(Seal.scale r B.tree).height=_
  rw [Seal.sm,Seal.sh rp,mul_div_mul_left _ _ rp.ne']

lemma scaleList (L : List Block) {r : ℝ} (rp : 0<r) :
    rent (shrunk L rp)=rent L ∧ blockMass (shrunk L rp)=r*blockMass L ∧
    blockEnergy (shrunk L rp)=r^2*blockEnergy L ∧
    word (shrunk L rp)=(word L).map (fun x=>(r*x.1,x.2)) := by
  induction L with
  | nil => simp [shrunk,blockMass,blockEnergy,word,rent]
  | cons A L ih =>
    obtain ⟨bill,m,e,w⟩ := ih
    change rent (shrunk L rp)+(shrink A rp).rent=_ ∧
      (Seal.scale r A.tree).mass+blockMass (shrunk L rp)=r*(A.tree.mass+blockMass L) ∧
      (Seal.scale r A.tree).energy+blockEnergy (shrunk L rp)=r^2*(A.tree.energy+blockEnergy L) ∧
      word (shrunk L rp)++(Seal.scale r A.tree).word=List.map _ (word L++A.tree.word)
    rw [shrinkRent,bill,Seal.sm,Seal.se,m,e,w,Seal.sw,List.map_append,mul_add,mul_add]
    exact ⟨rfl,rfl,rfl,rfl⟩

lemma scaleFunded (L : List Block) {r U : ℝ} (rp : 0<r) (ok : funded L U) :
    funded (shrunk L rp) U := by
  induction L with
  | nil => trivial
  | cons A L ih =>
    refine ⟨ih ok.1,?_⟩
    change rent (shrunk L rp)+(Seal.scale r A.tree).fee≤U
    rw [(scaleList L rp).1,Seal.sf rp];exact ok.2

lemma scaleOrdered (L : List Block) {r : ℝ} (rp : 0<r) (ok : ordered L) :
    ordered (shrunk L rp) := by
  induction L with
  | nil => trivial
  | cons A L ih =>
    refine ⟨ih ok.1,?_⟩
    intro X mem
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp mem
    change (Seal.scale r A.tree).height≤(Seal.scale r B.tree).height
    rw [Seal.sh rp,Seal.sh rp]
    exact mul_le_mul_of_nonneg_left (ok.2 B hB) rp.le

end
end LogisticRenewal.PilotFrontier.Frozen
