import LongTails.Proofs.SeparableLogisticIsotonic.PilotFrozenGuards
import LongTails.Proofs.SeparableLogisticIsotonic.PilotPriceRollback

namespace LogisticRenewal.PilotFrontier.Frozen
open Weighted
noncomputable section

structure Pair where
  original : Block
  actual : Block
  height_eq : actual.tree.height=original.tree.height

def Pair.delta (A : Pair) := A.actual.tree.mass-A.original.tree.mass
def originals (L : List Pair) := L.map Pair.original
def actuals (L : List Pair) := L.map Pair.actual
def drift (L : List Pair) := rent (actuals L)-rent (originals L)
def angle (L : List Pair) (H : ℝ) :=
  ((L.map (fun A=> A.delta/max A.original.tree.height H))).sum
def deltaMass (L : List Pair) := (L.map Pair.delta).sum

lemma driftEq (L : List Pair) :
    drift L = (L.map (fun A=>A.delta/A.original.tree.height)).sum := by
  induction L with
  | nil => simp [drift,actuals,originals,rent]
  | cons A L ih =>
    change (rent (actuals L)+A.actual.rent)-(rent (originals L)+A.original.rent)=
      A.delta/A.original.tree.height+(L.map (fun B=>B.delta/B.original.tree.height)).sum
    dsimp only [drift] at ih
    rw [A.actual.width,A.original.width,A.height_eq,Pair.delta,sub_div,←ih]
    ring

lemma angleUpper (L : List Pair) {H : ℝ} (under : ∀A∈L,H≤A.original.tree.height) :
    angle L H=drift L := by
  unfold angle
  rw [driftEq]
  congr 1
  apply List.map_congr_left
  intro A mem
  rw [max_eq_left (under A mem)]

lemma angleLower (L : List Pair) {H : ℝ} (above : ∀A∈L,A.original.tree.height≤H) :
    angle L H=deltaMass L/H := by
  induction L with
  | nil => simp [angle,deltaMass]
  | cons A L ih =>
    change A.delta/max A.original.tree.height H+angle L H=(A.delta+deltaMass L)/H
    rw [max_eq_right (above A (List.mem_cons_self ..)),ih (fun B h=>above B (List.mem_cons_of_mem _ h)),add_div]

def signedSpace : List Pair → ℝ → ℝ → Prop
  | [],_,_ => True
  | A::L,x,D => signedSpace L (x+A.delta) D ∧ drift L+(A.delta+x)/A.original.tree.height ≤ D

lemma signedFromAngles (L prefixRows : List Pair) {D : ℝ} (order : ordered (originals (prefixRows++L)))
    (bounds : ∀ H : ℝ, 0<H → angle (prefixRows++L) H ≤ D) :
    signedSpace L (deltaMass prefixRows) D := by
  induction L generalizing prefixRows with
  | nil => trivial
  | cons A L ih =>
    let H := A.original.tree.height
    have reorganize : (prefixRows++[A])++L=prefixRows++A::L := by simp
    have m : deltaMass (prefixRows++[A])=deltaMass prefixRows+A.delta := by simp [deltaMass]
    have sortedTail (B : Pair) (hb : B∈L) : H ≤ B.original.tree.height := by
      have remove (pre : List Pair) (o : ordered (originals (pre++A::L))) : ordered (originals (A::L)) := by
        induction pre with
        | nil => exact o
        | cons _ pre go => exact go o.1
      exact (remove prefixRows order).2 B.original (List.mem_map.mpr ⟨B,hb,rfl⟩)
    have sortedStart (B : Pair) (hb : B∈prefixRows) : B.original.tree.height ≤ H := by
      have p (pre : List Pair) (o : ordered (originals (pre++A::L))) (mem : B ∈ pre) : B.original.tree.height ≤ H := by
        induction pre with
        | nil => simp at mem
        | cons X pre go =>
          rcases List.mem_cons.mp mem with rfl|inside
          · exact o.2 A.original (List.mem_map.mpr ⟨A,List.mem_append_right _ (List.mem_cons_self ..),rfl⟩)
          · exact go o.1 inside
      exact p prefixRows order hb
    constructor
    · rw [←m]
      apply ih (prefixRows++[A]) (by rwa [reorganize])
      simpa only [reorganize] using bounds
    · have all := bounds H A.original.height_pos
      have id : angle (prefixRows++A::L) H=angle prefixRows H+A.delta/H+angle L H := by
        simp [angle,H,add_assoc]
      rw [id,angleLower _ sortedStart,angleUpper _ sortedTail] at all
      change drift L+(A.delta+deltaMass prefixRows)/H ≤ D
      rw [add_div]
      linarith only [all]

def crossed : List Pair → ℝ → ℝ → Prop
  | [],_,_ => True
  | A::L,M,E => A.original.tree.height*M<E ∧
      crossed L (M+A.original.tree.mass) (E+A.original.tree.energy)

lemma splitPop (L : List Pair) (B : Block) :
    ∃ gone rest, L=gone++rest ∧ originals rest=(pushAux (originals L) B).1 ∧
      crossed gone B.tree.mass B.tree.energy := by
  induction L generalizing B with
  | nil => exact ⟨[],[],rfl,rfl,trivial⟩
  | cons A L ih =>
    by_cases rise : A.original.tree.height < B.tree.height
    · let G := glue A.original B rise.le
      obtain ⟨gone,rest,split,cut,okay⟩ := ih G
      refine ⟨A::gone,rest,by simp [split],?_,?_,?_⟩
      · simpa [originals,pushAux,rise,G] using cut
      · rwa [B.attained,lt_div_iff₀ B.mass_pos] at rise
      · change crossed gone (A.original.tree.mass+B.tree.mass) (A.original.tree.energy+B.tree.energy) at okay
        simpa only [add_comm] using okay
    · exact ⟨[],A::L,rfl,by simp [originals,pushAux,rise],trivial⟩

lemma actualSpace (gone rest : List Pair) {M E z C D x P : ℝ}
    (raw : collateral (originals (gone++rest)) M E z C)
    (signed : signedSpace (gone++rest) x D) (pop : crossed gone M E)
    (cap : P ≤ M+x+z) :
    space (actuals gone) P (C+D-rent (actuals rest)) := by
  induction gone generalizing M E x P with
  | nil => trivial
  | cons A L ih =>
    have first := raw.2 pop.1
    have variance := signed.2
    change rent (originals (L++rest))+(A.original.tree.mass+M+z)/A.original.tree.height ≤ C at first
    change drift (L++rest)+(A.delta+x)/A.original.tree.height ≤ D at variance
    refine ⟨ih raw.1 signed.1 pop.2 ?_,?_⟩
    · unfold Pair.delta
      linarith only [cap]
    · change rent (actuals L)+(A.actual.tree.mass+P)/A.actual.tree.height ≤ C+D-rent (actuals rest)
      rw [A.height_eq]
      have price := div_le_div_of_nonneg_right cap A.original.height_pos.le
      unfold drift at variance
      have r : rent (actuals (L++rest))=rent (actuals L)+rent (actuals rest) := by
        simp only [actuals,List.map_append,rentAppend,add_comm]
      rw [r] at variance
      unfold Pair.delta at variance
      simp only [add_div,sub_div] at variance first price ⊢
      linarith only [first,variance,price]

lemma pushCertificate (L : List Pair) (B : Block) (order : ordered (originals L)) :
    let Z := pushAux (originals L) B
    ∃ gone rest, L=gone++rest ∧ originals rest=Z.1 ∧
      crossed gone B.tree.mass B.tree.energy ∧
      (∀ X∈gone,X.original.tree.height≤Z.2.tree.height) ∧
      Z.2.tree.mass=B.tree.mass+blockMass (originals gone) ∧
      Z.2.tree.energy=B.tree.energy+blockEnergy (originals gone) := by
  dsimp only
  obtain ⟨gone,rest,split,cut,travel⟩ := splitPop L B
  obtain ⟨_,_,other,split',below,m,e⟩ := pushStructure (originals L) B order
  have eq : originals gone=other := by
    apply List.append_cancel_right (bs:=originals rest)
    calc
      originals gone++originals rest=originals L := by simp [split,originals]
      _ = other++originals rest := by rw [cut,←split']
  rw [←eq] at below m e
  exact ⟨gone,rest,split,cut,travel,fun X hx=>below X.original (List.mem_map.mpr ⟨X,hx,rfl⟩),m,e⟩

lemma commit (gone rest : List Pair) (source localBlock root : Block) {C D U x z : ℝ}
    (old : funded (actuals (gone++rest)) U)
    (safe : C+D≤U)
    (active : rent (actuals (gone++rest))+localBlock.tree.fee≤U)
    (raw : collateral (originals (gone++rest)) source.tree.mass source.tree.energy z C)
    (signed : signedSpace (gone++rest) x D) (pop : crossed gone source.tree.mass source.tree.energy)
    (cap : localBlock.tree.mass ≤ source.tree.mass+x+z)
    (target : blockEnergy (actuals gone)+localBlock.tree.energy=
      root.tree.height*(blockMass (actuals gone)+localBlock.tree.mass))
    (under : ∀ A∈gone,A.original.tree.height≤root.tree.height) :
    ∃ G : Pair, G.original=root ∧ funded (actuals (G::rest)) U ∧
      G.actual.tree.word=word (actuals gone)++localBlock.tree.word ∧
      G.actual.tree.mass=blockMass (actuals gone)+localBlock.tree.mass ∧
      G.actual.tree.energy=blockEnergy (actuals gone)+localBlock.tree.energy := by
  have append : actuals (gone++rest)=actuals gone++actuals rest := List.map_append
  rw [append] at old active
  have paid := paidSuffix _ _ old
  have discard (front back : List Block) (h : funded (front++back) U) : funded back U := by
    induction front with
    | nil => exact h
    | cons A L ih => exact ih h.1
  have suffix := discard _ _ old
  have room := actualSpace gone rest raw signed pop cap
  have enlarge (l : List Block) (m u v : ℝ) (le : u≤v) (h : space l m u) : space l m v := by
    induction l generalizing m with
    | nil => trivial
    | cons A l ih => exact ⟨ih _ h.1,h.2.trans le⟩
  rw [rentAppend] at active
  obtain ⟨G,w,m,e,h,f⟩ := joinAt (actuals gone) localBlock target (fun A hx=>by
    obtain ⟨X,mem,rfl⟩ := List.mem_map.mp hx
    exact X.height_eq ▸ under X mem) paid (by linarith only [active])
    (enlarge _ _ _ _ (sub_le_sub_right safe _) room)
  exact ⟨⟨root,G,h⟩,rfl,⟨suffix,by change rent (actuals rest)+G.tree.fee ≤ U;linarith only [f]⟩,w,m,e⟩

end
end LogisticRenewal.PilotFrontier.Frozen
