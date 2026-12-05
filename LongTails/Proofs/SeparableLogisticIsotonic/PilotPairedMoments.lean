import LongTails.Proofs.SeparableLogisticIsotonic.PilotPairedRollback

namespace LogisticRenewal.PilotFrontier.Frozen
open Weighted
noncomputable section

def corridor (L : List Pair) := ∀X ∈ L,
  -X.original.tree.mass/32 ≤ X.delta ∧ X.delta ≤ X.original.tree.mass/4

def reserve (L : List Block) (H : ℝ) := H*blockMass L-blockEnergy L
def transfer (L : List Pair) (H : ℝ) := reserve (actuals L) H-reserve (originals L) H

lemma heightWork (B : Block) : B.tree.energy=B.tree.height*B.tree.mass := by
  rw [B.attained,div_mul_cancel₀ _ B.mass_pos.ne']

lemma reserveCons (A : Block) (L : List Block) (H : ℝ) :
    reserve (A::L) H=(H-A.tree.height)*A.tree.mass+reserve L H := by
  change H*(A.tree.mass+blockMass L)-(A.tree.energy+blockEnergy L)=_
  rw [heightWork A];unfold reserve;ring

lemma changeMass (L : List Pair) : blockMass (actuals L)=blockMass (originals L)+deltaMass L := by
  induction L with
  | nil => simp [blockMass,actuals,originals,deltaMass]
  | cons A L ih =>
    change A.actual.tree.mass+blockMass (actuals L)=(A.original.tree.mass+blockMass (originals L))+
      (A.delta+deltaMass L)
    rw [ih,Pair.delta];ring

lemma transferBounds (L : List Pair) {H : ℝ} (width : corridor L)
    (below : ∀X∈L,X.original.tree.height≤H) :
    -reserve (originals L) H/32 ≤ transfer L H ∧ transfer L H ≤ reserve (originals L) H/4 := by
  induction L with
  | nil => simp [reserve,transfer,originals,actuals,blockMass,blockEnergy]
  | cons A L ih =>
    obtain ⟨lo,hi⟩ := ih (fun X mem=>width X (List.mem_cons_of_mem _ mem))
      (fun X mem=>below X (List.mem_cons_of_mem _ mem))
    obtain ⟨al,au⟩ := width A (List.mem_cons_self ..)
    have factor := sub_nonneg.mpr (below A (List.mem_cons_self ..))
    have diff : transfer (A::L) H=(H-A.original.tree.height)*A.delta+transfer L H := by
      change reserve (A.actual::actuals L) H - reserve (A.original::originals L) H = (H-A.original.tree.height)*A.delta+(reserve (actuals L) H-reserve (originals L) H)
      rw [reserveCons,reserveCons,A.height_eq,Pair.delta];ring
    change -reserve (A.original::originals L) H/32≤_ ∧ _≤reserve (A.original::originals L) H/4
    rw [diff,reserveCons]
    constructor <;> nlinarith only [lo,hi,mul_le_mul_of_nonneg_left al factor,mul_le_mul_of_nonneg_left au factor]

lemma prefixRich (L : List Pair) {H S a q : ℝ} (width : corridor L)
    (below : ∀X∈L,X.original.tree.height≤H)
    (qp : 0<q) (sp : 0≤S) (ap : 0≤a) (m : blockMass (originals L)=S)
    (hard : q*H≤S+2*a) (square : S^2≤q*blockEnergy (originals L)) :
    q*(H*blockMass (actuals L)-blockEnergy (actuals L))≤4*S*a := by
  have top := (transferBounds L width below).2
  have gap : q*reserve (originals L) H≤2*S*a := by
    unfold reserve;rw [m]
    nlinarith only [mul_le_mul_of_nonneg_right hard sp,square]
  change q*reserve (actuals L) H ≤ _
  unfold transfer at top
  nlinarith only [mul_le_mul_of_nonneg_left top qp.le,gap,mul_nonneg sp ap]

lemma terminalShift (L : List Pair) {a H b : ℝ} (width : corridor L)
    (below : ∀X∈L,X.original.tree.height≤H) (hp : 0<H) (ha : H≤a)
    (bn : 0≤b) (small : 32*b≤a)
    (target : blockEnergy (originals L)+a^2=H*(blockMass (originals L)+a)) :
    let T := transfer L H
    let y := (T+H*b)/(2*a-H)
    (-(a*(a-H))≤2*T) ∧ T≤a*(a-H) ∧ -a/4≤y ∧ b+y≤a/2 ∧
    blockEnergy (actuals L)+a^2+2*a*y=H*(blockMass (actuals L)+b+(a+y)) := by
  let T := transfer L H
  let y := (T+H*b)/(2*a-H)
  have ap := hp.trans_le ha
  have den : 0<2*a-H := by linarith only [ap,ha]
  have id : (2*a-H)*y=T+H*b := by dsimp only [y];rw [mul_comm,div_mul_cancel₀ _ den.ne']
  have gap : reserve (originals L) H=a*(a-H) := by unfold reserve;nlinarith only [target]
  obtain ⟨low,high⟩ := transferBounds L width below
  rw [gap] at low high
  change -(a*(a-H))≤2*T ∧ T≤a*(a-H) ∧ _≤y ∧ b+y≤_ ∧ _
  change -(a*(a-H))/32≤T at low
  change T≤a*(a-H)/4 at high
  have nz := mul_nonneg ap.le (sub_nonneg.mpr ha)
  refine ⟨by linarith only [low,nz],by linarith only [high,nz],?_,?_,?_⟩
  · apply le_of_mul_le_mul_left (a:=2*a-H) _ den
    nlinarith only [low,id,mul_nonneg hp.le bn,nz,sq_nonneg a]
  · apply le_of_mul_le_mul_left (a:=2*a-H) _ den
    nlinarith only [high,id,mul_le_mul_of_nonneg_left small ap.le,nz,sq_nonneg a]
  · dsimp only [T,transfer,reserve] at id
    nlinarith only [id,target]

end
end LogisticRenewal.PilotFrontier.Frozen
