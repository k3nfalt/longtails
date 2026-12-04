import LongTails.Proofs.SeparableLogisticIsotonic.PeriodVisit
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodBuild
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodEmpirical
namespace LogisticRenewal.Period.Table
noncomputable section
open LogisticRenewal.Motif LogisticRenewal.Period.Clock
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ} (A:Table E F n m)
structure Controls (A:Table E F n m):Prop where
  fp:∀i,0<A.f i
  ap:∀j,0<A.a j
  dp:0<A.δ
  kn:0≤A.κ
  up:0≤A.U
  seed:A.first.val=0
  zero:A.innerPos 0=0
  innerStep:∀i:Fin n,A.innerPos (i.val+1)=A.innerPos i+A.f i • A.ins i
  outerStep:∀j:Fin m,A.outerPos (j.val+1)=A.outerPos j+A.out j
  finHot:∀i:Fin n,⟪A.innerPos i,A.ins i⟫=0
  finCold:∀k≤n,∀i,0≤⟪A.innerPos k,A.ins i⟫
  outHot:∀j:Fin m,⟪A.outerPos j,A.out j⟫=0
  outCold:∀k≤m,∀j,0≤⟪A.outerPos k,A.out j⟫
  terminal:∀k≤n,⟪A.innerPos k,A.innerPos n⟫≤⟪A.innerPos n,A.innerPos n⟫
  clearance:∀j,A.select j=true→A.κ*A.a j≤A.U^2

def raw (b:Fin n→ℝ) (p:Fin m→ℝ) (t:Fin (ends n A.select m)) (key:Fin n⊕Fin m):ℝ:=
  ⟪A.warmer (A.arrival 0) b p+A.partialSum t,A.vec key⟫
lemma temporal (ctrl:A.Controls) (t:Fin (ends n A.select m)):
    A.partialSum t=A.site (block n A.select t) (phase n A.select t)-A.arrival 0:=by
  rw [A.trajectory t ctrl.fp ctrl.ap ctrl.seed ctrl.zero ctrl.innerStep ctrl.outerStep];abel
lemma depth_bound (j:Fin m) (s:Option (Fin n)):A.depth j s≤n:=by
  cases s with
  | none=>dsimp [depth];split <;> omega
  | some i=>exact i.isLt.le
lemma intended (ctrl:A.Controls) (b:Fin n→ℝ) (p:Fin m→ℝ) (t:Fin (ends n A.select m)):
    A.raw b p t (row A.select t) = Sum.elim b p (row A.select t):=by
  unfold raw;rw [A.temporal ctrl t];cases h:phase n A.select t with
  | none=>simp only [row,h,vec,Sum.elim_inr,A.warm_outer ctrl.dp,A.outer_on ctrl.ap ctrl.kn _ (ctrl.outHot _),add_zero]
  | some i=>simp only [row,h,vec,Sum.elim_inl,A.warm_fine ctrl.dp,A.fine_on ctrl.fp ctrl.kn _ i (ctrl.finHot i),add_zero]
lemma inactive (ctrl:A.Controls) (b:Fin n→ℝ) (p:Fin m→ℝ) (t:Fin (ends n A.select m)) (i:Fin n⊕Fin m) (h:i≠row A.select t):
    Sum.elim b p i+A.κ≤A.raw b p t i:=by
  unfold raw;rw [A.temporal ctrl t];let j:=block n A.select t;let s:=phase n A.select t
  have valid:s≠none → A.select j=true:=by
    cases eq:phase n A.select t with
    | none=>intro v;exact False.elim (v eq)
    | some i=>exact fun _=>(fine_tick A.select t i eq).1
  cases i with
  | inl i=>
    have d:s≠some i:=by intro eq;apply h;change phase n A.select t=some i at eq;simp [row,eq]
    change b i+A.κ≤⟪_,A.finVec i⟫
    rw [A.warm_fine ctrl.dp];apply add_le_add_right
    exact A.fine_off ctrl.fp ctrl.dp.le ctrl.up j s i d (ctrl.finCold _ (A.depth_bound j s) i)
  | inr o=>
    have d:j≠o ∨ s≠none:=by by_contra! q;apply h;obtain ⟨q1,q2⟩:=q;change phase n A.select t=none at q2;simp [row,q2,j,q1.symm]
    change p o+A.κ≤⟪_,A.outVec o⟫
    rw [A.warm_outer ctrl.dp]
    apply add_le_add_right
    exact A.outer_off ctrl.ap ctrl.dp.le ctrl.kn ctrl.up o j s d valid (ctrl.clearance o)
      (ctrl.outCold _ j.isLt.le o) (ctrl.terminal _ (A.depth_bound j s))

lemma gradient_score (w:Spatial E F n m) (t:Fin (ends n A.select m)) (i:Fin n⊕Fin m):
  ⟪w+A.partialSum t,A.vec i⟫=⟪w,A.vec i⟫+
    (∑s:Fin (ends n A.select m), if s<t then A.dose (row A.select s)*⟪A.vec (row A.select s),A.vec i⟫ else 0):=by
  rw [inner_add_left,partialSum,sum_inner];congr 1;apply Finset.sum_congr rfl;intro s _
  by_cases hs:s<t
  · simp only [ite_eq_left hs,ite_eq_left (show s.val<t.val from hs),real_inner_smul_left]
  · simp only [ite_eq_right hs,ite_eq_right (show ¬s.val<t.val from hs),inner_zero_left]
end
end LogisticRenewal.Period.Table
