import LongTails.Proofs.SeparableLogisticIsotonic.PeriodPack
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodEuclid
import LongTails.Proofs.SeparableLogisticPeriodicScale
namespace LogisticRenewal.Period.Pack
noncomputable section
open LogisticRenewal.Motif LogisticRenewal.Period.Clock
open LongTails.Proofs.SeparableLogisticPeriodicSchedule LongTails.Proofs.SeparableLogisticPeriodicReplay
open LongTails.Proofs.SeparableLogisticPeriodicBank LongTails.Proofs.SeparableLogisticPeriodicCalibration
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ}
variable (A:Table E F n m)
def interp (h:Fin n⊕Fin m→ℝ):Spatial E F n m:=A.correction (fun i=>h (.inl i)) (fun j=>h (.inr j))
lemma right (h:Fin n⊕Fin m→ℝ) (dp:0<A.δ) (i:Fin n⊕Fin m):⟪interp A h,A.vec i⟫=h i:=by
  cases i with
  | inl i=>exact A.cor_fine dp ..
  | inr j=>exact A.cor_outer dp ..
def dual (i:Fin n⊕Fin m):Spatial E F n m:=interp A (fun j=>if i=j then 1 else 0)
def score (B:ℝ) (i:Fin n⊕Fin m):ℝ:=Empirical.odds B (A.dose i)
def initial (B:ℝ):Spatial E F n m:=A.warmer (A.arrival 0) (fun i=>score A B (.inl i)) (fun j=>score A B (.inr j))
abbrev Family (n m:ℕ):=(Fin n⊕Fin m)⊕((Fin n⊕Fin m)⊕Fin 3)
def family (u:Spatial E F n m) (B:ℝ):Family n m→Spatial E F n m :=
  Sum.elim A.vec (Sum.elim (dual A) (fun j=>if j=0 then u else if j=1 then initial A B else interp A (score A B)))

structure Bounds (u:Spatial E F n m) (k:ℕ) (g c B P:ℝ):Prop where
  gp:0<g
  cg:g^2*c=1
  cap:16+‖u‖^2≤c
  one:∀i,⟪u,A.vec i⟫=1
  unit:∀i,‖A.vec i‖≤1
  bp:1≤B
  kp:8≤(k:ℝ)
  doses:∀i,1≤A.dose i
  count:(n+m:ℝ)+2*((∑i,A.f i)+(∑j,A.a j))/B≤k/8
  warm:8*(2/B)*(‖initial A B‖+‖interp A (score A B)‖)*(1+‖u‖)≤k
  size:16≤P
  ub:‖u‖≤P
  db:∀i,‖dual A i‖≤P
  labels:n+m+2≤P
  time:ends n A.select m≤P
  mass:(∑j,A.a j)+(Fintype.card (Active A.select):ℝ)*(∑i,A.f i)≤P
  logits:Real.log (1+B)≤Real.log P
  κcap:20*Real.log P+2≤A.κ
  anchor:20*Real.log P+1≤B*(k:ℝ)*g^2/2
  helper:20*Real.log P+1≤B*((k:ℝ)-k/8)/2-((∑j,A.a j)+(Fintype.card (Active A.select):ℝ)*(∑i,A.f i))

def samples (B:ℝ) (i:Fin n⊕Fin m):ℕ:=Empirical.copies B (A.dose i)
lemma total (B:ℝ) (bp:0<B) (doses:∀i,1≤A.dose i): (∑i,(samples A B i:ℝ))≤(n+m:ℝ)+2*((∑i,A.f i)+(∑j,A.a j))/B:=by
  have est:=Empirical.count A.dose bp (fun i=>le_trans zero_le_one (doses i))
  simpa [Fintype.sum_sum_type,Table.dose,samples] using est

lemma pack (hm:0<m) (ctrl:A.Controls) (u:Spatial E F n m) (k:ℕ) (g c B P:ℝ) (bound:Bounds A u k g c B P):
    let S:=schedule A hm ctrl.fp (fun j=>bound.doses (.inr j))
    ∃Q:Bank S (Family n m),∃v:EuclideanSpace ℝ (Family n m),
      Q.g=g ∧ Q.B=B ∧ Q.P=P ∧ Q.k=k ∧
      (∀i,Q.m (reprRow i)=samples A B i) ∧
      (∀t,⟪v,Q.x (S.row t)⟫=Q.odds t) ∧ (∀i,⟪v,Q.x i⟫≤Real.log Q.P) ∧
      8*(2/Q.B)*(‖Q.w‖+‖v‖)*(1+‖Q.U‖)≤Q.k:=by
  classical
  let S:=schedule A hm ctrl.fp (fun j=>bound.doses (.inr j))
  obtain ⟨z,gram,norms⟩:=finite_realization (family A u B)
  let tU:Family n m:=.inr (.inr 0)
  let tW:Family n m:=.inr (.inr 1)
  let tV:Family n m:=.inr (.inr 2)
  let zs (i:Row (Fin n) Empty m):=z (.inl (reprRow.symm i))
  let ds (i:Row (Fin n) Empty m):=z (.inr (.inl (reprRow.symm i)))
  let M (i:Row (Fin n) Empty m):=samples A B (reprRow.symm i)
  have nU:‖z tU‖=‖u‖:=norms _
  have nW:‖z tW‖=‖initial A B‖:=norms _
  have nV:‖z tV‖=‖interp A (score A B)‖:=norms _
  have D (i):‖ds i‖=‖dual A (reprRow.symm i)‖:=norms _
  have X (i):‖zs i‖=‖A.vec (reprRow.symm i)‖:=norms _
  have warmV:8*(2/B)*(‖z tW‖+‖z tV‖)*(1+‖z tU‖)≤k:=by rw [nW,nV,nU];exact bound.warm
  have bp:0<B:=zero_lt_one.trans_le bound.bp
  have cold (i):0≤score A B i:= (Empirical.bounds bp (bound.doses i)).1
  have odds (i):score A B i≤Real.log P:= (Empirical.bounds bp (bound.doses i)).2.trans bound.logits
  have raw_i (t:Fin (ends n A.select m)) (i:Fin n⊕Fin m):
      base (fun j=>⟪z tW,zs j⟫) S.a S.row (fun j k=>⟪zs j,zs k⟫) t (reprRow i)=
      A.raw (fun i=>score A B (.inl i)) (fun j=>score A B (.inr j)) t i:=by
    simp only [zs,gram]
    exact bank_score A hm ctrl _ _ _ t i
  have ms:(∑i,(M i:ℝ))≤k/8:=by
    have sum:=reprRow.symm.sum_comp (fun i=>(samples A B i:ℝ))
    exact sum.trans_le ((total A B bp bound.doses).trans bound.count)
  have mm: (∑t,S.a t)=(∑j,A.a j)+(Fintype.card (Active A.select):ℝ)*(∑i,A.f i):=
    sum_doses A.select A.a A.f
  have rsum (i:Fin n⊕Fin m):Sum.elim (fun i=>score A B (.inl i)) (fun j=>score A B (.inr j)) i=score A B i:=by cases i <;> rfl
  let Q : Bank S (Family n m):={
    x:=zs,U:=z tU,w:=z tW,d:=ds,m:=M,k:=k,g:=g,c:=c,B:=B,P:=P,
    odds:=fun t=>score A B (row A.select t)
    gp:=bound.gp,cg:=bound.cg,cap:=by rw [nU];exact bound.cap
    unit:=fun i=>(X i).trans_le (bound.unit _)
    one:=fun i=>(gram tU (.inl (reprRow.symm i))).trans (bound.one _)
    dual:=by intro i j
             have a:⟪ds i,zs j⟫=⟪dual A (reprRow.symm i),A.vec (reprRow.symm j)⟫:=gram _ _
             rw [a,dual,right A _ ctrl.dp];simp
    bp:=bound.bp,kp:=bound.kp,count:=by linarith only [ms]
    warm:=by
      apply le_trans _ warmV;gcongr;exact le_add_of_nonneg_right (norm_nonneg _)
    size:=bound.size,um:=nU.trans_le bound.ub,dm:=fun i=>(D i).trans_le (bound.db _)
    labels:=by simpa [LongTails.Proofs.SeparableLogisticPeriodicExtended.Key,Nat.cast_add,add_comm,add_left_comm,add_assoc] using bound.labels
    time:=bound.time,mass:=mm.trans_le bound.mass
    hot:=fun t=>(raw_i _ _).trans ((A.intended ctrl _ _ t).trans (rsum _))
    cold:=by
      intro t i different
      let v:=reprRow.symm i
      have neq:v≠row A.select t:=by intro eq;apply different;change i=reprRow (row A.select t);rw [←eq,Equiv.apply_symm_apply]
      have cmp:=A.inactive ctrl (fun i=>score A B (.inl i)) (fun j=>score A B (.inr j)) t v neq
      rw [rsum] at cmp
      have top:=bound.κcap.trans (le_trans (le_add_of_nonneg_left (cold v)) cmp)
      simpa only [Equiv.apply_symm_apply,v] using top.trans_eq (raw_i t v).symm
    dose:=by
      intro t;change B*(samples A B (reprRow.symm (reprRow (row A.select t))):ℝ)*Real.sigmoid _=A.dose (row A.select t)
      rw [Equiv.symm_apply_apply];exact Empirical.response bp (zero_lt_one.trans_le (bound.doses _))
    anchor:=by
      apply bound.anchor.trans;gcongr
      have hM:0≤∑i,(M i:ℝ):=Finset.sum_nonneg (fun _ _=>by positivity)
      linarith
    helper:=by rw [mm];apply bound.helper.trans;gcongr
  }
  refine ⟨Q,z tV,rfl,rfl,rfl,rfl,?_,?_,?_,warmV⟩
  · intro i;change samples A B (reprRow.symm (reprRow i))=_;rw [Equiv.symm_apply_apply]
  · intro t;change ⟪z tV,zs (reprRow (row A.select t))⟫=_
    have h:⟪z tV,zs (reprRow (row A.select t))⟫=⟪interp A (score A B),A.vec (reprRow.symm (reprRow (row A.select t)))⟫:=gram _ _
    rw [h,right A _ ctrl.dp,Equiv.symm_apply_apply]
  · intro i;change ⟪z tV,zs i⟫≤Real.log P
    have h:⟪z tV,zs i⟫=⟪interp A (score A B),A.vec (reprRow.symm i)⟫:=gram _ _
    rw [h,right A _ ctrl.dp];exact odds _
end
end LogisticRenewal.Period.Pack
