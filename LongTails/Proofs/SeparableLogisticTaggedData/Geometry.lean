import LongTails.Proofs.SeparableLogisticSimplexFrame
import LongTails.Proofs.SeparableLogisticPeriodicGram
import LongTails.Proofs.SeparableLogisticTrajectory
import Mathlib.Analysis.InnerProductSpace.GramMatrix

section
open Real Matrix
open scoped RealInnerProductSpace
open LongTails.Proofs
namespace LongTails.Proofs.SeparableLogisticTaggedData
noncomputable section
def tag (m:ℕ)(h:ℝ)(i:Fin m):EuclideanSpace ℝ (Fin m) :=
  let a:=sqrt m*h
  SeparableLogisticSimplexFrame.tangent (Function.Embedding.refl _) a (-a/m) i
lemma tagGram {m:ℕ} (mp:0<(m:ℝ))(h:ℝ)(i j:Fin m):
    ⟪tag m h i,tag m h j⟫=(if i=j then (m:ℝ)*h^2 else 0)-h^2:= by
  let a:=sqrt m*h
  have sq:a^2=(m:ℝ)*h^2:=by dsimp only [a];rw [mul_pow,sq_sqrt mp.le]
  unfold tag
  rw [SeparableLogisticSimplexFrame.tangent_gram]
  change (if j=i then a^2 else 0)+2*a*(-a/m)+(m:ℝ)*(-a/m)^2=_
  have v:2*a*(-a/m)+(m:ℝ)*(-a/m)^2= -h^2:=by
    field_simp [mp.ne'];nlinarith only [sq]
  rw [add_assoc,v,sq]
  by_cases e:i=j <;>simp [e,Ne.symm,add_comm,sub_eq_add_neg]
lemma tagSum {m:ℕ}(mp:0<(m:ℝ))(h:ℝ):∑i,tag m h i=0:=by
  unfold tag SeparableLogisticSimplexFrame.tangent
  rw [Finset.sum_add_distrib,←Finset.smul_sum]
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [←add_smul]
  have eq:sqrt (m:ℝ)*h+(m:ℝ)*(-(sqrt (m:ℝ)*h)/(m:ℝ))=0:=by field_simp [mp.ne'];ring
  rw [eq,zero_smul]
variable {I E E' K:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
lemma realize (x:I→E)(a:I→K) : ∃y:I→EuclideanSpace ℝ I,∀i j,⟪y i,y j⟫=⟪x i,x j⟫+⟪a i,a j⟫ :=
  SeparableLogisticPeriodicGram.realize _ ((posSemidef_gram ℝ x).add (posSemidef_gram ℝ a))
omit [DecidableEq I] in
lemma scores (x:I→E)(a:I→K)(y:I→E')
    (eq:∀i j,⟪y i,y j⟫=⟪x i,x j⟫+⟪a i,a j⟫)
    (balance:∀f:E→ℝ,∑i,f (x i) • a i=0)(B:ℝ)(t:ℕ)(j:I):
    ⟪SeparableLogisticTrajectory.point y B t,y j⟫=⟪SeparableLogisticTrajectory.point x B t,x j⟫:=by
  induction t generalizing j with
  | zero => simp [SeparableLogisticTrajectory.point]
  | succ t ih=>
    let f:=fun v:E=>sigmoid (-(B*⟪SeparableLogisticTrajectory.point x B t,v⟫))
    have zero:=congrArg (fun v:K=>⟪v,a j⟫) (balance f)
    simp only [sum_inner,real_inner_smul_left,inner_zero_left] at zero
    simp only [SeparableLogisticTrajectory.point,inner_add_left,sum_inner,real_inner_smul_left,ih,
      eq,mul_add,Finset.sum_add_distrib]
    dsimp only [f] at zero
    rw [zero, add_zero]

omit [DecidableEq I] in
lemma bary (x:I→E)(a:I→K)(y:I→E')
    (eq:∀i j,⟪y i,y j⟫=⟪x i,x j⟫+⟪a i,a j⟫)
    (πw:I→ℝ)(total:∑i,πw i=1)(clear:∑i,πw i • a i=0)
    (u:E){g:ℝ}(gp:0<g)(axis:∀i,⟪u,x i⟫=g)(center:∑i,πw i • x i=g • u):
    ∃v:E', ‖v‖=1 ∧ (∀i,⟪v,y i⟫=g) ∧ ∑i,πw i • y i=g • v:=by
  let V:=∑i,πw i • y i
  have vr(j):⟪V,y j⟫=g^2:=by
    change ⟪∑i,πw i • y i,y j⟫=_
    have c:=congrArg (fun v:E=>⟪v,x j⟫) center
    have e:=congrArg (fun a':K=>⟪a',a j⟫) clear
    simp only [sum_inner,real_inner_smul_left,axis] at c
    simp only [sum_inner,real_inner_smul_left,inner_zero_left] at e
    simp only [sum_inner,real_inner_smul_left,eq,mul_add,Finset.sum_add_distrib,c,e,add_zero,pow_two]
  have vv:‖V‖^2=g^2:=by
    rw [←real_inner_self_eq_norm_sq]
    change ⟪V,∑i,πw i • y i⟫=_
    simp only [inner_sum,real_inner_smul_right,vr,←Finset.sum_mul,total,one_mul]
  have vn:‖V‖=g:= (sq_eq_sq₀ (norm_nonneg _) gp.le).mp vv
  refine ⟨g⁻¹ • V,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gp),vn,inv_mul_cancel₀ gp.ne']
  · intro j;rw [real_inner_smul_left,vr];field_simp
  · rw [smul_smul,mul_inv_cancel₀ gp.ne',one_smul]
end
end LongTails.Proofs.SeparableLogisticTaggedData
end

section
open Real
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticTaggedData
noncomputable section
variable {I J E : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m:ℕ}
def raw (e:(I ⊕ Fin m) ≃ J)(x:I→E)(h:E)(i:J):E:=Sum.elim x (fun _=>h) (e.symm i)
def extra (e:(I ⊕ Fin m) ≃ J)(h:E)(i:J):EuclideanSpace ℝ (Fin m):=
  Sum.elim (fun _=>0) (tag m ‖h‖) (e.symm i)
def coeff (e:(I ⊕ Fin m) ≃ J)(a:I→ℝ)(d:ℝ)(i:J):ℝ:=Sum.elim a (fun _=>d/m) (e.symm i)
omit [DecidableEq J] [InnerProductSpace ℝ E] in
lemma nodrift (e:(I ⊕ Fin m) ≃ J)(mp:0<(m:ℝ))(x:I→E)(h:E)(f:E→ℝ):
    ∑i,f (raw e x h i) • extra e h i=0:=by
  rw [←e.sum_comp (fun i=>f (raw e x h i) • extra e h i)]
  simp [Fintype.sum_sum_type,raw,extra,←Finset.smul_sum,tagSum mp]
omit [DecidableEq J] in
lemma sums (e:(I ⊕ Fin m) ≃ J)(mp:0<(m:ℝ))(a:I→ℝ)(d:ℝ)(x:I→E)(h:E):
    (∑i,coeff e a d i)=(∑i,a i)+d ∧
    (∑i,coeff e a d i • raw e x h i)=(∑i,a i • x i)+d • h ∧
    (∑i,coeff e a d i • extra e h i)=0:=by
  have eq:(m:ℝ)*(d/m)=d:=by field_simp [mp.ne']
  constructor
  · rw [←e.sum_comp (coeff e a d)]
    simp [coeff,Fintype.sum_sum_type,nsmul_eq_mul,eq]
  constructor
  · rw [←e.sum_comp (fun i=>coeff e a d i • raw e x h i)]
    simp [coeff,raw,Fintype.sum_sum_type,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,eq]
  · rw [←e.sum_comp (fun i=>coeff e a d i • extra e h i)]
    simp [coeff,extra,Fintype.sum_sum_type,←Finset.smul_sum,tagSum mp]
omit [Fintype I] in
lemma repeatGram (e:(I ⊕ Fin m) ≃ J)(mp:0<(m:ℝ))(x:I→E)(h:E):
    ∃y:J→EuclideanSpace ℝ J,
      (∀i j,⟪y i,y j⟫=⟪raw e x h i,raw e x h j⟫+⟪extra e h i,extra e h j⟫) ∧
      (∀i j,⟪y (e (.inl i)),y (e (.inl j))⟫=⟪x i,x j⟫) ∧
      (∀i j,⟪y (e (.inl i)),y (e (.inr j))⟫=⟪x i,h⟫) ∧
      (∀i j,⟪y (e (.inr i)),y (e (.inr j))⟫=if i=j then (m:ℝ)*‖h‖^2 else 0):=by
  obtain ⟨y,eq⟩:=realize (raw e x h) (extra e h)
  refine ⟨y,eq,?_,?_,?_⟩
  · intro i j;simp [eq,raw,extra]
  · intro i j;simp [eq,raw,extra]
  · intro i j;simp [eq,raw,extra,tagGram mp]
end
end LongTails.Proofs.SeparableLogisticTaggedData
end
