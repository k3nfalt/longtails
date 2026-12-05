import LongTails.Proofs.SeparableLogisticEmpiricalEmbedding
import LongTails.Proofs.SeparableLogisticPeriodicGram

namespace LongTails.Proofs.SeparableLogisticPeriodicWitness

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution SeparableLogisticStable

variable {ι J:Type*} [Fintype ι] [Fintype J] {p:Params}

lemma realize (m:ι→ℕ) (mp:∀i,0<m i) (count:∑i,m i=(p.n:ℕ))
    (x:ι→EuclideanSpace ℝ J) (u:EuclideanSpace ℝ J) (a r:ι)
    {g h η:ℝ} (gp:0<g) (Rp:0<p.R) (scale:p.R*g=p.γ) (hp:0<h) (stepSize:h=η*p.R^2)
    (un:‖u‖=1) (norm:∀i,‖x i‖≤1) (sep:∀i,g≤⟪u,x i⟫) (anchor:x a=g • u) (radius:‖x r‖=1)
    (G:ι→ι→ℝ) (gram:∀j i,⟪x j,x i⟫=G j i)
    (b:ι→ℝ) (init:∀i,(∑j,(h*(m j/(p.n:ℝ))/2)*G j i)=b i)
    (q:ℕ→ι→ℝ) (T:ℕ) (cal:∀t<T,∀i,
      h*(m i/(p.n:ℝ))*Real.sigmoid (-(b i+∑s∈Finset.range t,∑j,q s j*G j i))=q t i)
    (big:∀t<T,∃i,p.ε*h<q t i) (he:p.ε<Real.log 2) :
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  classical
  let S:=Submodule.span ℝ (Set.range x)
  have hu:u∈S := by
    have ha:g • u∈S:=anchor ▸ Submodule.subset_span (Set.mem_range_self a)
    simpa [smul_smul,gp.ne'] using S.smul_mem g⁻¹ ha
  obtain ⟨I,iu,ix,ip⟩:=SeparableLogisticRowSpan.compress p x u un hu m mp count
  let e:=SeparableLogisticGroupedData.index m (p:=p) count
  let D:=SeparableLogisticGroupedData.data p m e I x
  have hd:=SeparableLogisticGroupedData.exact m e mp I x u a r Rp gp scale iu ix ip norm sep anchor radius
  let v0:=∑j,(h*(m j/(p.n:ℝ))/2) • x j
  let v:=fun t:ℕ=>v0+∑s∈Finset.range t,∑j,q s j • x j
  have score t i : ⟪v t,x i⟫=b i+∑s∈Finset.range t,∑j,q s j*G j i := by
    simp only [v,v0,inner_add_left,sum_inner,real_inner_smul_left,gram,init]
  have path (t:ℕ) (ht:t≤T) : (step D η)^[t+1] 0=p.R⁻¹ • I (v t) := by
    induction t with
    | zero =>
      have z:(0:Point p)=p.R⁻¹ • I 0:=by simp
      rw [Function.iterate_one,z,SeparableLogisticGroupedData.update m e I x ip Rp η h stepSize]
      norm_num [v,v0,Real.sigmoid_def,div_eq_mul_inv]
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih (by omega),SeparableLogisticGroupedData.update m e I x ip Rp η h stepSize]
      simp only [score,cal t (by omega),v,Finset.sum_range_succ,add_assoc]
  have miss (t:ℕ) (ht:t≤T) : p.ε<loss D ((step D η)^[t] 0) := by
    cases t with
    | zero=>simpa only [Function.iterate_zero,Function.id_def,loss_zero] using he
    | succ t=>
      rw [path t (by omega),SeparableLogisticGroupedData.risk m e I x ip Rp]
      obtain ⟨i,hi⟩:=big t (by omega)
      rw [←cal t (by omega) i,←score] at hi
      have smaller:=mul_le_mul_of_nonneg_left (weight_le_term ⟪v t,x i⟫) (show 0≤(m i:ℝ)/(p.n:ℝ) by positivity)
      have wk:p.ε<(m i/(p.n:ℝ))*Real.sigmoid (-⟪v t,x i⟫) := by
        by_contra! neg
        linarith only [mul_le_mul_of_nonneg_right neg hp.le,hi,show h*(m i/(p.n:ℝ))*Real.sigmoid (-⟪v t,x i⟫)=(m i/(p.n:ℝ))*Real.sigmoid (-⟪v t,x i⟫)*h by ring]
      exact (wk.trans_le smaller).trans_le (Finset.single_le_sum
        (fun j _=>mul_nonneg (show 0≤(m j:ℝ)/(p.n:ℝ) by positivity) ((Real.sigmoid_nonneg _).trans (weight_le_term ⟪v t,x j⟫))) (Finset.mem_univ i))
  refine ⟨⟨D,hd⟩,fun t ht=>?_⟩
  change p.ε<loss D ((stoppedStep D η)^[t] 0)
  rw [stopped_of_miss D η t (fun j hj=>miss j (by omega))]
  exact miss t ht

lemma of_gram [DecidableEq ι] (m:Option ι→ℕ) (mp:∀i,0<m i) (count:∑i,m i=(p.n:ℕ))
    (r:ι) {g h η:ℝ} (gp:0<g) (Rp:0<p.R) (scale:p.R*g=p.γ) (hp:0<h) (stepSize:h=η*p.R^2)
    (G:Option ι→Option ι→ℝ) (ax:∀i,G none i=g^2) (xa:∀i,G i none=g^2)
    (diag:∀i,G i i≤1) (unit:G (some r) (some r)=1)
    (ps:Matrix.PosSemidef (fun i j:ι=>G (some i) (some j)-g^2))
    (b:Option ι→ℝ) (init:∀i,(∑j,(h*(m j/(p.n:ℝ))/2)*G j i)=b i)
    (q:ℕ→Option ι→ℝ) (T:ℕ) (cal:∀t<T,∀i,
      h*(m i/(p.n:ℝ))*Real.sigmoid (-(b i+∑s∈Finset.range t,∑j,q s j*G j i))=q t i)
    (big:∀t<T,∃i,p.ε*h<q t i) (he:p.ε<Real.log 2) :
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨v,u,un,uv,vv⟩:=SeparableLogisticPeriodicGram.physical _ g ps
  let x:=fun i:Option ι=>i.elim (g • u) v
  have sep (i):⟪u,x i⟫=g := by cases i <;> simp [x,real_inner_smul_right,un,uv]
  have gram (i j):⟪x i,x j⟫=G i j := by
    cases i with
    | none=>rw [show x none=g • u from rfl,real_inner_smul_left,sep,ax,sq]
    | some k=>
      cases j with
      | none=>rw [real_inner_comm,show x none=g • u from rfl,real_inner_smul_left,sep,xa,sq]
      | some l=>exact (vv k l).trans (sub_add_cancel _ _)
  have sqn i : ‖x i‖^2=G i i:=by rw [←real_inner_self_eq_norm_sq,gram]
  exact realize m mp count x u none (some r) gp Rp scale hp stepSize un
    (fun i=>by nlinarith only [sqn i,diag i]) (fun i=>(sep i).ge) rfl
    (by nlinarith only [sqn (some r),unit,norm_nonneg (x (some r))]) G gram b init q T cal big he

end LongTails.Proofs.SeparableLogisticPeriodicWitness
