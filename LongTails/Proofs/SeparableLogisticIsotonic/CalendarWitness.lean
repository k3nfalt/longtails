import LongTails.Proofs.SeparableLogisticIsotonic.CalendarReplay
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarData
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarFrame
noncomputable section
open CalendarTrace CalendarLaunch CalendarHelper LogisticRenewal.Motif SeparableLogisticPhysicalInverse
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution SeparableLogisticStable
open scoped RealInnerProductSpace
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def copies (m:I→ℕ) (k:ℕ) : Option (I⊕Bool)→ℕ :=fun i=>i.elim k (Sum.elim m (fun _=>1))
omit [DecidableEq I] in
lemma copies_sum (m:I→ℕ) (k:ℕ): (∑i,copies m k i)=k+(∑i,m i)+2:=by
  simp [copies,Fintype.sum_option,Fintype.sum_sum_type,add_assoc]

lemma witness {p:Params} (A:Trace I E) (w:E) (m:I→ℕ) (k:ℕ) (s:I→ℝ)
    {η B Q G b c g:ℝ} (eta:B=η*p.R^2/(p.n:ℝ)) (qp:128≤Q) (BQ:0<B) (bank:Q=B*k)
    (pop:k+(∑i,m i)+2=(p.n:ℕ)) (counts:(∑i,B*(m i:ℝ))+2*B≤Q/64) (mp:∀i,0<m i)
    (rp:0<p.R) (gp:0<g) (exactγ:p.R*g=p.γ) (gc:g^2*c=1) (he:p.ε<Real.log 2)
    (size:∀i,1/8≤‖A.row i‖ ∧ ‖A.row i‖≤1) (eq:‖A.axis‖^2+b^2=c) (cp:1≤c) (bp:4≤b)
    (normalCost:‖normal A.axis b‖≤Q) (ort:⟪w,A.axis⟫=0) (wn:‖w‖≤Q/64) (traceCost:progress A A.length≤Q/64)
    (bias:Reads A w (fun i=>s i-A.threshold i)) (sn:∀i,0≤s i)
    (hit:∀i,B*(m i:ℝ)*Real.sigmoid (-(s i))=A.dose i) (large:∀i,2048≤A.dose i)
    (gap:G≤A.gap) (cool:G≤Q/32) (pad:G*c≤Q/4*b)
    (thermal:256*((A.length:ℝ)+1)*(Q*Real.exp (-G))≤1)
    (lossFloor:∀i,2*(B*(p.n:ℝ))*p.ε<A.dose i):
    ∃D:Instance p,∀t≤A.length,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  let x:=vec A b c
  let M:=mass (fun i=>B*(m i:ℝ)) B
  obtain ⟨v,unit,sep,hot⟩:=replay A w (fun i=>B*(m i:ℝ)) s BQ qp size eq cp bp normalCost ort wn traceCost counts
    (fun i=>mul_pos BQ (Nat.cast_pos.mpr (mp i))) bias sn hit large gap cool pad thermal
  let y:=rows x M Q v
  let N:=copies m k
  let u:=g • normal A.axis b
  have cost:‖normal A.axis b‖^2=c:=(cert A.axis eq cp).1
  have norm:‖u‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp only [u];rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,cost,gc,one_pow]
  have npos:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have k1:0<k:=by
    by_contra! no;have zz:k=0:=Nat.eq_zero_of_le_zero no;rw [zz,Nat.cast_zero,mul_zero] at bank;linarith only [bank,qp]
  have total: (∑i,N i)=(p.n:ℕ):=(copies_sum m k).trans pop
  have normed:=endows A b c (fun i=>(size i).2) eq cp bp
  apply CalendarData.realize rp gp exactγ y N _ total u norm _ _ (some (.inr true)) (some (.inr false)) _ radius_norm
    (weights M Q) _ _
  · intro i;cases i with
    | none=>exact k1
    | some i=>cases i with | inl i=>exact mp i | inr _=>exact Nat.zero_lt_one
  · intro i;cases i with | none=>exact unit | some i=>exact normed.1 i
  · intro i
    have h:1≤⟪normal A.axis b,y i⟫:=by cases i with | none=>exact sep | some i=>exact (normed.2.1 i).1
    change g≤⟪g • normal A.axis b,y i⟫
    rw [real_inner_smul_left];nlinarith only [mul_le_mul_of_nonneg_left h gp.le]
  · change c⁻¹ • normal A.axis b=g • (g • normal A.axis b)
    rw [smul_smul,←pow_two]
    have cp':0<c:=zero_lt_one.trans_le cp
    have inv: g^2=c⁻¹:=by
      apply (mul_right_cancel₀ cp'.ne');rw [gc,inv_mul_cancel₀ cp'.ne']
    rw [inv]
  · intro i
    have each: weights M Q i=B*(N i:ℝ):=by
      cases i with
      | none=>exact bank
      | some j=>cases j with | inl i=>rfl | inr _=>change B=B*(1:ℕ);simp
    rw [each,eta];ring
  · intro t ht;cases t with
    | zero=>
      simp only [Function.iterate_zero_apply,inner_zero_left,term,neg_zero,Real.exp_zero,one_add_one_eq_two,←Finset.sum_mul,←Finset.sum_div,←Nat.cast_sum,total,div_self npos.ne',one_mul]
      exact he
    | succ t=>
      have tk:t<A.length:=by omega
      let i:=A.event t
      let z:=(forward y (weights M Q))^[t+1] 0
      let label:Option (I⊕Bool):=some (.inl i)
      have active:=hot t tk
      change A.dose i/2≤B*(m i:ℝ)*Real.sigmoid (-⟪z,y label⟫) at active
      have smaller:p.ε<(m i/(p.n:ℝ))*Real.sigmoid (-⟪z,y label⟫):=by
        apply lt_of_mul_lt_mul_left (a:=B*(p.n:ℝ)) _ (mul_nonneg BQ.le npos.le)
        rw [show B*(p.n:ℝ)*((m i/(p.n:ℝ))*Real.sigmoid (-⟪z,y label⟫))=B*(m i:ℝ)*Real.sigmoid (-⟪z,y label⟫) by field_simp]
        linarith only [lossFloor i,active]
      have nc:0≤(N label:ℝ)/(p.n:ℝ):=by positivity
      have first:=smaller.trans_le (mul_le_mul_of_nonneg_left (weight_le_term ⟪z,y label⟫) nc)
      exact first.trans_le (Finset.single_le_sum (fun j _=>mul_nonneg (by positivity : 0≤(N j:ℝ)/(p.n:ℝ)) (term_pos ⟪z,y j⟫).le) (Finset.mem_univ label))

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarFrame
