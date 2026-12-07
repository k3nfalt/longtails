import LongTails.Proofs.SeparableLogisticTaggedData.Geometry
import LongTails.Proofs.SeparableLogisticInstances
import LongTails.Proofs.SeparableLogisticNormalization

section
open Real
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs
open LongTails.Proofs.SeparableLogisticNormalization LongTails.Proofs.SeparableLogisticInstances
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticTaggedData
noncomputable section
variable {I:Type} [Fintype I] {p:Params} {m:ℕ}
def obtuse (D:Data p):Prop:=∀i j,i≠j → ⟪signed D i,signed D j⟫≤0
lemma asData (e:(I ⊕ Fin m) ≃ Fin p.n)(mp:0<(m:ℝ))(x:I→Point p)(h:Point p)
    (d:I→ℝ)(t:ℝ)(dn:∀i,0≤d i)(tn:0≤t)(one:(∑i,d i)+t=1)
    (u:Point p)(gp:0<p.γ)(axis:∀i,⟪u,x i⟫=p.γ)(ah:⟪u,h⟫=p.γ)
    (center:(∑i,d i • x i)+t • h=p.γ • u)(rp:0≤p.R)
    (xc:∀i,‖x i‖≤p.R)(hc:(m:ℝ)*‖h‖^2≤p.R^2)
    (touch:(∃i,p.R≤‖x i‖) ∨ (m:ℝ)*‖h‖^2=p.R^2)
    (off:∀i j,i≠j → ⟪x i,x j⟫≤0)(cross:∀i,⟪x i,h⟫≤0):
    ∃D:Instance p,obtuse D.val ∧ ∀B t j,
      ⟪SeparableLogisticTrajectory.point (signed D.val) B t,signed D.val j⟫=
        ⟪SeparableLogisticTrajectory.point (raw e x h) B t,raw e x h j⟫:=by
  classical
  obtain ⟨y,eq,cc,ch,hh⟩:=repeatGram e mp x h
  obtain ⟨tot,ctr,zero⟩:=sums e mp d t x h
  have read (i):⟪u,raw e x h i⟫=p.γ:=by
    obtain ⟨j,rfl⟩:=e.surjective i
    cases j <;> simp [raw,axis,ah]
  obtain ⟨v,unit,rd,bar⟩:=bary _ _ _ eq (coeff e d t) (tot.trans one) zero u gp read (ctr.trans center)
  let D:Data p:=⟨y,fun _=>true⟩
  have row(i):signed D i=y i:=by simp [D,signed]
  have mar:margin D=p.γ:=by
    apply margin_of_barycenter D v id (coeff e d t) gp.le unit
    · intro i;rw [row,rd]
    · intro i
      obtain ⟨j,rfl⟩:=e.surjective i
      cases j <;>simp [coeff,dn,div_nonneg tn mp.le]
    · exact tot.trans one
    · simpa only [row,id] using bar
  have ncore(i):‖y (e (.inl i))‖=‖x i‖:=by
    have sq:=cc i i;rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at sq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq
  have nhelp(i):‖y (e (.inr i))‖^2=(m:ℝ)*‖h‖^2:=by
    have sq:=hh i i;simpa only [real_inner_self_eq_norm_sq,ite_true] using sq
  have rad:radius D=p.R:=by
    have top(i):‖D.x i‖≤p.R:=by
      obtain ⟨j,rfl⟩:=e.surjective i
      cases j with
      | inl i=>exact (ncore i).le.trans (xc i)
      | inr j=>exact (sq_le_sq₀ (norm_nonneg _) rp).mp ((nhelp j).le.trans hc)
    rcases touch with ⟨i,hit⟩|hit
    · exact radius_of_witness D top _ (hit.trans (ncore i).ge)
    · have mn:0<m:=by exact_mod_cast mp
      let i:Fin m:=⟨0,mn⟩
      exact radius_of_witness D top _ ((sq_le_sq₀ rp (norm_nonneg _)).mp ((nhelp i).trans hit).ge)
  refine ⟨⟨D,mar,rad⟩,?_,?_⟩
  · intro i j ne
    obtain ⟨i,rfl⟩:=e.surjective i
    obtain ⟨j,rfl⟩:=e.surjective j
    rw [row,row]
    cases i with
    | inl i=>cases j with
      | inl j=>rw [cc];apply off;intro s;exact ne (by rw [s])
      | inr j=>rw [ch];apply cross
    | inr i=>cases j with
      | inl j=>rw [real_inner_comm,ch];apply cross
      | inr j=>
        have ij:i≠j:=fun s=>ne (by rw [s])
        simp [hh,ij]
  · intro B t j
    simpa only [show signed D=y from funext row] using scores _ _ _ eq (nodrift e mp x h) B t j
end
end LongTails.Proofs.SeparableLogisticTaggedData
end

section
open Real
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs
open LongTails.Proofs.SeparableLogisticNormalization LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticTaggedData
variable {p:Params}
lemma lossEq (I J:Data p)
    (trace:∀B t j,⟪SeparableLogisticTrajectory.point (signed J) B t,signed J j⟫=
      ⟪SeparableLogisticTrajectory.point (signed I) B t,signed I j⟫) (η:ℝ)(t:ℕ):
    loss J ((step J η)^[t] 0)=loss I ((step I η)^[t] 0):=by
  classical
  let B:=η/(p.n:ℝ)
  have n0:(p.n:ℝ)≠0:=by exact_mod_cast p.n.ne_zero
  have it (D:Data p):(step D η)^[t] 0 =B • SeparableLogisticTrajectory.point (signed D) B t:=by
    have h:=path_scaled D (signed D) one_ne_zero (fun i=>(one_smul ℝ _).symm) B t
    have mult:B*(p.n:ℝ)=η:=div_mul_cancel₀ _ n0
    simpa only [one_pow,div_one,mult] using h
  simp only [loss,it,real_inner_smul_left,trace]
lemma failReplay (I J:Data p)
    (trace:∀B t j,⟪SeparableLogisticTrajectory.point (signed J) B t,signed J j⟫=
      ⟪SeparableLogisticTrajectory.point (signed I) B t,signed I j⟫) {η:ℝ}{T:ℕ}
    (miss:∀j≤T,p.ε<loss I ((step I η)^[j] 0)) :
    ∀j≤T,p.ε<loss J ((stoppedStep J η)^[j] 0):=by
  intro j hj
  have m i (hi:i≤T):p.ε<loss J ((step J η)^[i] 0):=(lossEq I J trace η i).symm ▸ miss i hi
  rw [stopped_of_miss J _ j (fun i hi=>m i (hi.le.trans hj))]
  exact m j hj
end LongTails.Proofs.SeparableLogisticTaggedData
end
