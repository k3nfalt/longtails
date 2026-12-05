import LongTails.Proofs.SeparableLogisticEmpiricalEmbedding
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarHelper

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarData
noncomputable section
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution SeparableLogisticStable
open SeparableLogisticPhysicalInverse
open scoped RealInnerProductSpace
variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

lemma realize {p:Params} {η g:ℝ} (rp:0<p.R) (gp:0<g) (exactγ:p.R*g=p.γ)
    (x:I→E) (c:I→ℕ) (pos:∀i,0<c i) (pop:∑i,c i=(p.n:ℕ))
    (u:E) (length:‖u‖=1) (unit:∀i,‖x i‖≤1) (sep:∀i,g≤⟪u,x i⟫)
    (j k:I) (short:x j=g • u) (full:‖x k‖=1) (m:I→ℝ)
    (weights:∀i,m i=η*p.R^2*((c i:ℝ)/(p.n:ℝ))) {T:ℕ}
    (miss:∀t≤T,p.ε<∑i,((c i:ℝ)/(p.n:ℝ))*term ⟪(forward x m)^[t] 0,x i⟫):
    ∃D:Instance p,∀t≤T,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  classical
  let e:=(stdOrthonormalBasis ℝ E).repr
  let y(i:I):=e (x i)
  have small:y j=g • e u:=by change e (x j)=_;rw [short,map_smul]
  let S:=Submodule.span ℝ (Set.range y)
  have member:e u ∈ S:=by
    have h:y j∈S:=Submodule.subset_span (Set.mem_range_self _)
    rw [small] at h
    simpa only [smul_smul,inv_mul_cancel₀ gp.ne',one_smul] using S.smul_mem g⁻¹ h
  obtain ⟨H,hn,norm,dot⟩:=SeparableLogisticRowSpan.compress p y (e u) ((e.norm_map _).trans length) member c pos pop
  let f:=SeparableLogisticGroupedData.index c (p:=p) pop
  let D:=SeparableLogisticGroupedData.data p c f H y
  have geom:margin D=p.γ ∧ radius D=p.R:=
    SeparableLogisticGroupedData.exact c f pos H y (e u) j k rp gp exactγ hn norm dot
      (fun i=>(e.norm_map _).le.trans (unit i)) (fun i=>(sep i).trans_eq (e.inner_map_map ..).symm) small ((e.norm_map _).trans full)
  have path(t:ℕ):(step D η)^[t] 0=p.R⁻¹ • H (e ((forward x m)^[t] 0)):=by
    induction t with
    | zero=>simp
    | succ t ih=>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (forward x m),ih]
      rw [SeparableLogisticGroupedData.update c f H y dot rp η (η*p.R^2) rfl]
      simp only [forward,SeparableLogisticPhysicalInverse.grad,map_add,map_sum,map_smul,weights,y,e.inner_map_map]
  have fail t (ht:t≤T): p.ε<loss D ((step D η)^[t] 0):=by
    rw [path,SeparableLogisticGroupedData.risk c f H y dot rp]
    simpa only [y,e.inner_map_map] using miss t ht
  exact ⟨⟨D,geom⟩,fun t ht=>by
    change p.ε<loss D ((stoppedStep D η)^[t] 0)
    rw [stopped_of_miss D η t (fun j h=>fail j (by omega))];exact fail t ht⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarData
