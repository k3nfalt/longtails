import LongTails.Proofs.SeparableLogisticReflectingPairs.Priority
open LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticReflectingPairs
noncomputable section
variable {d r:ℕ}
abbrev Label (d:ℕ):=Fin (d+1)×Bool
def right (i:Fin (d+1)):Fin (d+1):=⟨min (i.val+1) d,by omega⟩
def left (i:Fin (d+1)):Fin (d+1):=⟨i.val-1,by omega⟩
def aim (e:Fin (d+1)→Fin (d+1)) (x:Label d):Label d:=(e x.1,!x.2)
def move (tag:Label d ≃ Fin r)(e:Fin (d+1)→Fin (d+1))(i:Fin r):Fin r:=tag (aim e (tag.symm i))
def flux (tag:Label d ≃ Fin r)(s u:ℝ)(i j:Fin r):ℝ:=
  (if j=move tag id i then 1-s-2*u else 0)+
  (if j=move tag right i then u else 0)+(if j=move tag left i then u else 0)
def level (tag:Label d ≃ Fin r)(i:Fin r):ℕ:=(tag.symm i).1.val

lemma mass (tag:Label d ≃ Fin r)(s u:ℝ)(i:Fin r)(v:Fin r→ℝ):
    ∑j,flux tag s u i j*v j=(1-s-2*u)*v (move tag id i)+u*v (move tag right i)+u*v (move tag left i):=by
  simp [flux,add_mul,ite_mul,Finset.sum_add_distrib]
lemma same (tag:Label d ≃ Fin r)(s u:ℝ)(i:Fin r):flux tag s u i i=0:=by
  have ne (e:Fin (d+1)→Fin (d+1)):i≠move tag e i:=by
    intro h
    have hh:=congrArg (fun j=>(tag.symm j).2) h
    simp only [move,aim,Equiv.symm_apply_apply] at hh
    generalize (tag.symm i).2=B at hh
    cases B <;> contradiction
  simp [flux,ne]
lemma nonneg (tag:Label d ≃ Fin r){s u:ℝ}(middle:0≤1-s-2*u)(up:0≤u)(i j:Fin r):
    0≤flux tag s u i j:=by dsimp only [flux];positivity
lemma row (tag:Label d ≃ Fin r)(s u:ℝ)(i:Fin r):∑ j,flux tag s u i j=1-s:=by
  have h:=mass tag s u i (fun _=>1)
  simp only [mul_one] at h;linarith only [h]

private lemma aimEq (tag:Label d ≃ Fin r)(e:Fin (d+1)→Fin (d+1))(i j:Fin r):
    j=move tag e i ↔ (tag.symm j).1.val=(e (tag.symm i).1).val ∧ (tag.symm j).2= !(tag.symm i).2:=by
  rw [←tag.symm.injective.eq_iff]
  simp only [move,Equiv.symm_apply_apply,aim,Prod.ext_iff,Fin.ext_iff]
lemma symm (tag:Label d ≃ Fin r)(s u:ℝ)(i j:Fin r):flux tag s u i j=flux tag s u j i:=by
  have ai:((tag.symm i).1:ℕ)≤d:=by omega
  have aj:((tag.symm j).1:ℕ)≤d:=by omega
  by_cases e:((tag.symm i).1:ℕ)=((tag.symm j).1:ℕ)
  · have eq:(tag.symm i).1=(tag.symm j).1:=Fin.ext e
    unfold flux
    simp only [aimEq,id_eq,eq]
    cases (tag.symm i).2 <;> cases (tag.symm j).2 <;> simp
  · have a:(((tag.symm j).1:ℕ)=(right (tag.symm i).1).val) ↔ (((tag.symm i).1:ℕ)=(left (tag.symm j).1).val):=by dsimp [left,right];omega
    have b:(((tag.symm j).1:ℕ)=(left (tag.symm i).1).val) ↔ (((tag.symm i).1:ℕ)=(right (tag.symm j).1).val):=by dsimp [left,right];omega
    simp only [flux,aimEq,id_eq,Ne.symm e,e,false_and,ite_false,zero_add,a,b]
    cases (tag.symm i).2 <;> cases (tag.symm j).2 <;> simp [add_comm]
lemma leak (tag:Label d ≃ Fin r)(s u:ℝ)(i:Fin r)(k:ℕ)(ik:level tag i≤k)(kd:k<d):
    ∑j∈PriorityStock.suffix (level tag) (k+1),flux tag s u i j≤(if level tag i=k then u else 0):=by
  have lev (e:Fin (d+1)→Fin (d+1)):level tag (move tag e i)=(e (tag.symm i).1).val:=by simp [move,aim,level]
  change (tag.symm i).1.val≤k at ik
  have n1:move tag id i∉PriorityStock.suffix (level tag) (k+1):=by simp only [PriorityStock.suffix,Finset.mem_filter,Finset.mem_univ,true_and,lev,id_eq];omega
  have n2:move tag left i∉PriorityStock.suffix (level tag) (k+1):=by simp only [PriorityStock.suffix,Finset.mem_filter,Finset.mem_univ,true_and,lev,left];omega
  have n3:move tag right i∈PriorityStock.suffix (level tag) (k+1) ↔ level tag i=k:=by simp only [PriorityStock.suffix,Finset.mem_filter,Finset.mem_univ,true_and,lev,right];change _ ↔ (tag.symm i).1.val=k;omega
  simp [flux,Finset.sum_add_distrib,n1,n2,n3]

end
end LongTails.Proofs.SeparableLogisticReflectingPairs
