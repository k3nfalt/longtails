import LongTails.Proofs.SeparableLogisticObtuseRates.Product

open Real InnerProductSpace Matrix
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]{n:ℕ}

lemma detInnovation (x:Fin n→E) (li:LinearIndependent ℝ x):
    (gram ℝ x).det=(∏i,‖gramSchmidt ℝ x i‖)^2:=by
  let A:Matrix (Fin n) (Fin n) ℝ:=fun i j=>⟪gramSchmidtNormed ℝ x j,x i⟫
  have fact:gram ℝ x=A*A.transpose:=by
    ext i j
    rw [gram_apply,Matrix.mul_apply]
    change ⟪x i,x j⟫=∑k,A i k*A j k
    have h:=congrArg (fun v:E=>⟪v,x j⟫) (LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.reconstruction x li i)
    simpa only [sum_inner,real_inner_smul_left,A] using h.symm
  have low:A.IsLowerTriangular:=by
    intro i j h
    change i<j at h
    change ⟪gramSchmidtNormed ℝ x j,x i⟫=0
    simp only [gramSchmidtNormed,real_inner_smul_left,gramSchmidt_inv_triangular ℝ x h,mul_zero]
  have diag(i):A i i=‖gramSchmidt ℝ x i‖:=LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.diagonal x li i
  rw [fact,Matrix.det_mul,Matrix.det_transpose,Matrix.det_of_isLowerTriangular A low,←sq]
  simp only [diag]


end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]{n m:ℕ}
lemma invisible (x:Fin n → E)(h:E)(i:Fin n)(before:∀j,j < i → ⟪h,x j⟫=0):
    ⟪h,x i⟫=⟪h,gramSchmidt ℝ x i⟫:=by
  have zero(k:Fin n)(kf:k < i): ⟪h,gramSchmidt ℝ x k⟫=0:=by
    suffices ∀v∈Submodule.span ℝ (x '' Set.Iic k), ⟪h,v⟫=0 from this _ (gramSchmidt_mem_span ℝ x (le_refl k))
    intro v g
    induction g using Submodule.span_induction with
    | mem y hy=>rcases hy with ⟨j,jk,rfl⟩;exact before j (lt_of_le_of_lt jk kf)
    | zero=>exact inner_zero_right _
    | add y z _ _ hy hz=>rw [inner_add_right,hy,hz,add_zero]
    | smul r y _ hy=>rw [real_inner_smul_right,hy,mul_zero]
  rw [gramSchmidt_def'' ℝ x i]
  simp only [inner_add_right,inner_sum,real_inner_smul_right,RCLike.ofReal_real_eq_id,id_eq]
  rw [Finset.sum_eq_zero (fun j hj=>mul_eq_zero_of_right _ (zero j (Finset.mem_Iio.mp hj))),add_zero]
lemma innovationLower (x:Fin n → E)(h:E)(i:Fin n)(unit:‖h‖≤1)(before:∀j,j < i → ⟪h,x j⟫=0):
    |⟪h,x i⟫| ≤ ‖gramSchmidt ℝ x i‖:=by
  rw [invisible x h i before]
  exact (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) unit)

lemma rowInnovation_le (x:Fin n → E)(li:LinearIndependent ℝ x)(y:Fin m → E)(i:Fin n)(j:Fin m)
    (same:x i=y j)(span:∀k,k < j → ∃h,h < i  ∧  y k=x h):
    ‖gramSchmidt ℝ x i‖≤‖gramSchmidt ℝ y j‖:=by
  let v:=gramSchmidtNormed ℝ x i
  have id:⟪v,y j⟫=‖gramSchmidt ℝ x i‖:=same ▸ LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.diagonal x li i
  have result:=innovationLower y v j ((gramSchmidtNormed_unit_length (𝕜:=ℝ) i li).le)
    (fun k kj=>by
      obtain ⟨t,ti,eq⟩:=span k kj
      rw [eq];dsimp only [v,gramSchmidtNormed]
      simp only [real_inner_smul_left,gramSchmidt_inv_triangular ℝ x ti,mul_zero])
  simpa only [id,abs_norm] using result

lemma reorder {k:ℕ} (g:Fin m → E)(b:Fin k → E)
    (li:LinearIndependent ℝ (Fin.append g b)):
    let l:=Fin.append b g
    let r:=Fin.append g b
    LinearIndependent ℝ l  ∧  (∏i,‖gramSchmidt ℝ l i‖)=(∏i,‖gramSchmidt ℝ r i‖):=by
  intro l r
  let p:Fin (k+m)≃Fin (m+k):=finAddFlip
  have same:l=r ∘ p:=by
    funext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simp [l,r,p,finAddFlip_apply_castAdd]
    · simp [l,r,p,finAddFlip_apply_natAdd]
  have li':LinearIndependent ℝ l:=same ▸ li.comp p p.injective
  refine ⟨li',?_⟩
  have id:(Matrix.gram ℝ l).det=(Matrix.gram ℝ r).det:=by rw [same];exact Matrix.det_submatrix_equiv_self p (Matrix.gram ℝ r)
  rw [detInnovation _ li',detInnovation _ li] at id
  exact (sq_eq_sq₀ (Finset.prod_nonneg fun _ _=>norm_nonneg _) (Finset.prod_nonneg fun _ _=>norm_nonneg _)).mp id
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]{m k:ℕ}
lemma taggedIndependent (x:Fin m → E)(li:LinearIndependent ℝ x)(b z:Fin k → E){t:ℝ}(tp:0 < t)
    (good:∀s i,⟪z s,x i⟫=0)(bad:∀s r,⟪z s,b r⟫=if s=r then t else 0):
    LinearIndependent ℝ (Fin.append x b):=by
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro c rel i
  rw [Fin.sum_univ_add] at rel
  simp only [Fin.append_left,Fin.append_right] at rel
  have one(s):c (Fin.natAdd m s)=0:=by
    have eq:=congrArg (fun v:E=>⟪z s,v⟫) rel
    simp only [inner_add_right,inner_sum,real_inner_smul_right,good,mul_zero,Finset.sum_const_zero,
      zero_add,bad,mul_ite,Finset.sum_ite_eq,Finset.mem_univ,ite_true,inner_zero_right] at eq
    exact (mul_eq_zero.mp eq).resolve_right tp.ne'
  simp only [one,zero_smul,Finset.sum_const_zero,add_zero] at rel
  exact Fin.addCases (li (fun j=>c (j.castAdd k)) rel) one i

lemma tagVolume (x:Fin m → E)(li:LinearIndependent ℝ x)(b z:Fin k → E){t R:ℝ}(tp:0 < t)
    (zu:∀s,‖z s‖ ≤ 1)(good:∀s i,⟪z s,x i⟫=0)(bad:∀s r,⟪z s,b r⟫=if s=r then t else 0)
    (rad:∀s,‖b s‖ ≤ R):
    let l:=Fin.append b x
    let d:=fun i=>‖gramSchmidt ℝ x i‖
    let e:=fun i=>‖gramSchmidt ℝ l (Fin.natAdd k i)‖
    (∀i,0 < e i ∧ e i ≤ d i) ∧ (∏i,(d i/e i)^2) ≤ (R/t)^(2*k):=by
  classical
  intro l d e
  let r:=Fin.append x b
  have ir:=taggedIndependent x li b z tp good bad
  obtain ⟨il,eq⟩:=reorder x b ir
  change (∏i,‖gramSchmidt ℝ l i‖)=(∏i,‖gramSchmidt ℝ r i‖) at eq
  have before(i:Fin m):‖gramSchmidt ℝ r (i.castAdd k)‖=d i:=by
    apply le_antisymm
    · exact rowInnovation_le r ir x _ i (Fin.append_left ..)
        (fun j ji=>⟨j.castAdd k,ji,(Fin.append_left ..).symm⟩)
    · apply rowInnovation_le x li r i _ (Fin.append_left ..).symm
      intro j hj
      have bound:j.val < m:=lt_trans (show j.val < i.val from hj) i.isLt
      let a:Fin m:=⟨j.val,bound⟩
      have id:j=a.castAdd k:=Fin.ext rfl
      exact ⟨a,hj,id ▸ Fin.append_left ..⟩
  have ep i:0 < e i:=norm_pos_iff.mpr (gramSchmidt_ne_zero _ il)
  have cost i:e i ≤ d i:=rowInnovation_le l il x _ i (Fin.append_right ..)
    (fun j ji=>⟨Fin.natAdd k j,by rw [Fin.natAdd_lt_natAdd_iff];exact ji,(Fin.append_right ..).symm⟩)
  refine ⟨fun i=>⟨ep i,cost i⟩,?_⟩
  have upper(i:Fin k):‖gramSchmidt ℝ l (i.castAdd m)‖ ≤ R:=by
    have s:=real_inner_le_norm (gramSchmidtNormed ℝ l (i.castAdd m)) (l (i.castAdd m))
    rw [LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.diagonal _ il,gramSchmidtNormed_unit_length _ il,one_mul] at s
    exact s.trans (by simpa only [l,Fin.append_left] using rad i)
  have lower(i:Fin k):t ≤ ‖gramSchmidt ℝ r (Fin.natAdd m i)‖:=by
    have est:=innovationLower r (z i) (Fin.natAdd m i) (zu i) (fun j=>Fin.addCases
      (fun a _=>by simpa [r] using good i a)
      (fun a h=>by rw [Fin.natAdd_lt_natAdd_iff] at h;simp only [r,Fin.append_right,bad,ite_eq_right h.ne']) j)
    simpa only [r,Fin.append_right,bad,eq_self,ite_true,abs_of_pos tp] using est
  rw [Fin.prod_univ_add,Fin.prod_univ_add (fun i=>‖gramSchmidt ℝ r i‖)] at eq
  simp_rw [before] at eq
  have hp:0 < ∏i,e i:=Finset.prod_pos (fun i _=>ep i)
  have lb:t^k ≤ ∏i,‖gramSchmidt ℝ r (Fin.natAdd m i)‖:=by
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _ : Fin k=>t) (fun _ _=>tp.le) (fun i _=>lower i)
  have ub:(∏i:Fin k,‖gramSchmidt ℝ l (i.castAdd m)‖) ≤ R^k:=by
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (g:=fun _ : Fin k=>R) (fun _ _=>norm_nonneg _) (fun i _=>upper i)
  have moving:(∏i,d i)*t^k ≤ R^k*(∏i,e i):=(mul_le_mul_of_nonneg_left lb
    (Finset.prod_nonneg fun _ _=>norm_nonneg _)).trans (eq.symm.le.trans (mul_le_mul_of_nonneg_right ub hp.le))
  have price:(∏i,d i/e i) ≤ (R/t)^k:=by
    rw [Finset.prod_div_distrib,div_pow,div_le_div_iff₀ hp (pow_pos tp _)];exact moving
  rw [Finset.prod_pow,mul_comm 2 k,pow_mul]
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _=>div_nonneg (norm_nonneg _) (ep i).le) price _
end
end LongTails.Proofs.SeparableLogisticPositiveSupport
