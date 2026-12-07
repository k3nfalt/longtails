import LongTails.Proofs.SeparableLogisticObtuseRates.Product
import LongTails.Proofs.SeparableLogisticObtuseRates.Weights

namespace LongTails.Proofs.SeparableLogisticObtuseRates

section
namespace FaceWords
noncomputable section
variable {I:Type*} [DecidableEq I]
def bill (q:Finset I→I→ℝ):List I→ℝ
| [] => 1
| i::l => q (insert i l.toFinset) i * bill q l
def choices (F:Finset I):Finset (List I) := F.toList.permutations.toFinset
lemma own (F:Finset I):F.toList∈choices F :=by simp [choices,List.mem_permutations]
lemma nonempty (F:Finset I):(choices F).Nonempty :=⟨_,own F⟩
def charge (q:Finset I→I→ℝ) (F:Finset I):ℝ := (choices F).sup' (nonempty F) (bill q)
lemma exactWord (q:Finset I→I→ℝ)(F:Finset I):
    ∃l:List I,l.Nodup ∧ l.toFinset=F ∧ charge q F=bill q l:=by
  obtain ⟨l,hl,eq⟩:=Finset.exists_mem_eq_sup' (nonempty F) (bill q)
  have pm:l.Perm F.toList:=List.mem_permutations.mp (List.mem_toFinset.mp hl)
  have dom:l.toFinset=F:=by ext i;simpa only [List.mem_toFinset,Finset.mem_toList] using (pm.mem_iff (a:=i))
  exact ⟨l,pm.nodup_iff.mpr F.nodup_toList,dom,eq⟩
lemma one (q:Finset I→I→ℝ)(qp:∀F,∀i∈F,1≤q F i)(F:Finset I) : 1≤charge q F:=by
  obtain ⟨l,_,_,eq⟩:=exactWord q F
  rw [eq]
  suffices ∀ l : List I, 1≤bill q l from this l
  intro v
  induction v with
  | nil => rfl
  | cons i l ih=>exact one_le_mul_of_one_le_of_one_le (qp _ _ (Finset.mem_insert_self ..)) ih
lemma insertPrice (q:Finset I→I→ℝ) {F:Finset I} {i:I}(fi:i∈F):
    q F i*charge q (F.erase i)≤charge q F:=by
  classical
  obtain ⟨l,nd,dom,eq⟩:=exactWord q (F.erase i)
  have no:i∉l:=by intro hi;have hh:=List.mem_toFinset.mpr hi;rw [dom] at hh;exact Finset.notMem_erase i F hh
  have tr:(i::l).Perm F.toList:=by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨no,nd⟩) F.nodup_toList).2
    intro j
    rw [←List.mem_toFinset (l:=i::l),List.toFinset_cons,dom,Finset.insert_erase fi,Finset.mem_toList]
  have c:(i::l)∈choices F:=by exact List.mem_toFinset.mpr (List.mem_permutations.mpr tr)
  have h:=Finset.le_sup' (bill q) c
  change bill q (i::l)≤charge q F at h
  simpa only [bill,dom,Finset.insert_erase fi,eq] using h
end
end FaceWords
end

section
namespace FaceWords
noncomputable section
variable {I:Type*} [DecidableEq I]
def pre {k:ℕ} (e:Fin k→I) (i:Fin k):Finset I := (Finset.Iic i).image e
lemma foldAll {n:ℕ} (e:Fin n→I)(q:Finset I→I→ℝ) :
    bill q (List.ofFn e).reverse = ∏i,q (pre e i) (e i) := by
  induction n with
  | zero =>simp [bill]
  | succ n ih =>
    let k:=fun j:Fin n=>e j.castSucc
    have same (i:Fin n):pre e i.castSucc=pre k i:=by
      ext a;simp only [pre,Finset.mem_image,Finset.mem_Iic]
      constructor
      · rintro ⟨j,le,eq⟩
        have h:j.val<n:=by exact lt_of_le_of_lt le i.isLt
        exact ⟨⟨j.val,h⟩, le,eq⟩
      · rintro ⟨j,le,eq⟩;exact ⟨j.castSucc,le,eq⟩
    have all : insert (e (Fin.last n)) (List.ofFn k).toFinset = pre e (Fin.last n) := by
      ext a;simp only [Finset.mem_insert,List.mem_toFinset,List.mem_ofFn,pre,Finset.mem_image,Finset.mem_Iic]
      constructor
      · rintro (rfl|⟨j,rfl⟩)
        · exact ⟨_,le_rfl,rfl⟩
        · exact ⟨j.castSucc,Fin.le_last _,rfl⟩
      · rintro ⟨j,_,rfl⟩
        refine Fin.lastCases (Or.inl rfl) (fun z=>Or.inr ⟨z,rfl⟩) j
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append,Fin.prod_univ_castSucc]
    change q (insert _ (List.ofFn k).reverse.toFinset) _*bill q (List.ofFn k).reverse=_
    rw [List.toFinset_reverse,all,ih k]
    simp only [k,same]
    ring
end
end FaceWords
end

section
open Real Matrix
open scoped RealInnerProductSpace
namespace AdaptiveData
noncomputable section
variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [DecidableEq I]
lemma selfPay (x:I→E) (off:∀i j,i≠j→⟪x i,x j⟫≤0) {C:ℝ} (a:Finset I→I→ℝ)
    (fits:∀F,Solver x C F (a F)) (F:Finset I) {i:I} (mem:i∈F):
    scalarCharge x a F i=a F i*‖x i‖^2 := by
  have ei:=(fits F).eq i mem
  have zz:∑j∈Finset.univ.erase i, a F j*⟪x i,x j⟫≤0:=Finset.sum_nonpos (fun j hj=>
    mul_nonpos_of_nonneg_of_nonpos ((fits F).nn j) (off i j (Ne.symm (Finset.mem_erase.mp hj).1)))
  have sm:=Finset.sum_erase_add (s:=Finset.univ) (f:=fun j=>a F j*⟪x i,x j⟫) (Finset.mem_univ i)
  apply max_eq_right
  rw [real_inner_self_eq_norm_sq] at sm
  linarith only [sm,zz,ei]
lemma wordPrice {k:ℕ} (e:Fin k→I) (inj:Function.Injective e) (x:I→E)
    (rad:∀i,‖x i‖≤1) (off:∀i j,i≠j→⟪x i,x j⟫≤0) (u:E) (un:‖u‖≤1)
    {g C W:ℝ} (gp:0<g) (Wpos:0<W) (marg:∀i,g≤⟪u,x i⟫)
    (budget:1/g^2≤(k:ℝ)*W^2) (a:Finset I→I→ℝ)(sol:∀F,Solver x C F (a F)):
    FaceWords.bill (fun F i=>16*(levels C:ℝ)*scalarCharge x a F i) (List.ofFn e).reverse ≤
      (16*(levels C:ℝ)*(exp 2*W))^k := by
  classical
  let l:=fun j:Fin k=>‖x (e j)‖
  have lp j:0<l j:=gp.trans_le ((marg _).trans ((real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) un)))
  let y:=fun j:Fin k=>(l j)⁻¹ • x (e j)
  have norm j:‖y j‖=1:=by simp [y,l,norm_smul,(lp j).ne']
  have scale j:l j • y j=x (e j):=by simp [y,smul_smul,(lp j).ne']
  have neg i j (h:i≠j):⟪y i,y j⟫≤0:=by
    dsimp only [y];rw [real_inner_smul_left,real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (lp i)).le (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (lp j)).le (off _ _ (fun h'=>h (inj h'))))
  have support i:g≤⟪u,y i⟫:=by
    dsimp only [y];rw [real_inner_smul_right,←div_eq_inv_mul,le_div_iff₀ (lp i)]
    exact (mul_le_of_le_one_right gp.le (rad _)).trans (marg _)
  have pd:=LongTails.Proofs.SeparableLogisticMarked.ObtuseClock.definite (gram ℝ y) (isHermitian_gram ..)
    neg g gp (LongTails.Proofs.SeparableLogisticMarked.ObtuseClock.marginEnergy y u un g gp.le support)
  let U:=g⁻¹ •u
  have mar i:1≤l i*⟪y i,U⟫:=by
    dsimp only [U];rw [real_inner_smul_right,mul_left_comm,←real_inner_smul_left,scale,←div_eq_inv_mul,le_div_iff₀ gp,one_mul,real_inner_comm]; exact marg _
  have ub:‖U‖^2≤(k:ℝ)*W^2:=by
    apply le_trans _ budget;dsimp [U];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gp),mul_pow,inv_pow,one_div]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) un)
  let F:=FaceWords.pre e
  let b:=fun i j=>a (F i) (e j)
  have fits i (j:Fin k) (ji:j ≤ i): l j*⟪y j,∑z∈Finset.Iic i,(b i z*l z) • y z⟫=1:=by
    have mi:e j∈F i:=Finset.mem_image.mpr ⟨j,Finset.mem_Iic.mpr ji,rfl⟩
    have eq:=(sol (F i)).eq (e j) mi
    have s:(∑z,a (F i) z*⟪x (e j),x z⟫)=∑z∈F i,a (F i) z*⟪x (e j),x z⟫:=
      (Finset.sum_subset (Finset.subset_univ _) (fun z _ h=>by rw [(sol (F i)).zero z h,zero_mul])).symm
    rw [s] at eq
    dsimp only [F,FaceWords.pre] at eq
    rw [Finset.sum_image (fun _ _ _ _ h=>inj h)] at eq
    rw [←eq,←real_inner_smul_left,scale,inner_sum]
    apply Finset.sum_congr rfl;intro z _
    rw [mul_smul,scale,real_inner_smul_right]
    rfl
  have geom:=CancellationProduct.pathFees y norm neg (linearIndependent_of_posDef_gram pd) l lp
    (fun i=>rad _) U mar W Wpos ub b (fun i=>(sol (F i)).nn _) fits
  rw [FaceWords.foldAll]
  have id (i:Fin k):scalarCharge x a (F i) (e i)=b i i*(l i)^2 :=
    selfPay x off a sol _ (Finset.mem_image.mpr ⟨i,Finset.mem_Iic.mpr le_rfl,rfl⟩)
  change (∏i,16*(levels C:ℝ)*scalarCharge x a (F i) (e i))≤_
  simp only [id,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  simpa only [Finset.prod_mul_distrib,mul_pow] using mul_le_mul_of_nonneg_left geom (show 0≤(16*(levels C:ℝ))^k by positivity)
end
end AdaptiveData
end

end LongTails.Proofs.SeparableLogisticObtuseRates
