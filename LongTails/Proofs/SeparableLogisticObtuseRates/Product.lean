import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticMarked.Spectrum
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

namespace LongTails.Proofs.SeparableLogisticObtuseRates

section
open Real
open scoped BigOperators
namespace CancellationProduct
noncomputable section
variable {I : Type*} [Fintype I]
lemma product (P : I → I → ℝ) (w z : I → ℝ) {W : ℝ}
    (Wp : 0<W) (wp : ∀i, 0<w i) (zp : ∀i, 0<z i)
    (pos : ∀i j, 0≤P i j) (row : ∀i, ∑j, P i j=1)
    (col : ∀j, ∑i, P i j≤2) (transport : ∀i, ∑j, P i j*w j ≤2*z i)
    (budget : ∑i, (w i)^2 ≤ Fintype.card I * W^2) :
    ∏i, ((w i)^2/z i) ≤ (exp 2*W)^Fintype.card I := by
  classical
  let l := fun i => max 0 (log W-log (w i))
  let r := fun i => max 0 (log (w i)-log W)
  have lp i : 0≤l i := le_max_left ..
  have rp i : 0≤r i := le_max_left ..
  have price (i) : log W-log (z i) ≤ 1+∑j, P i j*l j := by
    have one j : log W-log (z i) ≤ l j + (w j/z i-1) := by
      have tan := log_le_sub_one_of_pos (div_pos (wp j) (zp i))
      rw [log_div (wp j).ne' (zp i).ne'] at tan
      linarith only [tan,show log W-log (w j)≤l j from le_max_right ..]
    have sum := Finset.sum_le_sum (s:=Finset.univ)
      (fun j _ => mul_le_mul_of_nonneg_left (one j) (pos i j))
    simp only [←Finset.sum_mul, row, one_mul, mul_add, mul_sub, mul_one,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_div_assoc', ←Finset.sum_div] at sum
    have cap := (div_le_iff₀ (zp i)).2 (transport i)
    linarith only [sum,cap]
  have total : ∑i, ∑j, P i j*l j ≤ 2*∑j, l j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (col j) (lp j)
  have charge := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => price i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at charge
  have eff i : 2*r i ≤ (w i)^2/W^2 := by
    dsimp only [r]
    rcases le_total (log (w i)-log W) 0 with lo|lo
    · rw [max_eq_left lo, mul_zero]; positivity
    · rw [max_eq_right lo]
      have tan := log_le_sub_one_of_pos (div_pos (sq_pos_of_pos (wp i)) (sq_pos_of_pos Wp))
      rw [log_div (sq_pos_of_pos (wp i)).ne' (sq_pos_of_pos Wp).ne', log_pow,log_pow] at tan
      push_cast at tan
      linarith only [tan]
  have sumEff := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => eff i)
  rw [←Finset.mul_sum,←Finset.sum_div] at sumEff
  have est := (div_le_iff₀ (sq_pos_of_pos Wp)).2 budget
  have id i : log (w i) = log W + r i-l i := by
    simp only [r,l]; rcases le_total (log (w i)) (log W) with h|h
    · rw [max_eq_left (sub_nonpos.2 h),max_eq_right (sub_nonneg.2 h)]; ring
    · rw [max_eq_right (sub_nonneg.2 h),max_eq_left (sub_nonpos.2 h)]; ring
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => id i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at eq
  have key : ∑i, (2*log (w i)-log (z i)) ≤ (Fintype.card I:ℝ)*(2+log W) := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]; linarith only [eq,charge,total,sumEff,est]
  have e := exp_le_exp.mpr key
  rw [Real.exp_sum, Real.exp_nat_mul, Real.exp_add, Real.exp_log Wp] at e
  convert e using 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.exp_sub, Real.exp_log (zp i), two_mul, Real.exp_add, Real.exp_log (wp i), pow_two]
end
end CancellationProduct
end

section
open Real Matrix InnerProductSpace
open scoped RealInnerProductSpace
namespace CancellationProduct
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n:ℕ}
lemma cone (x : Fin n → E) (off : ∀i j, i≠j → ⟪x i,x j⟫≤0) (i : Fin n)
    (v:E) (reads : ∀ j ≤ i,0≤⟪v,x j⟫) : 0≤⟪v,gramSchmidt ℝ x i⟫ := by
  induction i using WellFoundedLT.induction generalizing v with
  | ind i ih =>
    have h := congrArg (fun y:E => ⟪v,y⟫) (gramSchmidt_def'' ℝ x i)
    simp only [inner_add_right,inner_sum,real_inner_smul_right,RCLike.ofReal_real_eq_id,id_eq] at h
    refine le_of_not_gt fun bad => ?_
    have bill : ∑ j ∈ Finset.Iio i, (⟪gramSchmidt ℝ x j,x i⟫ / ‖gramSchmidt ℝ x j‖^2)*⟪v,gramSchmidt ℝ x j⟫ ≤0 := by
      apply Finset.sum_nonpos
      intro j hj
      have ji := Finset.mem_Iio.mp hj
      have a := ih j ji (-x i) (fun k kj => by
        rw [inner_neg_left]; exact neg_nonneg.mpr (off i k ((kj.trans_lt ji).ne')))
      rw [inner_neg_left,real_inner_comm] at a
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp a)
        (sq_nonneg _)) (ih j ji v (fun k kj => reads _ (kj.trans ji.le)))
    linarith only [h,reads i le_rfl,bill,bad]
lemma normalizedCone (x : Fin n → E) (off : ∀i j, i≠j → ⟪x i,x j⟫≤0)
    (i : Fin n) (v:E) (reads : ∀ j ≤ i,0≤⟪v,x j⟫) : 0≤⟪v,gramSchmidtNormed ℝ x i⟫ := by
  simp only [gramSchmidtNormed,real_inner_smul_right,RCLike.ofReal_real_eq_id,id_eq]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (cone x off i v reads)
lemma frameColumn (x : Fin n → E) (one : ∀i,‖x i‖=1)
    (off : ∀i j, i≠j → ⟪x i,x j⟫≤0) (z:E) (unit:‖z‖=1) :
    ∑i, ⟪z,x i⟫^2 ≤ 2 := by
  let a := fun i => ⟪z,x i⟫
  let S := ∑i,a i^2
  let u := ∑i,a i • x i
  have inf : ∀v:Fin n→ℝ, (∀i,0≤v i)→(0:ℝ)^2*(∑i,v i)^2≤LongTails.Proofs.SeparableLogisticMarked.ObtuseClock.energy (gram ℝ x) v := by
    intro v _
    simpa [LongTails.Proofs.SeparableLogisticMarked.ObtuseClock.energy] using (show 0≤‖∑i,v i • x i‖^2 from sq_nonneg _).trans_eq (by
      simpa [LongTails.Proofs.SeparableLogisticMarked.ObtuseClock.energy,real_inner_self_eq_norm_sq] using (star_dotProduct_gram_mulVec x v v).symm)
  have diag (i : Fin n) : gram ℝ x i i=1 := by simp [gram,one]
  have cap := (LongTails.Proofs.SeparableLogisticMarked.ObtuseClock.sharpBounds (gram ℝ x) diag
    (fun i j h => by simpa only [gram_apply, real_inner_comm (x j) (x i)] using off i j h) 0 inf a).2
  have e : LongTails.Proofs.SeparableLogisticMarked.ObtuseClock.energy (gram ℝ x) a=‖u‖^2 := by
    simpa [LongTails.Proofs.SeparableLogisticMarked.ObtuseClock.energy,u,real_inner_self_eq_norm_sq] using star_dotProduct_gram_mulVec x a a
  have p : ⟪z,u⟫=S := by simp [u,S,a,inner_sum,real_inner_smul_right,pow_two]
  have w:= real_inner_le_norm z u
  rw [p,unit,one_mul] at w
  rw [e] at cap
  change S≤2
  have sp:0≤S:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have q:=mul_self_le_mul_self sp w
  change ‖u‖^2 ≤ (2-(0:ℝ)^2)*S at cap
  nlinarith only [q,cap]
end
end CancellationProduct
end

section
open Real Matrix InnerProductSpace
open scoped RealInnerProductSpace
namespace CancellationProduct
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n:ℕ}
lemma reconstruction (x : Fin n → E) (li : LinearIndependent ℝ x) (i : Fin n) :
    (∑j, ⟪gramSchmidtNormed ℝ x j,x i⟫ • gramSchmidtNormed ℝ x j)=x i := by
  let b := gramSchmidtNormed ℝ x
  have orth := gramSchmidtNormed_orthonormal (𝕜:=ℝ) li
  have mem : x i ∈ Submodule.span ℝ (Set.range b) := by
    rw [show b=gramSchmidtNormed ℝ x from rfl,span_gramSchmidtNormed_range,span_gramSchmidt]
    exact Submodule.subset_span (Set.mem_range_self i)
  change ∑j, ⟪b j,x i⟫ • b j=x i
  suffices ∀ y ∈ Submodule.span ℝ (Set.range b), (∑j, ⟪b j,y⟫ • b j)=y from this _ mem
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨j,rfl⟩ := h
    have eq : ∀k,⟪b k,b j⟫=if k=j then 1 else 0 := fun k => orthonormal_iff_ite.mp orth k j
    simp [eq,ite_smul]
  | zero => simp
  | add y z _ _ hy hz => simp only [inner_add_right,add_smul,Finset.sum_add_distrib,hy,hz]
  | smul r y _ hy => simp only [real_inner_smul_right,mul_smul,←Finset.smul_sum,hy]
lemma diagonal (x : Fin n → E) (li : LinearIndependent ℝ x) (i : Fin n) :
    ⟪gramSchmidtNormed ℝ x i,x i⟫=‖gramSchmidt ℝ x i‖ := by
  let b := gramSchmidt ℝ x
  have h := congrArg (fun y:E=>⟪b i,y⟫) (gramSchmidt_def'' ℝ x i)
  simp only [inner_add_right,inner_sum,real_inner_smul_right,RCLike.ofReal_real_eq_id,id_eq] at h
  have cross (j : Fin n) (hj : j∈Finset.Iio i) : ⟪b i,gramSchmidt ℝ x j⟫=0 :=
    gramSchmidt_orthogonal ℝ x (Finset.mem_Iio.mp hj).ne'
  have zeros : ∑ j ∈ Finset.Iio i, (⟪gramSchmidt ℝ x j,x i⟫/‖gramSchmidt ℝ x j‖^2)*⟪b i,gramSchmidt ℝ x j⟫=0 := Finset.sum_eq_zero fun j hj => by rw [cross j hj,mul_zero]
  rw [zeros,add_zero] at h
  change ⟪b i,x i⟫=⟪b i,b i⟫ at h
  rw [real_inner_self_eq_norm_sq] at h
  have pp := (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i li))
  dsimp only [gramSchmidtNormed]
  simp only [real_inner_smul_left,RCLike.ofReal_real_eq_id,id_eq]
  change ‖b i‖⁻¹*⟪b i,x i⟫=‖b i‖
  rw [h]
  field_simp [b,pp]
end
end CancellationProduct
end

section
open Real Matrix InnerProductSpace
open scoped RealInnerProductSpace
namespace CancellationProduct
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n:ℕ}
lemma pathFees (x : Fin n → E) (one : ∀i,‖x i‖=1) (off : ∀i j,i≠j → ⟪x i,x j⟫≤0)
    (li : LinearIndependent ℝ x) (len : Fin n → ℝ) (lp : ∀i,0<len i) (lu : ∀i,len i≤1)
    (U:E) (margin : ∀i,1≤len i*⟪x i,U⟫) (W : ℝ) (Wp : 0<W)
    (capacity : ‖U‖^2 ≤ n*W^2) (a:Fin n→Fin n→ℝ) (ap:∀i,0≤a i i)
    (fits : ∀i,∀ j ≤ i, len j*⟪x j,∑k∈Finset.Iic i, (a i k*len k) • x k⟫=1) :
    ∏i, (a i i*(len i)^2) ≤ (exp 2*W)^n := by
  classical
  let b := gramSchmidtNormed ℝ x
  let A := fun i j => ⟪b j,x i⟫
  let d := fun i => A i i
  let w := fun i => ⟪b i,U⟫
  let z := fun i => d i*w i
  have orth : Orthonormal ℝ b := gramSchmidtNormed_orthonormal li
  have dp i : 0<d i := by
    change 0<⟪gramSchmidtNormed ℝ x i,x i⟫
    rw [diagonal x li]; exact norm_pos_iff.mpr (gramSchmidt_ne_zero i li)
  have ab i j : |A i j|≤1 := by
    apply (abs_real_inner_le_norm ..).trans
    rw [orth.1 j,one i,mul_one]
  have ne i j (neq:i≠j) : A i j≤0 := by
    rcases lt_or_gt_of_ne neq with h|h
    · dsimp only [A,b,gramSchmidtNormed]
      rw [real_inner_smul_left,gramSchmidt_inv_triangular ℝ x h,mul_zero]
    · have e:=normalizedCone x off j (-x i) (fun k kj=>by
        rw [inner_neg_left];exact neg_nonneg.mpr (off i k (kj.trans_lt h).ne'))
      rw [inner_neg_left,real_inner_comm] at e
      exact neg_nonneg.mp e
  have rex i : (∑j,A i j • b j)=x i := reconstruction x li i
  have uread i : 0 < ⟪x i,U⟫ := by by_contra! neg; linarith only [margin i,mul_nonpos_of_nonneg_of_nonpos (lp i).le neg]
  have wn i : 0≤w i := by
    rw [show w i=⟪U,b i⟫ from real_inner_comm ..]
    exact normalizedCone x off i U (fun j _ => by rw [real_inner_comm]; exact (uread j).le)
  have sumW i : (∑j,A i j*w j)=⟪x i,U⟫ := by
    simpa only [sum_inner,real_inner_smul_left,A,w] using congrArg (fun y:E=>⟪y,U⟫) (rex i)
  have zi i : 0<z i := by
    apply (uread i).trans_le
    rw [←sumW]
    change (∑j,A i j*w j)≤A i i*w i
    have tail : ∑ j ∈ Finset.univ.erase i, A i j*w j ≤ 0 := Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg (ne i j (Ne.symm (Finset.mem_erase.mp hj).1)) (wn j)
    have eq:=Finset.sum_erase_add (s:=Finset.univ) (f:=fun j=>A i j*w j) (Finset.mem_univ i)
    linarith only [tail,eq]
  have wp i : 0<w i := pos_of_mul_pos_right (zi i) (dp i).le
  have rows i : (∑j,(A i j)^2)=1 := by
    have eq := congrArg (fun y:E=>⟪y,x i⟫) (rex i)
    simpa only [sum_inner,real_inner_smul_left,real_inner_self_eq_norm_sq,one,one_pow,A,pow_two,one_mul] using eq
  have cols j : (∑i,(A i j)^2)≤2 := frameColumn x one off (b j) (orth.1 j)
  have transport i : (∑j,(A i j)^2*w j)≤2*z i := by
    have e j : (A i j)^2*w j + A i j*w j ≤ if j=i then 2*z i else 0 := by
      by_cases eq:j=i
      · subst j;rw [ite_eq_left rfl];change (d i)^2*w i+d i*w i≤2*(d i*w i)
        have t := (abs_le.mp (ab i i)).2
        change d i≤1 at t
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (dp i).le) (wn i)]
      · rw [ite_eq_right eq,←add_mul]
        have t:= (abs_le.mp (ab i j)).1
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg (ne i j (Ne.symm eq)) (show 0≤A i j+1 by linarith only [t])]) (wn j)
    have s:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>e j)
    simp only [Finset.sum_add_distrib,sumW,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at s
    linarith only [s,uread i]
  have cap : ∑i,(w i)^2≤n*W^2 := by
    have eq:=orth.sum_inner_products_le (s:=Finset.univ) U
    simp only [Real.norm_eq_abs,sq_abs] at eq
    exact eq.trans capacity
  have fee i : a i i*(len i)^2≤(w i)^2/z i := by
    let y:=∑k∈Finset.Iic i,(a i k*len k) • x k
    have order:=normalizedCone x off i (U-y) (fun j hj=>by
      rw [inner_sub_left,sub_nonneg,←real_inner_comm y,←real_inner_comm U]
      exact le_of_mul_le_mul_left (a:=len j) (by change len j*⟪x j,∑k∈Finset.Iic i, (a i k*len k) • x k⟫≤_;rw [fits i j hj];exact margin j) (lp j))
    rw [inner_sub_left,sub_nonneg,←real_inner_comm y,←real_inner_comm U] at order
    have read : ⟪b i,y⟫=(a i i*len i)*d i := by
      simp only [y,inner_sum,real_inner_smul_right]
      apply Finset.sum_eq_single i
      · intro j hj h
        have z : A j i=0 := by
          dsimp only [A,b,gramSchmidtNormed]
          rw [real_inner_smul_left,gramSchmidt_inv_triangular ℝ x ((Finset.mem_Iic.mp hj).lt_of_ne h),mul_zero]
        change (a i j*len j)*A j i=0
        rw [z,mul_zero]
      · simp
    change ⟪b i,y⟫≤w i at order
    rw [read] at order
    apply (le_div_iff₀ (zi i)).2
    have h:=mul_le_mul_of_nonneg_right order (wn i)
    have h2:=mul_le_mul_of_nonneg_left (lu i) (mul_nonneg (mul_nonneg (mul_nonneg (ap i) (lp i).le) (dp i).le) (wn i))
    dsimp only [z]; nlinarith only [h,h2]
  exact (Finset.prod_le_prod₀ (fun i _=>mul_nonneg (ap i) (sq_nonneg _)) (fun i _=>fee i)).trans
    (by simpa only [Fintype.card_fin] using product (I:=Fin n) (fun i j=>(A i j)^2) w z Wp wp zi
          (fun i j=>sq_nonneg _) rows cols transport (by simpa only [Fintype.card_fin] using cap))
end
end CancellationProduct
end

end LongTails.Proofs.SeparableLogisticObtuseRates
