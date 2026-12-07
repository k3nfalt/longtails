import LongTails.Proofs.SeparableLogisticObtuseRates.Product

open Real
open scoped BigOperators
namespace LongTails.Proofs.SeparableLogisticPositiveSupport.Entropy
noncomputable section
variable {I : Type*} [Fintype I]
lemma aggregateProduct (P : I → I → ℝ) (w z cost : I → ℝ) {W E : ℝ}
    (Wp : 0<W) (wp : ∀i, 0<w i) (zp : ∀i, 0<z i)
    (pos : ∀i j, 0≤P i j) (row : ∀i, ∑j, P i j=1)
    (col : ∀j, ∑i, P i j≤2) (transport : ∀i, ∑j, P i j*w j ≤cost i*z i)
    (tariff : ∑i,cost i≤3*Fintype.card I)
    (budget:2*(∑i,max 0 (log (w i)-log W)) ≤ Fintype.card I+E) :
    ∏i, ((w i)^2/z i) ≤ (exp 3*W)^Fintype.card I * exp E := by
  classical
  let l := fun i => max 0 (log W-log (w i))
  let r := fun i => max 0 (log (w i)-log W)
  have lp i : 0≤l i := le_max_left ..
  have rp i : 0≤r i := le_max_left ..
  have price (i) : log W-log (z i) ≤ cost i-1+∑j, P i j*l j := by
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
  change 2*∑i,r i ≤ Fintype.card I+E at budget
  have id i : log (w i) = log W + r i-l i := by
    simp only [r,l]; rcases le_total (log (w i)) (log W) with h|h
    · rw [max_eq_left (sub_nonpos.2 h),max_eq_right (sub_nonneg.2 h)]; ring
    · rw [max_eq_right (sub_nonneg.2 h),max_eq_left (sub_nonpos.2 h)]; ring
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => id i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at eq
  have key : ∑i, (2*log (w i)-log (z i)) ≤ (Fintype.card I:ℝ)*(3+log W)+E := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]; linarith only [eq,charge,total,budget,tariff]
  have e := exp_le_exp.mpr key
  rw [Real.exp_sum, Real.exp_add,Real.exp_nat_mul, Real.exp_add, Real.exp_log Wp] at e
  convert e using 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.exp_sub, Real.exp_log (zp i), two_mul, Real.exp_add, Real.exp_log (wp i), pow_two]
end
end LongTails.Proofs.SeparableLogisticPositiveSupport.Entropy

open Real
open scoped BigOperators
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {I J:Type*} [Fintype I] [Fintype J]
lemma logCap (v d:I→ℝ)(vp:∀i,0<v i)(dp:∀i,1≤d i){W:ℝ}(wp:0<W)
    (cap:∑i,(v i)^2/d i≤(Fintype.card I:ℝ)*W^2):
    2*(∑i,max 0 (log (v i)-log W))≤Fintype.card I+∑i,log (d i):=by
  have one(i):2*max 0 (log (v i)-log W)≤(v i)^2/d i/W^2+log (d i):=by
    have pos:0<d i:=zero_lt_one.trans_le (dp i)
    have lp:=log_nonneg (dp i)
    rcases le_total (log (v i)-log W) 0 with z|z
    · rw [max_eq_left z,mul_zero];positivity
    · rw [max_eq_right z]
      have t:=log_le_sub_one_of_pos (show 0<(v i)^2/d i/W^2 from div_pos (div_pos (sq_pos_of_pos (vp i)) pos) (sq_pos_of_pos wp))
      rw [log_div (div_pos (sq_pos_of_pos (vp i)) pos).ne' (sq_pos_of_pos wp).ne',
        log_div (sq_pos_of_pos (vp i)).ne' pos.ne',log_pow,log_pow] at t
      push_cast at t;linarith only [t]
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_div] at sum
  exact sum.trans (add_le_add_left ((div_le_iff₀ (sq_pos_of_pos wp)).mpr cap) _)
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]{n:ℕ}
lemma goodFrame (x:Fin n→E)(li:LinearIndependent ℝ x)
    (one:∀i,‖x i‖=1)(off:∀i j,i≠j → ⟪x i,x j⟫≤0):
    let e:=gramSchmidtNormed ℝ x
    let A:=fun i j=>⟪e j,x i⟫
    (∀i,0<A i i) ∧ (∀i j,|A i j|≤1) ∧ (∀i j,i < j → A i j=0) ∧
    (∀i j,i≠j → A i j≤0) ∧ (∀i,(∑j,(A i j)^2)=1) ∧
    (∀j,(∑i,(A i j)^2)≤2) ∧ ∀i (v:E),(∑j,A i j*⟪e j,v⟫)=⟪x i,v⟫:=by
  intro e A
  have o:=gramSchmidtNormed_orthonormal (𝕜:=ℝ) li
  have tri i j (h:i < j):A i j=0:=by
    dsimp only [A,e,gramSchmidtNormed];rw [real_inner_smul_left,gramSchmidt_inv_triangular ℝ x h,mul_zero]
  refine ⟨?_,?_,tri,?_,?_,?_,?_⟩
  · intro i;dsimp only [A,e];rw [LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.diagonal x li];exact norm_pos_iff.mpr (gramSchmidt_ne_zero i li)
  · intro i j;exact (abs_real_inner_le_norm ..).trans (by rw [o.1 j,one i,mul_one])
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact (tri i j h).le
    · have v:=LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.normalizedCone x off j (-x i) (fun k kj=>by
        rw [inner_neg_left];exact neg_nonneg.mpr (off i k (kj.trans_lt h).ne'))
      rw [inner_neg_left,real_inner_comm] at v;exact neg_nonneg.mp v
  · intro i
    have h:=congrArg (fun z:E=>⟪z,x i⟫) (LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.reconstruction x li i)
    simpa only [sum_inner,real_inner_smul_left,real_inner_self_eq_norm_sq,one,one_pow,A,e,pow_two,one_mul] using h
  · intro j;exact LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.frameColumn x one off (e j) (o.1 j)
  · intro i v
    simpa only [sum_inner,real_inner_smul_left,A,e] using congrArg (fun z:E=>⟪z,v⟫) (LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.reconstruction x li i)
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E I:Type*} [NormedAddCommGroup E][InnerProductSpace ℝ E] [Fintype I]
lemma normSumObtuse (x:I→E)(unit:∀i,‖x i‖ ≤ 1)(off:∀i j,i≠j→⟪x i,x j⟫ ≤ 0):
    ‖∑i,x i‖^2 ≤ Fintype.card I:=by
  classical
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  have each(i):⟪x i,∑j,x j⟫ ≤ 1:=by
    rw [inner_sum,←Finset.sum_erase_add Finset.univ (fun j=>⟪x i,x j⟫) (Finset.mem_univ i),real_inner_self_eq_norm_sq]
    have neg:=Finset.sum_nonpos (s:=Finset.univ.erase i) (f:=fun j=>⟪x i,x j⟫)
      (fun j mem=>off i j (Finset.mem_erase.mp mem).1.symm)
    linarith only [neg,pow_le_one₀ (n:=2) (norm_nonneg _) (unit i)]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)

lemma entryMass (x e:I→E) (orth:Orthonormal ℝ e) (unit:∀i,‖x i‖ ≤ 1)
    (off:∀i j,i≠j→⟪x i,x j⟫ ≤ 0)(cone:∀i j,i≠j→⟪e j,x i⟫ ≤ 0):
    (∑i,∑j,|⟪e j,x i⟫|) ≤ 3*Fintype.card I:=by
  classical
  let X:=∑i,x i
  let Z:=∑j,e j
  have xx:‖X‖^2 ≤ Fintype.card I:=normSumObtuse x unit off
  have zz:‖Z‖^2 ≤ Fintype.card I:=normSumObtuse e (fun j=>(orth.1 j).le)
    (fun i j neq=>by rw [orthonormal_iff_ite.mp orth,ite_eq_right neq])
  have bill:-(Fintype.card I:ℝ) ≤ ⟪Z,X⟫:=by
    have ip:= (abs_le.mp (abs_real_inner_le_norm Z X)).1
    nlinarith only [ip,xx,zz,sq_nonneg (‖X‖-‖Z‖)]
  have term(i j:I):|⟪e j,x i⟫|+⟪e j,x i⟫ ≤ if i=j then 2 else 0:=by
    by_cases hit:i=j
    · subst j;rw [ite_eq_left rfl]
      have ab:=abs_real_inner_le_norm (e i) (x i)
      rw [orth.1 i,one_mul] at ab
      linarith only [ab,unit i,le_abs_self ⟪e i,x i⟫]
    · rw [ite_eq_right hit,abs_of_nonpos (cone i j hit)];ring_nf;exact le_rfl
  have both:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>term i j))
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at both
  dsimp only [X,Z] at bill
  rw [inner_sum] at bill
  simp only [sum_inner] at bill
  linarith only [both,bill]

lemma prefixEntropy (x:Fin n→E)(li:LinearIndependent ℝ x)(unit:∀i,‖x i‖=1)
    (off:∀i j,i≠j→⟪x i,x j⟫ ≤ 0)(w:Fin n→ℝ)(ww:∀i,0<w i){W E₀:ℝ}(wp:0<W)
    (transfer:∀i j,|⟪gramSchmidtNormed ℝ x j,x i⟫| *w j ≤ ‖gramSchmidt ℝ x i‖*w i)
    (energy:2*∑i,max 0 (log (w i)-log W) ≤ n+E₀):
    ∏i,(w i/‖gramSchmidt ℝ x i‖) ≤ (exp 3*W)^n*exp E₀:=by
  let e:=gramSchmidtNormed ℝ x
  let A:=fun i j=>⟪e j,x i⟫
  let d:=fun i=>‖gramSchmidt ℝ x i‖
  have dp(i):0<d i:=norm_pos_iff.mpr (gramSchmidt_ne_zero i li)
  obtain ⟨_,_,_,non,rows,cols,_⟩:=goodFrame x li unit off
  have charge:=Entropy.aggregateProduct (I:=Fin n) (fun i j=>(A i j)^2) w
    (fun i=>d i*w i) (fun i=>∑j,|A i j|) wp ww (fun i=>mul_pos (dp i) (ww i))
    (fun i j=>sq_nonneg _) rows cols (fun i=>by
      rw [Finset.sum_mul];apply Finset.sum_le_sum;intro j _
      have price:=mul_le_mul_of_nonneg_left (transfer i j) (abs_nonneg (A i j))
      change |A i j| *(|A i j| *w j) ≤ _ at price
      simpa only [←mul_assoc,←sq,sq_abs] using price)
    (by simpa only [Fintype.card_fin] using (entryMass x e (gramSchmidtNormed_orthonormal li) (fun i=>(unit i).le) off non)) (by simpa only [Fintype.card_fin] using energy)
  simpa only [Fintype.card_fin,d, sq, mul_div_mul_right _ _ (ww _).ne'] using charge
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]{n:ℕ}

lemma readTransfer (x:Fin n→E)(li:LinearIndependent ℝ x)(unit:∀i,‖x i‖=1)
    (off:∀i j,i≠j→⟪x i,x j⟫ ≤ 0)(U:E)(mar:∀i,0 ≤ ⟪x i,U⟫)(i j:Fin n):
    |⟪gramSchmidtNormed ℝ x j,x i⟫| * ⟪gramSchmidtNormed ℝ x j,U⟫ ≤
      ‖gramSchmidt ℝ x i‖*⟪gramSchmidtNormed ℝ x i,U⟫:=by
  classical
  let e:=gramSchmidtNormed ℝ x
  let A:=fun i j=>⟪e j,x i⟫
  let w:=fun i=>⟪e i,U⟫
  obtain ⟨pos,_,_,neg,_,_,recon⟩:=goodFrame x li unit off
  have wn(k):0≤w k:=by
    rw [show w k=⟪U,e k⟫ from real_inner_comm ..]
    exact LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.normalizedCone x off k U (fun j _=>by rw [real_inner_comm];exact mar j)
  change |A i j| * w j ≤ _
  rw [←LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.diagonal x li i]
  by_cases eq:j=i
  · subst j;rw [abs_of_pos (pos i)]
  · have fee(k)(ki:k∈Finset.univ.erase i):0 ≤ -(A i k*w k):=neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg i k (Finset.mem_erase.mp ki).1.symm) (wn k))
    have bound:=Finset.single_le_sum fee (Finset.mem_erase.mpr ⟨eq,Finset.mem_univ j⟩)
    rw [Finset.sum_neg_distrib] at bound
    have total:=Finset.sum_erase_add (s:=Finset.univ) (f:=fun j=>A i j*w j) (Finset.mem_univ i)
    have read:(∑k,A i k*w k)=⟪x i,U⟫:=recon i U
    rw [abs_of_nonpos (neg i j (Ne.symm eq)),neg_mul]
    change -(A i j*w j) ≤ A i i*w i
    linarith only [bound,total,read,mar i]

lemma selectedTransfer (x:Fin n→E)(li:LinearIndependent ℝ x)(unit:∀i,‖x i‖=1)
    (off:∀i j,i≠j→⟪x i,x j⟫ ≤ 0)(V:ℕ→E)(mar:∀t i,0≤⟪x i,V t⟫)
    (time:Fin n→ℕ)(inc:Monotone time)(t:Fin n→ℕ)(valid:∀i,t i≤time i)
    (best:∀i τ,τ≤time i→⟪gramSchmidtNormed ℝ x i,V τ⟫ ≤ ⟪gramSchmidtNormed ℝ x i,V (t i)⟫):
    ∀i j,|⟪gramSchmidtNormed ℝ x j,x i⟫| * ⟪gramSchmidtNormed ℝ x j,V (t j)⟫ ≤
      ‖gramSchmidt ℝ x i‖*⟪gramSchmidtNormed ℝ x i,V (t i)⟫:=by
  intro i j
  rcases le_or_gt j i with old|future
  · apply (readTransfer x li unit off (V (t j)) (mar _) i j).trans
    exact mul_le_mul_of_nonneg_left (best i _ ((valid j).trans (inc old))) (norm_nonneg _)
  · have h:⟪gramSchmidtNormed ℝ x j,x i⟫=0:=by
      simp only [gramSchmidtNormed,real_inner_smul_left,gramSchmidt_inv_triangular ℝ x future,mul_zero]
    rw [h,abs_zero,zero_mul]
    apply mul_nonneg (norm_nonneg _)
    rw [real_inner_comm]
    exact LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.normalizedCone x off i (V (t i)) (fun k _=>by rw [real_inner_comm];exact mar _ _)
end
end LongTails.Proofs.SeparableLogisticPositiveSupport
