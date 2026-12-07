import LongTails.Proofs.SeparableLogisticPositiveSupport.Dual
import LongTails.Proofs.SeparableLogisticPositiveSupport.Entropy

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {I E:Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma selectedTimes (e:I→E) (orth:Orthonormal ℝ e) (P:ℕ→E) (potential:ℕ→ℝ)
    (work:∀a b,a ≤ b→‖P b-P a‖^2 ≤ potential b-potential a)
    (l s:ℕ) (t:I→ℕ) (lo:∀i,s ≤ t i) (hi:∀i,t i ≤ s+2^l):
    ∑i,⟪e i,P (t i)-P s⟫^2 ≤ ((l:ℝ)+1)^2*(potential (s+2^l)-potential s):=by
  classical
  have mono:Monotone potential:=fun a b ab=>sub_nonneg.mp ((sq_nonneg _).trans (work a b ab))
  have bessel(v:E):(∑i,⟪e i,v⟫^2) ≤ ‖v‖^2:=by
    simpa only [Real.norm_eq_abs,sq_abs] using orth.sum_inner_products_le (s:=Finset.univ) v
  induction l generalizing s t with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_add,one_pow,one_mul] at *
    refine (Finset.sum_le_sum (s:=Finset.univ) (f:=fun i=>⟪e i,P (t i)-P s⟫^2)
      (g:=fun i=>⟪e i,P (s+1)-P s⟫^2) (fun i _=>?_)).trans ((bessel _).trans (work s (s+1) (by omega)))
    rcases (show t i=s ∨ t i=s+1 by have:=lo i;have:=hi i;omega) with h|h
    · simp [h,sq_nonneg]
    · rw [h]
  | succ l ih =>
    let mid:=s+2^l
    let last:=mid+2^l
    have fin:last=s+2^(l+1):=by dsimp [last,mid];rw [pow_succ];omega
    have sm:s ≤ mid:=Nat.le_add_right ..
    have mf:mid ≤ last:=Nat.le_add_right ..
    let left:=fun i=>if t i ≤ mid then t i else s
    let right:=fun i=>max mid (t i)
    have lin:=ih s left (fun i=>by dsimp [left];split_ifs;exact lo i;exact le_rfl)
      (fun i=>by change (if t i ≤ mid then t i else s) ≤ mid;split_ifs with h;exact h;exact sm)
    have rin:=ih mid right (fun i=>le_max_left ..)
      (fun i=>max_le mf ((hi i).trans_eq fin.symm))
    let x:=fun i=>⟪e i,P (t i)-P s⟫
    let u:=fun i=>if t i ≤ mid then x i else ⟪e i,P (t i)-P mid⟫
    let v:=fun i=>if t i ≤ mid then (0:ℝ) else ⟪e i,P mid-P s⟫
    have sum(i):x i=u i+v i:=by
      dsimp only [u,v,x];split_ifs with h
      · ring
      · rw [←inner_add_right,sub_add_sub_cancel]
    have usplit(i):(u i)^2=⟪e i,P (left i)-P s⟫^2+⟪e i,P (right i)-P mid⟫^2:=by
      dsimp only [u,left,right,x];split_ifs with h
      · simp [max_eq_left h]
      · simp [max_eq_right (le_of_not_ge h)]
    have us:(∑i,(u i)^2) ≤ ((l:ℝ)+1)^2*(potential last-potential s):=by
      simp_rw [usplit,Finset.sum_add_distrib]
      exact (add_le_add lin rin).trans_eq (by change _= _* (potential (mid+2^l)-potential s);dsimp only [mid];ring)
    have vs:(∑i,(v i)^2) ≤ potential last-potential s:=by
      refine (Finset.sum_le_sum (s:=Finset.univ) (f:=fun i=>(v i)^2) (g:=fun i=>⟪e i,P mid-P s⟫^2)
        (fun i _=>?_)).trans (((bessel _).trans (work s mid sm)).trans (sub_le_sub_right (mono mf) _))
      dsimp only [v];split_ifs;simp [sq_nonneg];exact le_rfl
    let L:ℝ:=l+1
    have lp:0<L:=by dsimp only [L];positivity
    have one(i):L*(x i)^2 ≤ (L+1)*(u i)^2+L*(L+1)*(v i)^2:=by rw [sum];nlinarith only [sq_nonneg (u i-L*v i)]
    have sq:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sq
    have a:=mul_le_mul_of_nonneg_left us (show 0 ≤ L+1 by linarith)
    have b:=mul_le_mul_of_nonneg_left vs (show 0 ≤ L*(L+1) by positivity)
    change ∑i,(x i)^2 ≤ _
    rw [←fin,Nat.cast_succ]
    apply le_of_mul_le_mul_left (a:=L) _ lp
    change ∑i,(u i)^2 ≤ L^2* _ at us
    exact sq.trans ((add_le_add a b).trans_eq (by dsimp only [L];ring))
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][DecidableEq I][Fintype I]
lemma dualNested (x:I→E){C:ℝ} {F H:Finset I} {a b:I→ℝ}
    (A:Dual x C F a)(B:Dual x C H b)(inc:F⊆H):
    ‖Simplex.mix x b-Simplex.mix x a‖^2≤(∑i,b i)-(∑i,a i):=by
  classical
  have read(c:I→ℝ)(j):⟪x j,Simplex.mix x c⟫=∑i,c i*⟪x j,x i⟫:=
    Simplex.rowread x c (x j)
  have paid(c:I→ℝ)(S:Finset I)(D:Dual x C S c):
      ‖Simplex.mix x c‖^2=∑i,c i:=by
    rw [←real_inner_self_eq_norm_sq,Simplex.rowread x c]
    apply Finset.sum_congr rfl;intro i _
    rcases (D.nn i).lt_or_eq with lo|zero
    · rw [real_inner_comm,read,D.paid i lo,mul_one]
    · rw [←zero,zero_mul]
  have mix:(∑i,a i)≤⟪Simplex.mix x b,Simplex.mix x a⟫:=by
    rw [Simplex.rowread];apply Finset.sum_le_sum;intro i _
    by_cases here:i∈F
    · rw [real_inner_comm,read]
      exact le_mul_of_one_le_right (A.nn i) (B.support i (inc here))
    · rw [A.zero i here,zero_mul]
  rw [norm_sub_sq_real,paid _ _ A,paid _ _ B]
  linarith only [mix]


end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]{m:ℕ}
lemma retrospective (x:Fin m→E)(li:LinearIndependent ℝ x)(unit:∀i,‖x i‖=1)
    (off:∀i j,i≠j→⟪x i,x j⟫≤0)(V:ℕ→E)(mar:∀t i,0≤⟪x i,V t⟫)
    (P:ℕ→E)(P0:P 0=0)(U:E)(pot:ℕ→ℝ)(C:ℝ)(l:ℕ)
    (work:∀s t,s≤t→‖P t-P s‖^2≤pot t-pot s)(cap:pot (2^l)-pot 0≤C)(capU:‖U‖^2≤C)
    (entry:Fin m→ℕ)(inc:Monotone entry)(t:Fin m→ℕ)(past:∀i,t i≤entry i)(stop:∀i,entry i≤2^l)
    (best:∀i s,s≤entry i→⟪gramSchmidtNormed ℝ x i,V s⟫≤⟪gramSchmidtNormed ℝ x i,V (t i)⟫)
    (wpick:∀i,0<⟪gramSchmidtNormed ℝ x i,V (t i)⟫)
    (early:∀i,t i<entry i→⟪gramSchmidtNormed ℝ x i,V (t i)⟫=⟪gramSchmidtNormed ℝ x i,U-P (t i)⟫)
    (d jump:Fin m→ℝ)(dp:∀i,1≤d i)(endcap:∀i,t i=entry i→⟪gramSchmidtNormed ℝ x i,V (t i)⟫^2/d i≤jump i)
    (jp:∀i,0≤jump i)(jcap:∑i,jump i≤C)
    (fee:Fin m→ℝ)(fn:∀i,0≤fee i)(major:∀i,fee i*‖gramSchmidt ℝ x i‖≤⟪gramSchmidtNormed ℝ x i,V (t i)⟫)
    {W:ℝ}(wp:0<W)(budget:(3+2*((l:ℝ)+1)^2)*C≤(m:ℝ)*W^2):
    ∏i,fee i ≤ (exp 3*W)^m * (∏i,d i):=by
  let e:=gramSchmidtNormed ℝ x
  let v:=fun i=>⟪e i,V (t i)⟫
  have orn:Orthonormal ℝ e:=gramSchmidtNormed_orthonormal li
  have old:=selectedTimes e orn P pot work l 0 t (fun _=>Nat.zero_le _) (by simpa using fun i=>(past i).trans (stop i))
  simp only [P0,sub_zero,Nat.zero_add] at old
  have ucap:(∑i,⟪e i,U⟫^2)≤C:=by
    have ee:=orn.sum_inner_products_le (s:=Finset.univ) U
    simp only [Real.norm_eq_abs,sq_abs] at ee;exact ee.trans capU
  have pcap:=old.trans (mul_le_mul_of_nonneg_left cap (sq_nonneg _))
  have one i:(v i)^2/d i ≤ 2*⟪e i,U⟫^2 + 2*⟪e i,P (t i)⟫^2+jump i:=by
    rcases (past i).lt_or_eq with pre|endpt
    · have fee':(v i)^2/d i ≤ (v i)^2:=div_le_self (sq_nonneg _) (dp i)
      have h:v i=⟪e i,U-P (t i)⟫:=early i pre
      rw [h,inner_sub_right] at fee' ⊢
      nlinarith only [fee',sq_nonneg (⟪e i,U⟫+⟪e i,P (t i)⟫),jp i]
    · exact (endcap i endpt).trans (by nlinarith only [sq_nonneg ⟪e i,U⟫,sq_nonneg ⟪e i,P (t i)⟫])
  have bill:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at bill
  have sc:(∑i,(v i)^2/d i)≤(m:ℝ)*W^2:=by linarith only [bill,ucap,pcap,jcap,budget]
  have logP:=logCap v d wpick dp wp (by simpa only [Fintype.card_fin] using sc)
  have price:=prefixEntropy x li unit off v wpick wp
    (selectedTransfer x li unit off V mar entry inc t past best) (by simpa only [Fintype.card_fin] using logP)
  have rew:exp (∑i,log (d i))=∏i,d i:=by rw [Real.exp_sum];exact Finset.prod_congr rfl (fun i _=>Real.exp_log (zero_lt_one.trans_le (dp i)))
  rw [rew] at price
  exact (Finset.prod_le_prod₀ (fun i _=>fn i) (fun i _=>(le_div_iff₀ (norm_pos_iff.mpr (gramSchmidt_ne_zero i li))).mpr (major i))).trans price
end
end LongTails.Proofs.SeparableLogisticPositiveSupport
