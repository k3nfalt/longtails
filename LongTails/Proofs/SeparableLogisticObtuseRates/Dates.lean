import LongTails.Proofs.SeparableLogisticObtuseRates.Calendar
import LongTails.Proofs.SeparableLogisticObtuseRates.Coverage
import LongTails.Proofs.SeparableLogisticMarked.Calendar

namespace LongTails.Proofs.SeparableLogisticObtuseRates

section
open CreditDyadicCut LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
namespace AdaptiveData
noncomputable section
variable {E I J:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [DecidableEq I] [Fintype J]
structure At (x:I→E)(A:ℝ)(cluster:I→J)(cap:J→ℝ)(F:Finset I) where
  coeff:J→I→ℝ
  loss:I→ℝ
  nonneg:∀z i,0≤coeff z i
  member:∀z i,0<coeff z i→i∈F ∧ cluster i=z
  totalFee:(∑z,∑i,coeff z i)≤A
  cover:∀j,1≤loss j+∑z,∑i,coeff z i*⟪x j,x i⟫
  innerFee:∀j,j∈F→loss j≤0
  outerFee:∀j,loss j≤1+A
  positiveFee:∀z j,(∑i,coeff z i*max 0 ⟪x j,x i⟫)≤cap z

lemma split {F:Finset I} (x:I→E)(B τ A:ℝ)(T:ℕ)(cluster:I→J)(cap δ:J→ℝ)
    (plan:At x A cluster cap F)(ap:0≤A)(tp:0≤τ)(dp:∀z,0<δ z)(du:∀z,δ z<1)
    (cn:∀z,0≤cap z)(share:∑z,cap z*δ z≤1/4)
    {m dust:ℝ}(mp:0 < m)(dn:0≤dust)
    (warm:τ*A+(Fintype.card I:ℝ)*((1+A)*dust)≤ m/2)
    (cold:∀s e,s≤e→e≤T→∀j,(∀t,s≤t→t<e→τ<⟪point x B t,x j⟫)→
        coeff x B e j-coeff x B s j≤dust)
    {s e:ℕ}(se:s≤e)(ok:clean x B τ T F s e)
    (feas:∀i,0≤⟪point x B s,x i⟫)(live:2*m≤total x B e-total x B s) :
    ∃i∈F,∃t,s≤t ∧ t<e ∧ total x B t-total x B s≤(1-δ (cluster i))*(total x B e-total x B s) ∧
        total x B e-total x B (t+1)≤δ (cluster i)*(total x B e-total x B s) ∧
        clean x B τ T F s t ∧ clean x B τ T (F.erase i) (t+1) e:=by
  classical
  let M:=total x B e-total x B s
  have mz:0<M:=by dsimp only [M];linarith only [live,mp]
  have chosen(z):=cross (total x B) (dp z) (du z) mz se
  choose t st te left right using chosen
  have pay(z):cap z*(total x B e-total x B (t z+1))≤(cap z*δ z)*M:=by
    exact (mul_le_mul_of_nonneg_left (right z) (cn z)).trans_eq (mul_assoc ..).symm
  have totalFee:∑z,cap z*(total x B e-total x B (t z+1))≤M/4:=by
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun z _=>pay z)
    rw [←Finset.sum_mul] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right share mz.le]
  have each(j):plan.loss j*(coeff x B e j-coeff x B s j)≤(1+A)*dust:=by
    by_cases mem:j∈F
    · exact (mul_nonpos_of_nonpos_of_nonneg (plan.innerFee j mem) (sub_nonneg.mpr (coeff_mono x B j se))).trans (mul_nonneg (by linarith only [ap]) dn)
    · exact mul_le_mul (plan.outerFee j) (cold s e se ok.1 j (ok.2 j mem)) (sub_nonneg.mpr (coeff_mono x B j se)) (by linarith only [ap])
  have invoice:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at invoice
  have credit:0≤∑z,∑i,plan.coeff z i*⟪point x B s,x i⟫:=
    Finset.sum_nonneg fun z _=>Finset.sum_nonneg fun i _=>mul_nonneg (plan.nonneg ..) (feas i)
  obtain ⟨z,i,used,miss⟩:=missing x B plan.coeff plan.loss plan.nonneg plan.cover se
    (fun z=>t z+1) te cap plan.positiveFee (τ:=τ) (by
      dsimp only [M] at totalFee
      linarith only [invoice,mul_le_mul_of_nonneg_left plan.totalFee tp,totalFee,credit,warm,live,mp])
  obtain ⟨mem,hz⟩:=plan.member z i used
  refine ⟨i,mem,t z,st z,te z,by simpa only [hz] using left z,by simpa only [hz] using right z,
    ⟨(te z).le.trans ok.1,fun j hj v sv vt=>ok.2 j hj v sv (vt.trans (te z))⟩,ok.1,?_⟩
  intro j hj v tv ve
  by_cases eq:j=i
  · exact eq ▸ miss v tv ve.le
  · have jf:j∉F:=fun h=>hj (Finset.mem_erase.mpr ⟨eq,h⟩)
    exact ok.2 j jf v (le_trans (st z) ((Nat.le_succ _).trans tv)) ve

lemma dates (x:I→E)(B τ A:ℝ)(T:ℕ)(cluster:Finset I→I→J)(cap δ:J→ℝ)(fee:Finset I→ℝ)
    (plan:∀F,At x A (cluster F) cap F)(ap:0≤A)(tp:0≤τ)(dp:∀z,0<δ z)(du:∀z,δ z≤1/4)
    (cn:∀z,0≤cap z)(share:∑z,cap z*δ z≤1/4)(fp:∀F,1≤fee F)(paid:∀F,∀i∈F,2*fee (F.erase i)≤δ (cluster F i)*fee F)
    {m dust:ℝ}(mp:0 < m)(dn:0≤dust)(bp:0<B)
    (warm:τ*A+(Fintype.card I:ℝ)*((1+A)*dust)≤ m/2)
    (cold:∀s e,s≤e→e≤T→∀j,(∀t,s≤t→t<e→τ<⟪point x B t,x j⟫)→coeff x B e j-coeff x B s j≤dust)
    (live:∀t<T,m≤∑i,weight x B t i) :
    (T:ℝ)≤AdaptiveClock.bound Finset.univ fee ((Fintype.card I:ℝ)+CreditDyadicTree.logMass (total x B T) m)+2*total x B T:=by
  classical
  let good:=fun t=>t<T ∧ ∀i,0≤⟪point x B t,x i⟫
  let clk:=fun k=>((Finset.range k).filter good).card
  have step(k):clk (k+1)=clk k+if good k then 1 else 0:=by
    dsimp only [clk];rw [Finset.range_add_one,Finset.filter_insert]
    by_cases h:good k
    · simp [h,Finset.card_insert_of_notMem (show k∉(Finset.range k).filter good by simp)]
    · simp [h]
  have tick(k):clk (k+1)≤clk k+1:=by rw [step];split <;>omega
  have one(k):m*((clk (k+1):ℝ)-clk k)≤total x B (k+1)-total x B k:=by
    rw [step,total_succ]
    by_cases h:good k
    · simpa [h] using live k h.1
    · simpa [h] using Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(show 0≤weight x B k i from Real.sigmoid_nonneg _))
  have span(s e:ℕ)(se:s≤e):m*((clk e:ℝ)-clk s)≤total x B e-total x B s:=by
    induction e, se using Nat.le_induction with
    | base => simp
    | succ e ss ih=>linarith only [ih,one e]
  have layer(F:Finset I)(s e:ℕ)(se:s≤e)(ok:clean x B τ T F s e)(first:clk s<clk (s+1))(many:clk s+2≤clk e):=
    AdaptiveData.split x B τ A T (cluster F) cap δ (plan F) ap tp dp (fun z=>(du z).trans_lt (by norm_num)) cn share mp dn warm cold se ok
      (by by_contra! hj;have bad:¬good s:=fun h=>by obtain ⟨i,ix⟩:=hj;exact (not_lt_of_ge (h.2 i)) ix
          rw [step,ite_eq_right bad] at first;omega)
      (by have z:(clk s:ℝ)+2≤clk e:=by exact_mod_cast many
          nlinarith only [span s e se,mul_le_mul_of_nonneg_left z mp.le])
  have h:=AdaptiveClock.elapsed (Fintype.card I) (total x B) clk (fun F i=>δ (cluster F i)) fee (clean x B τ T) (total_mono ..) tick
    (fun F i=>dp _) (fun F i=>du _) fp paid mp span
    (fun F s e _ ok=>⟨ok.1,fun j hj t st te=>ok.2 j hj t (by omega) te⟩)
    layer Finset.univ 0 T (Nat.zero_le _) (by simp [clean]) (by simp)
  have hh:(clk T:ℝ)≤AdaptiveClock.bound Finset.univ fee ((Fintype.card I:ℝ)+CreditDyadicTree.logMass (total x B T) m):=by
    simpa only [clk,Finset.range_zero,Finset.filter_empty,Finset.card_empty,Nat.cast_zero,sub_zero,total,coeff,Finset.sum_empty,Finset.sum_const_zero] using h
  have bill(k)(kt:k≤T):(k:ℝ)≤clk k+2*total x B k:=by
    induction k with
    | zero=>simp [clk,total,coeff]
    | succ k ih=>
      have prev:=ih (by omega)
      rw [step,Nat.cast_add,Nat.cast_succ]
      by_cases yes:good k
      · rw [ite_eq_left yes];push_cast;linarith only [prev,total_mono x B (Nat.le_succ k)]
      · have no:¬∀i,0≤⟪point x B k,x i⟫:=fun h=>yes ⟨by omega,h⟩
        have b:=LongTails.Proofs.SeparableLogisticMarked.LocalFaceMass.missedScore x Finset.univ bp k (by simpa only [Finset.mem_univ,true_implies] using no)
        rw [ite_eq_right yes];push_cast;linarith only [b,prev]
  linarith only [bill T le_rfl,hh]

end
end AdaptiveData
end

end LongTails.Proofs.SeparableLogisticObtuseRates
