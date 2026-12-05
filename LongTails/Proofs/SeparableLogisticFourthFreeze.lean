import LongTails.Proofs.SeparableLogisticFourthConcentration
import LongTails.Proofs.SeparableLogisticFirstFaceFreeze

namespace LongTails.Proofs.SeparableLogisticFourthFreeze

open SeparableLogisticTrajectory SeparableLogisticCoverage
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma shares {n : ℕ} (q h : Fin n → ℝ) (qp : ∀ a,1/2≤q a) (hb : ∀ a,h a≤1)
    (budget : ∑ a,q a*(1-h a)≤8/5) {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hi : h i≤1/90) (hj : h j≤1/90) (hk : h k≤1/90) :
    q i+q j+q k≤2 ∧ ∀ a,i≠a → j≠a → k≠a → 3/4≤h a := by
  let f:=fun a=>q a*(1-h a)
  have qn a : 0≤q a := by linarith only [qp a]
  have non a : 0≤f a := mul_nonneg (qn a) (sub_nonneg.mpr (hb a))
  let T:Finset (Fin n):={i,j,k}
  have small := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.subset_univ T) (fun a _ _=>non a)
  have tri : (∑ a∈T,f a)=f i+f j+f k := by
    simp [T,ij,ik,jk,add_assoc]
  rw [tri] at small
  change ∑ a,f a≤8/5 at budget
  have pay a (t : h a≤1/90) : (89/90)*q a≤f a := by
    dsimp only [f];nlinarith only [mul_le_mul_of_nonneg_left t (qn a)]
  have fi:=pay i hi
  have fj:=pay j hj
  have fk:=pay k hk
  constructor
  · linarith only [small,budget,fi,fj,fk]
  intro a ia ja ka
  have notin : a∉T := by simp [T,Ne.symm ia,Ne.symm ja,Ne.symm ka]
  have four:=Finset.sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.subset_univ (insert a T)) (fun l _ _=>non l)
  rw [Finset.sum_insert notin,tri] at four
  have pa:=mul_le_mul_of_nonneg_right (qp a) (sub_nonneg.mpr (hb a))
  change 1/2*(1-h a)≤f a at pa
  linarith only [four,budget,fi,fj,fk,pa,qp i,qp j,qp k]

lemma project {n : ℕ} (x : Fin n → E) (q : Fin n → ℝ) (qp : ∀ a,1/2≤q a)
    (S : ℝ) (ss : ∑ a,q a=S) (W : E) (sum : ∑ a,q a • x a=S • W)
    (hx : ∀ a,‖x a‖≤1) (wp : 99/100≤‖W‖) (cap : S*(1-‖W‖)≤8/5)
    {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ci : ⟪W,x i⟫≤1/100) (cj : ⟪W,x j⟫≤1/100) (ck : ⟪W,x k⟫≤1/100) :
    q i+q j+q k≤2 ∧ ∀ a,i≠a → j≠a → k≠a → 3/4*‖W‖≤⟪W,x a⟫ := by
  let h:=fun a=>⟪W,x a⟫/‖W‖
  have pos : 0<‖W‖ := by linarith only [wp]
  have hb a : h a≤1 := (div_le_one pos).mpr ((real_inner_le_norm _ _).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx a) pos.le))
  have bound a (v : ⟪W,x a⟫≤1/100) : h a≤1/90 := (div_le_iff₀ pos).mpr (by linarith only [v,wp])
  have ip : (∑ a,q a*⟪W,x a⟫)=S*‖W‖^2 := by
    calc
      _=⟪W,∑ a,q a • x a⟫ := by simp only [inner_sum,real_inner_smul_right]
      _=_ := by rw [sum,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have fee : (∑ a,q a*(1-h a))≤8/5 := by
    simp only [h,mul_sub,mul_one,Finset.sum_sub_distrib,←mul_div_assoc,←Finset.sum_div,ip,ss]
    have cancel : S*‖W‖^2/‖W‖=S*‖W‖ := by field_simp
    rw [cancel];linarith only [cap]
  obtain ⟨hq,hs⟩:=shares q h qp hb fee ij ik jk (bound _ ci) (bound _ cj) (bound _ ck)
  exact ⟨hq,fun a ia ja ka=>(le_div_iff₀ pos).mp (hs a ia ja ka)⟩

lemma cold {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) {B θ : ℝ} (bp : 0<B) (tp : 0<θ)
    (tiny : 1/(B*θ)≤1) {s t : ℕ} (start : 1≤s) (large : (10:ℝ)^6≤n)
    (short : total x B s≤51*(n:ℝ)/100) (slow : 2*(total x B t-total x B s)≤total x B s)
    (radial : 99/100*total x B s≤‖point x B s‖) (a : Fin n)
    (high : 3/4*‖point x B s‖≤⟪point x B s,x a⟫) :
    ∀ v,1≤v → v≤t → weight x B v a≤θ := by
  intro v v1 vt
  by_contra! hot
  have hit:=margin_touched x bp tp v a hot.le
  have init:=SeparableLogisticFirstFaceEnergy.initial x B
  rw [Fintype.card_fin] at init
  have lo := total_mono x B start
  have before := total_mono x B v1
  rw [init] at lo before
  rcases le_total s v with sv|vs
  · have move:=(abs_le.mp (margin_move x B hx sv a)).1
    have ht:=total_mono x B vt
    linarith only [move,ht,high,radial,slow,short,lo,large,hit,tiny]
  · have move:=(abs_le.mp (margin_move x B hx vs a)).2
    linarith only [move,before,high,radial,short,lo,large,hit,tiny]

end LongTails.Proofs.SeparableLogisticFourthFreeze
