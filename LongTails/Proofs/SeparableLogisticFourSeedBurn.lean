import LongTails.Proofs.SeparableLogisticFourSeedGeometry
import LongTails.Proofs.SeparableLogisticRepeatedHorizon
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRepeatedData LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticFiring
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFourSeedGeometry LongTails.Proofs.SeparableLogisticHelper

namespace LongTails.Proofs.SeparableLogisticFourSeedBurn
noncomputable section
lemma burn {p : Params} (index : (Fin 2⊕Fin 2)≃Fin p.n) (y : Fin 2→Point p) (h : Point p)
    {a B V : ℝ} (ap : 0<a) (au : a≤1/32) (bp : 0<B) (vp : 0<V) (va : 64*V≤a)
    (room : 8*Real.exp (-(B*(2*V)))≤min (2*V) (Real.exp (-(B*V))))
    (w : Fin 2→ℝ) (wl : ∀i,0≤w i) (wr : ∀i,w i≤a/16)
    (gram : ∀j i,⟪y j,y i⟫=column a j i) (cross : ∀i,⟪h,y i⟫=target a w i)
    (norm : 2/5≤‖h‖^2) (cap : ‖h‖^2≤(5-3*a)/6-2*a) :
    let x:=normalized index y h
    (∀i,|⟪point x B 3,y i⟫-w i|≤Real.exp (-(B*V))) ∧
      (∀t,1≤t→t≤2→∃i,⟪point x B t,x i⟫≤0) := by
  classical
  let x:=normalized index y h
  let W:=point x B
  let A:Finset (Fin p.n):={index (.inl 0)}
  let C:Finset (Fin p.n):={index (.inr 0),index (.inr 1)}
  have sep : index (.inr 0)≠index (.inr 1):=by simp
  have n4 : (p.n:ℕ)=4:=by have q:=Fintype.card_congr index;simp at q;omega
  have nr : (Fintype.card (Fin p.n):ℝ)=4:=by exact_mod_cast ((Fintype.card_fin _).trans n4)
  have fA : (∑i∈A,x i)=y 0:=by simp [A,x,normalized]
  have fC : (∑i∈C,x i)=(2:ℝ) • h:=by simp [C,sep,x,normalized,two_smul]
  have yi i : ‖y i‖=1:=by have q:=gram i i;rw [real_inner_self_eq_norm_sq] at q;simp only [column,ite_true] at q;nlinarith only [q,norm_nonneg (y i)]
  have hx i : ‖x i‖≤1:=by
    obtain ⟨k,rfl⟩:=index.surjective i
    cases k with
    | inl i=>simp [x,normalized,yi]
    | inr i=> simp [x,normalized];nlinarith only [cap,ap,norm_nonneg h]
  have first v : ⟪W 1,v⟫=(⟪y 0,v⟫+⟪y 1,v⟫+2*⟪h,v⟫)/2:=by
    change ⟪point x B 0+∑i,Real.sigmoid (-(B*⟪point x B 0,x i⟫)) • x i,v⟫=_
    simp only [point,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add,
      ←Finset.smul_sum,real_inner_smul_left,sum_inner]
    rw [show (∑i,⟪x i,v⟫)=_ from sum_rows index y h (fun z=>⟪z,v⟫)]
    simp [Fin.sum_univ_two];ring
  let Y:=W 1+y 0
  have x1 : ⟪W 1,y 0⟫= -a/3+w 0/3:=by rw [first];simp [gram,cross,target,left,column,yi];ring
  have y1 : ⟪W 1,y 1⟫=1/3+w 1/3:=by rw [first];simp [gram,cross,target,right,column,yi];ring
  have h1 : ⟪W 1,h⟫=‖h‖^2-(1-a)/3+(w 0+w 1)/6:=by
    rw [first,real_inner_self_eq_norm_sq,real_inner_comm h (y 0),real_inner_comm h (y 1)]
    simp [cross,target,left,right];ring
  have x2 : ⟪Y,y 0⟫=1-a/3+w 0/3:=by simp [Y,inner_add_left,x1,yi];ring
  have y2 : ⟪Y,y 1⟫=1/3-a+w 1/3:=by simp [Y,inner_add_left,y1,gram,column];ring
  have h2 : ⟪Y,h⟫=‖h‖^2-(5-3*a)/6+(3*w 0+w 1)/6:=by
    rw [show Y=_ from rfl,inner_add_left,h1,real_inner_comm h (y 0)];simp [cross,target,left];ring
  have x3 (i : Fin 2) : ⟪Y+(2:ℝ) • h,y i⟫=w i:=by
    fin_cases i <;> simp [inner_add_left,real_inner_smul_left,x2,y2,cross,target,left,right] <;> ring
  let E:=Real.exp (-(B*(2*V)))
  have ee : 0<E:=Real.exp_pos _
  have active1 : ∀i∈A,⟪W 1,x i⟫≤ -(2*(2*V)) :=by
    intro i hi;have hi': i=index (.inl 0):=by simpa [A] using hi
    rw [hi'];simp [x,normalized,x1];linarith [wr 0]
  have cold1 : ∀i∉A,2*(2*V)≤⟪W 1,x i⟫ :=by
    intro i hi;obtain ⟨k,rfl⟩:=index.surjective i
    cases k with
    | inl k=>
      fin_cases k
      · simp [A] at hi
      · simp [x,normalized,y1]
        linarith [wl 1]
    | inr k=>simp [x,normalized,h1];linarith [wl 0,wl 1]
  have p1:=LongTails.Proofs.SeparableLogisticHotPrefix.dose x hx A (W 1) bp.le (show (0:ℝ)≤2*V by positivity) 1 (by simp [W]) active1 cold1
  rw [fA,nr] at p1
  change ‖W 2-Y‖≤0+4*E at p1
  have active2 : ∀i∈C,⟪Y,x i⟫≤ -(2*(2*V)) := by
    intro i hi
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [x,normalized,h2] <;> linarith [wr 0,wr 1]
  have cold2 : ∀i∉C,2*(2*V)≤⟪Y,x i⟫ :=by
    intro i hi;obtain ⟨k,rfl⟩:=index.surjective i
    cases k with
    | inl k=>fin_cases k <;> simp [x,normalized,x2,y2] <;> linarith [wl 0,wl 1]
    | inr k=>fin_cases k <;> simp [C] at hi
  have low : 8*E≤2*V:=room.trans (min_le_left _ _)
  have p2:=LongTails.Proofs.SeparableLogisticHotPrefix.dose x hx C Y bp.le (show 4*E≤2*V by linarith) 2 (show ‖W 2-Y‖≤4*E by linarith) active2 cold2
  rw [fC,nr] at p2
  change ‖W 3-(Y+(2:ℝ) • h)‖≤4*E+4*E at p2
  constructor
  · intro i;rw [←x3 i,←inner_sub_left]
    have b:=abs_real_inner_le_norm (W 3-(Y+(2:ℝ) • h)) (y i)
    rw [yi,mul_one] at b;exact b.trans (by linarith only [p2,room.trans (min_le_right _ _)])
  · intro t ht hu;interval_cases t
    · exact ⟨index (.inl 0),(active1 _ (by simp [A])).trans (by linarith)⟩
    · refine ⟨index (.inr 0),?_⟩
      have nom:=active2 (index (.inr 0)) (by simp [C])
      have b:=abs_real_inner_le_norm (W 2-Y) (x (index (.inr 0)))
      rw [inner_sub_left] at b
      have mu:=mul_le_mul (show ‖W 2-Y‖≤4*E by linarith) (hx (index (.inr 0))) (norm_nonneg _) (by positivity)
      change ⟪W 2,x (index (.inr 0))⟫≤0
      nlinarith only [(abs_le.mp b).2,mu,nom,low,ee]
lemma starts {p : Params} {c a g D B V : ℝ} (cl : 7<c) (cu : c≤10) (ac : a=min ((c-7)/64) (1/32))
    (cg : c*g^2=1) (wa : D≤a/16) (bp : 0<B) (vp : 0<V) (va : 64*V≤a)
    (room : 8*Real.exp (-(B*(2*V)))≤min (2*V) (Real.exp (-(B*V)))) :
    LongTails.Proofs.SeparableLogisticRepeatedHorizon.Starts (p:=p) 2 2 2 a g D B V := by
  intro index u v w hu ho hv bound
  have lo i := (bound i).1
  have hi i := (bound i).2.trans wa
  obtain ⟨t,ht,cross,hnorm,cap⟩ := create u v cl cu ac cg w lo hi hu ho hv
  let y := fun i => g • u+v i
  let h := make u v t g
  have gram (j i : Fin 2) : ⟪y j,y i⟫=column a j i := centered_gram a g u v hu ho hv i j
  obtain ⟨ap,au,_,_⟩ := price cl cu ac
  obtain ⟨entry,early⟩ := burn index y h ap au bp vp va room w lo hi gram cross hnorm cap
  refine ⟨t,ht,?_,?_,entry,?_⟩
  · change ‖h‖≤1
    change ‖h‖^2≤_ at cap
    nlinarith only [cap,ap,norm_nonneg h]
  · intro i;rw [cross i]
    fin_cases i <;> simp [target,left,right] <;>
      rw [abs_of_nonpos (by linarith [hi 0,hi 1])] <;> linarith [lo 0,lo 1]
  · intro j hj;exact early (j+1) (by omega) (by omega)

end
end LongTails.Proofs.SeparableLogisticFourSeedBurn
