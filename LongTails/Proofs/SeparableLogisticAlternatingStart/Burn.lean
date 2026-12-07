import LongTails.Proofs.SeparableLogisticAlternatingStart.Launch
import LongTails.Proofs.SeparableLogisticFiring
import LongTails.Proofs.SeparableLogisticHelper
import LongTails.Proofs.SeparableLogisticTrajectory

namespace LongTails.Proofs.SeparableLogisticAlternatingStart.Simulator

open LongTails.Proofs.SeparableLogisticFiring
open scoped BigOperators

lemma sigmoid_tail {B σ p : ℝ} (bp : 0 ≤ B) (cold : σ ≤ p) :
    Real.sigmoid (-(B*p)) ≤ Real.exp (-(B*σ)) :=
  (sigmoid_neg_le_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left cold bp)))

lemma signal {B σ p a : ℝ} (bp : 0 ≤ B) (mode : a=0 ∧ σ≤p ∨ a=1 ∧ p≤ -σ) :
    |Real.sigmoid (-(B*p))-a| ≤ Real.exp (-(B*σ)) := by
  rcases mode with ⟨rfl,h⟩|⟨rfl,h⟩
  · simpa [abs_of_nonneg (Real.sigmoid_nonneg _)] using sigmoid_tail bp h
  · rw [Real.sigmoid_neg,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (Real.sigmoid_nonneg _)]
    simpa only [mul_neg,neg_neg] using sigmoid_tail bp (show σ ≤ -p by linarith)

variable {I : Type*} [Fintype I]
lemma simulated {G : I → I → ℝ} (unit : ∀ j i, |G j i| ≤ 1)
    {pred actual emit : ℕ → I → ℝ} {B σ : ℝ} (bp : 0 ≤ B) {T : ℕ}
    (start : ∀i, actual 0 i=pred 0 i)
    (sep : ∀j<T,∀i, emit j i=0 ∧ 2*σ≤pred j i ∨ emit j i=1 ∧ pred j i≤ -(2*σ))
    (plan : ∀j<T,∀i,pred (j+1) i=pred j i+∑ h,emit j h*G h i)
    (sig : ∀j<T,∀i,actual (j+1) i=actual j i+∑ h,Real.sigmoid (-(B*actual j h))*G h i)
    (room : (T:ℝ)*(Fintype.card I)*Real.exp (-(B*σ)) ≤ σ) :
    ∀j≤T,∀i, |actual j i-pred j i| ≤ (j:ℝ)*(Fintype.card I)*Real.exp (-(B*σ)) := by
  intro j
  induction j with
  | zero => intro _ i; simp [start]
  | succ j ih =>
    intro jt i
    have jlt : j<T := by omega
    have ih' := ih (by omega)
    have slack : (j:ℝ)*(Fintype.card I)*Real.exp (-(B*σ)) ≤ σ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast jlt.le)
        (Nat.cast_nonneg _)) (Real.exp_pos _).le).trans room
    have pulse (h : I) :
        |Real.sigmoid (-(B*actual j h))-emit j h| ≤ Real.exp (-(B*σ)) := by
      apply signal bp
      have bpnt := abs_le.mp ((ih' h).trans slack)
      rcases sep j jlt h with ⟨v,w⟩|⟨v,w⟩
      · exact Or.inl ⟨v,by linarith [bpnt.1]⟩
      · exact Or.inr ⟨v,by linarith [bpnt.2]⟩
    calc
      _ = |(actual j i-pred j i)+∑ h,(Real.sigmoid (-(B*actual j h))-emit j h)*G h i| := by
        rw [plan j jlt,sig j jlt]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib]
        congr 1
        ring
      _ ≤ |actual j i-pred j i|+∑ h,|(Real.sigmoid (-(B*actual j h))-emit j h)*G h i| :=
        (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
      _ ≤ (j:ℝ)*(Fintype.card I)*Real.exp (-(B*σ))+∑ _ : I,Real.exp (-(B*σ)) := by
        refine add_le_add (ih' i) (Finset.sum_le_sum fun h _ => ?_)
        rw [abs_mul]
        simpa using mul_le_mul (pulse h) (unit h i) (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by simp;ring

end LongTails.Proofs.SeparableLogisticAlternatingStart.Simulator

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticAlternatingStart
variable {I L E : Type*} [Fintype I] [Fintype L] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def ideal {ι : Type*} (l:ℕ) (s h f a M : ℝ) (z:ι → ℝ) (t:ℕ) : ι ⊕ Bool → ℝ
  | .inl i => s/2*(1-dose l t/M)+dose l t/M*z i
  | .inr true => read a h f (dose l t) (contrast l t)
  | .inr false => read a h f (dose l t) (-contrast l t)

def fires {ι:Type*} (t:ℕ) : ι ⊕ Bool → ℝ
  | .inl _ => 0
  | .inr true => if t%2=0 then 1 else 0
  | .inr false => if t%2=0 then 0 else 1

lemma run {l : ℕ} (ll : 4≤l) {s h f a M B : ℝ} (sl : 9/10 ≤ s)
    (mm : M=2*(l:ℝ)*(14*l)-1) (al : -(1/8)≤a) (au : a≤0)
    (low : 99/100≤h*(14*l)) (high : h*(14*l)≤7/5) (ff : f=fast l h a M)
    (bp : 0≤B) (z : I → ℝ) (zn : ∀i,0≤z i) (tag : L → I ⊕ Bool)
    (X : I ⊕ Bool → E) (bounded : ∀i j,|⟪X (tag i),X (tag j)⟫|≤1)
    (cnt : ∀φ : I ⊕ Bool → ℝ, (∑j,φ (tag j))=
      (∑i,φ (.inl i))+(7*(l:ℝ)-1)*φ (.inr true)+(7*(l:ℝ)+1)*φ (.inr false))
    (init : ∀i,⟪point (X ∘ tag) B 1,X i⟫=ideal l s h f a M z 0 i)
    (hy : ∀i,⟪X (.inr true),X (.inl i)⟫=(z i-s/2)/M)
    (hz : ∀i,⟪X (.inr false),X (.inl i)⟫=(z i-s/2)/M)
    (yy : ⟪X (.inr true),X (.inr true)⟫=h+f)
    (zz : ⟪X (.inr false),X (.inr false)⟫=h+f)
    (yz : ⟪X (.inr true),X (.inr false)⟫=h-f) :
    let T:=4*l-1
    let η:=1/(28*(l:ℝ))
    (T:ℝ)*Fintype.card L*Real.exp (-(B*η))≤η →
    ∀t≤T,∀i, |⟪point (X ∘ tag) B (t+1),X (tag i)⟫-ideal l s h f a M z t (tag i)|
      ≤ (t:ℝ)*Fintype.card L*Real.exp (-(B*η)) := by
  intro T η temp
  have lp : (4:ℝ)≤l := by exact_mod_cast ll
  have eta : 2*η=1/(14*(l:ℝ)) := by dsimp [η];ring
  have small : 2*η≤1/16 := by
    rw [eta];apply one_div_le_one_div_of_le (by norm_num);linarith
  have zy := (real_inner_comm (X (.inr true)) (X (.inr false))).trans yz
  apply Simulator.simulated (G:=fun i j => ⟪X (tag i),X (tag j)⟫)
    (emit:=fun t i => fires t (tag i)) bounded bp (fun i => init (tag i)) _ _ _ temp
  · intro t time i
    cases c:tag i with
    | inl j =>
      apply Or.inl
      refine ⟨rfl,?_⟩
      have h := (chart l ll a h f al au low high (mm ▸ ff) sl (zn j)).1 t time
      rw [ideal,mm,eta];exact h.1
    | inr b =>
      have half : 2*η≤1/2 := by linarith
      have g : ∀ {u:ℝ},0≤u → _ := fun {u} z0 => (chart l ll a h f al au low high (mm ▸ ff) sl z0).1 t time
      have signs := (g (u:=0) le_rfl).2
      cases b <;> by_cases p:t%2=0 <;> simp [fires,ideal,p] at signs ⊢ <;>
        linarith [signs.1,signs.2]
  · intro t _ i
    rw [cnt (fun j => fires t j*⟪X j,X (tag i)⟫)]
    obtain ⟨x,y⟩ := advance (l:ℝ) t
    cases tc:tag i with
    | inl j =>
      simp only [ideal,fires,zero_mul,Finset.sum_const_zero,hy,hz,x]
      split <;> ring
    | inr b =>
      cases b <;> simp only [ideal,fires,zero_mul,Finset.sum_const_zero,yy,yz,zy,zz,read,x,y] <;>
        split <;> ring
  · intro t _ i
    rw [point,inner_add_left,sum_inner]
    simp only [real_inner_smul_left,Function.comp_apply]

end LongTails.Proofs.SeparableLogisticAlternatingStart

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticHelper
namespace LongTails.Proofs.SeparableLogisticAlternatingStart
variable {I L E : Type*} [Fintype I] [DecidableEq I] [Fintype L] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma half {l : ℕ} {s h f M a B : ℝ} (ss : s=1-((Fintype.card I:ℝ)-1)*a)
    (z : I → ℝ) (tag : L → I ⊕ Bool) (X : I ⊕ Bool → E)
    (cnt : ∀φ : I ⊕ Bool → ℝ, (∑j,φ (tag j))=
      (∑i,φ (.inl i))+(7*(l:ℝ)-1)*φ (.inr true)+(7*(l:ℝ)+1)*φ (.inr false))
    (gram : ∀i j,⟪X (.inl i),X (.inl j)⟫=column a i j)
    (hy : ∀i,⟪X (.inr true),X (.inl i)⟫=(z i-s/2)/M)
    (hz : ∀i,⟪X (.inr false),X (.inl i)⟫=(z i-s/2)/M)
    (yy : ⟪X (.inr true),X (.inr true)⟫=h+f)
    (zz : ⟪X (.inr false),X (.inr false)⟫=h+f)
    (yz : ⟪X (.inr true),X (.inr false)⟫=h-f) (i) :
    ⟪point (X ∘ tag) B 1,X i⟫=
      ideal l s h f (((∑ i,z i)-(Fintype.card I:ℝ)*s/2)/(2*M)) M z 0 i := by
  have any (i) : ⟪point (X ∘ tag) B 1,X i⟫=(1/2:ℝ)*
      ((∑ j,⟪X (.inl j),X i⟫)+(7*(l:ℝ)-1)*⟪X (.inr true),X i⟫+(7*(l:ℝ)+1)*⟪X (.inr false),X i⟫) := by
    simp only [point,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add,sum_inner,real_inner_smul_left,Function.comp_apply]
    rw [← Finset.mul_sum,cnt (fun j => ⟪X j,X i⟫)]
    norm_num
  rw [any]
  cases i with
  | inl i =>
    have prev:=gram_sum a (fun _:I => (1:ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at prev
    simp_rw [gram,hy,hz,prev]
    simp only [ideal,dose];push_cast;rw [ss];ring
  | inr b =>
    have zy:= (real_inner_comm (X (.inr true)) (X (.inr false))).trans yz
    have swap (b : Bool) (j : I) : ⟪X (.inl j),X (.inr b)⟫=(z j-s/2)/M := by
      rw [real_inner_comm];cases b <;> first | apply hy | apply hz
    simp_rw [swap,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    cases b <;> simp only [ideal,read,dose,contrast,yy,zz,yz,zy] <;> push_cast <;> ring

end LongTails.Proofs.SeparableLogisticAlternatingStart

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticAlternatingStart

abbrev Helper (l : ℕ) := Fin (7*l-1) ⊕ Fin (7*l+1)
def bit (l : ℕ) : Helper l → Bool := Sum.elim (fun _=>true) (fun _=>false)

lemma rowsum {I L E : Type*} [Fintype I] [Fintype L] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l:ℕ} (ll:4≤l) (tag:L→I⊕Bool)
    (count : ∀φ : I ⊕ Bool → ℝ, (∑j,φ (tag j))=
      (∑i,φ (.inl i))+(7*(l:ℝ)-1)*φ (.inr true)+(7*(l:ℝ)+1)*φ (.inr false))
    (X:I⊕Bool→E) :
    (∑j,X (tag j))=(∑i,X (.inl i))+(∑j:Helper l,X (.inr (bit l j))) := by
  apply ext_inner_left ℝ
  intro v
  rw [inner_add_right,inner_sum,inner_sum,inner_sum,count (fun i=>⟪v,X i⟫)]
  simp [bit,Fintype.sum_sum_type,Nat.cast_sub (by omega:1≤7*l)]
  ring

lemma burnEnd {I L E : Type*} [Fintype L] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : ℕ} (ll : 4≤l) {s h f A M B d : ℝ} (sl : 9/10 ≤ s)
    (mm : M=2*(l:ℝ)*(14*l)-1) (al: -(1/8)≤A) (au:A≤0)
    (low : 99/100≤h*(14*l)) (high : h*(14*l)≤7/5) (ff : f=fast l h A M)
    (z:I→ℝ) (tag:L→I⊕Bool) (onto:Function.Surjective tag) (X:I⊕Bool→E)
    (bp:0≤B) (de:d≤1/100)
    (small : ∀t≤4*l-1,∀i,|⟪point (X ∘ tag) B (t+1),X (tag i)⟫-ideal l s h f A M z t (tag i)|≤d) :
    (∀i,|⟪point (X ∘ tag) B (4*l),X (.inl i)⟫-z i|≤d) ∧
    (∀b,1/5≤⟪point (X ∘ tag) B (4*l),X (.inr b)⟫) ∧
    (∀t<4*l, ∃i,1/2≤Real.sigmoid (-(B*⟪point (X ∘ tag) B t,X (tag i)⟫))) := by
  let T:=4*l-1
  have fin : T+1=4*l := by dsimp [T];omega
  have bound (t) (tm:t≤T) (j:I⊕Bool) : |⟪point (X ∘ tag) B (t+1),X j⟫-ideal l s h f A M z t j|≤d := by
    obtain ⟨i,hi⟩:=onto j
    exact hi ▸ small t tm i
  obtain ⟨trace,doseEnd,_,cold,hot⟩:=chart l ll A h f al au low high (mm ▸ ff) sl (le_refl (0:ℝ))
  have exactMass : dose l T=M := doseEnd.trans mm.symm
  have nz : M≠0 := by
    have pos : (4:ℝ)≤l := by exact_mod_cast ll
    rw [mm];nlinarith only [pos,mul_le_mul_of_nonneg_left pos (show 0≤(l:ℝ) by positivity)]
  constructor
  · intro i
    have p:=bound T le_rfl (.inl i)
    rw [fin] at p
    simpa only [ideal,exactMass,div_self nz,sub_self,mul_zero,one_mul,zero_add] using p
  constructor
  · intro b
    have p:=bound T le_rfl (.inr b)
    rw [fin,abs_le] at p
    cases b <;> simp only [ideal] at p <;> linarith
  · intro t tm
    cases t with
    | zero =>
      obtain ⟨i,_⟩:=onto (.inr false)
      exact ⟨i,by simp [point]⟩
    | succ t =>
      have tm' : t<T := by dsimp [T];omega
      have signs := (trace t tm').2
      have get (b:Bool) (sgn : ideal l s h f A M z t (.inr b) ≤ -(1/16)) :
          ∃i,1/2≤Real.sigmoid (-(B*⟪point (X ∘ tag) B (t+1),X (tag i)⟫)) := by
        obtain ⟨i,hi⟩:=onto (.inr b)
        have p:=small t tm'.le i
        rw [hi,abs_le] at p
        refine ⟨i,?_⟩
        rw [hi,one_div,← Real.sigmoid_zero]
        apply Real.sigmoid_monotone
        have h0 : ⟪point (X ∘ tag) B (t+1),X (.inr b)⟫≤0 := by linarith
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp h0)
      by_cases ev:t%2=0
      · rw [ite_eq_left ev] at signs
        exact get true signs.1
      · rw [ite_eq_right ev] at signs
        exact get false (signs.1.trans (by norm_num))

end LongTails.Proofs.SeparableLogisticAlternatingStart
