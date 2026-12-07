import LongTails.Proofs.SeparableLogisticAlternatingStart.Burn
import LongTails.Proofs.SeparableLogisticHelper
import LongTails.Proofs.SeparableLogisticShadow
import LongTails.Proofs.SeparableLogisticTrajectory

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticShadow

namespace LongTails.Proofs.SeparableLogisticAlternatingStart
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma shadowAll {a B δ E H d M : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : ((Fintype.card I : ℝ)-1)*a ≤ 1) (hB : 0 ≤ B)
    {l : List I} {u w : I → ℝ} (ht : trace a B δ E l u w)
    (Y : ℕ → I → ℝ) (hind : ∀ i, |Y 0 i-w i| ≤ d)
    (hpert : ∀ t < l.length, ∀ i, |Y (t+1) i-scoreStep a B (Y t) i| ≤ H)
    (e : ℕ → ℝ) (e0 : d ≤ e 0)
    (es : ∀ j < l.length, H+(1+(Fintype.card I : ℝ)*B)*e j+E ≤ e (j+1))
    (room : ∀ j ≤ l.length, (∑ k, |u k|)+((l.length : ℝ)-j)*(2*Real.log (2/δ)/B)+
      (Fintype.card I : ℝ)*e j ≤ M) :
    ∀ j ≤ l.length, (∑ i,|Y j i|) ≤ M := by
  induction l generalizing u with
  | nil =>
    intro j time
    have jeq : j=0 := by simpa using time
    subst j
    change w=u at ht
    subst w
    have b (i : I) : |Y 0 i| ≤ |u i|+e 0 := by
      have t := abs_add_le (Y 0 i-u i) (u i)
      rw [sub_add_cancel] at t
      linarith [hind i]
    have all := Finset.sum_le_sum (s:=Finset.univ) fun i _ => b i
    simpa using (by simpa [Finset.sum_add_distrib] using all :
      (∑ i,|Y 0 i|) ≤ ∑ i,|u i|+(Fintype.card I:ℝ)*e 0) |>.trans (by simpa using room 0 (by simp))
  | cons i l ih =>
    intro j time
    by_cases inside : j≤l.length
    · obtain ⟨z,_,hz,_,tail⟩ := ht
      have zn : (∑ k,|z k|) ≤ (∑ k,|u k|)+2*Real.log (2/δ)/B := by
        have each (k) : |z k| ≤ |z k-fire a i u k|+|fire a i u k| := by
          simpa using abs_add_le (z k-fire a i u k) (fire a i u k)
        have sum := Finset.sum_le_sum (s:=Finset.univ) fun k _ => each k
        rw [Finset.sum_add_distrib] at sum
        linarith [fire_norm ha hs i u]
      apply ih tail (fun t h => hpert t (by simp; omega)) (fun t h => es t (by simp; omega)) _ j inside
      intro t time
      have rr := room t (by simp; omega)
      simp only [List.length_cons,Nat.cast_succ] at rr
      nlinarith only [rr,zn]
    · have endtime : j=(i::l).length := by simp at time ⊢;omega
      subst j
      have bound := (shadow ha ha' hs hB ht Y hind (fun k hk _ => hpert k hk) e e0 es room).1
      have each k : |Y (i::l).length k| ≤ |u k|+e (i::l).length := by
        have t := abs_add_le (Y (i::l).length k-u k) (u k)
        rw [sub_add_cancel] at t
        linarith [bound k]
      have sum := Finset.sum_le_sum (s:=Finset.univ) fun k _ => each k
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
      exact sum.trans (by simpa using room (i::l).length le_rfl)

end LongTails.Proofs.SeparableLogisticAlternatingStart

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticShadow

namespace LongTails.Proofs.SeparableLogisticAlternatingStart

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] in
private lemma sum_abs_bound {s : I → ℝ} {K : ℝ} (bd : (∑ i,|s i|)≤K) :
    |∑ i,s i|≤K := (Finset.abs_sum_le_sum_abs ..).trans bd

omit [DecidableEq I] [Fintype J] in
lemma helpersCold {S : ℕ → I → ℝ} {P : ℕ → J → ℝ} {C W : ℕ → ℝ}
    {T : ℕ} {s M h : ℝ} (sl : 9/10 ≤ s) (mp : 10 ≤ M)
    (ratio : 6*(Fintype.card I:ℝ)≤M)
    (target : ∀t≤T, (∑ i,|S t i|)≤1/32)
    (start : ∀j, 1/5 ≤ P 0 j)
    (sumEq : ∀t≤T,s*C t ≤ (∑i,S t i)-(∑i,S 0 i)+(Fintype.card I:ℝ)*W t)
    (temp : ∀t≤T,∀j, P 0 j-C t/M-W t ≤ P t j)
    (dust : ∀t≤T,W t ≤ h) (hu : h≤1/100) :
    ∀t≤T,∀j,1/8 ≤ P t j := by
  intro t time j
  have st := abs_le.mp (sum_abs_bound (target t time))
  have sb := abs_le.mp (sum_abs_bound (target 0 (Nat.zero_le _)))
  have wd := (dust t time).trans hu
  have sp : 0<s := by linarith
  have Mp : 0<M := by linarith
  have dose : C t ≤ M/20 := by
    by_contra! high
    have strict :=  mul_lt_mul_of_pos_left high sp
    have inc := sumEq t time
    nlinarith only [inc,strict,mp,st.2,sb.1,ratio,
      mul_le_mul_of_nonneg_left wd (Nat.cast_nonneg (Fintype.card I)),mul_le_mul_of_nonneg_right sl Mp.le]
  have budget : C t/M≤1/20 := (div_le_iff₀ Mp).mpr (by linarith)
  linarith [start j,temp t time j]

noncomputable def low (B : ℝ) (p : ℝ) := min (Real.sigmoid (-(B*p))) (Real.exp (-(B/8)))

lemma unclipped {B p : ℝ} (bp : 0≤B) (hot : 1/8 ≤ p) :
    low B p=Real.sigmoid (-(B*p)) := by
  apply min_eq_left
  simpa only [div_eq_mul_inv,one_mul] using Simulator.sigmoid_tail bp hot

omit [Fintype J] in
lemma tailClock {a B δ E H d M : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : ((Fintype.card I : ℝ)-1)*a ≤ 1) (hB : 0 ≤ B)
    {l : List I} {u w : I → ℝ} (ht : trace a B δ E l u w)
    (Y : ℕ → I → ℝ) (P : ℕ → J → ℝ)
    (hind : ∀ i, |Y 0 i-w i| ≤ d)
    (hpert : ∀ t < l.length, ∀ i, |Y (t+1) i-scoreStep a B (Y t) i| ≤ H)
    (e : ℕ → ℝ) (e0 : d ≤ e 0)
    (es : ∀ j < l.length, H+(1+(Fintype.card I : ℝ)*B)*e j+E ≤ e (j+1))
    (room : ∀ j ≤ l.length, (∑ k, |u k|)+((l.length : ℝ)-j)*(2*Real.log (2/δ)/B)+
      (Fintype.card I : ℝ)*e j ≤ 1/32)
    (C W : ℕ → ℝ) (s : ℝ) (sl : 9/10 ≤ s) (mp : 10 ≤ M)
    (ratio : 6*(Fintype.card I:ℝ)≤M)
    (start : ∀j,1/5 ≤ P 0 j)
    (sumEq : ∀t≤l.length,s*C t ≤ (∑i,Y t i)-(∑i,Y 0 i)+(Fintype.card I:ℝ)*W t)
    (temp : ∀t≤l.length,∀j,P 0 j-C t/M-W t ≤ P t j)
    (dust : ∀t≤l.length,W t ≤1/100) :
    (∀t≤l.length,∀j, low B (P t j)=Real.sigmoid (-(B*P t j))) ∧
    ∀ j < l.length, ∃ i, δ/2-B*e j ≤ Real.sigmoid (-(B*Y j i)) := by
  have target := shadowAll ha ha' hs hB ht Y hind hpert e e0 es room
  have cool := helpersCold sl mp ratio target start sumEq temp dust le_rfl
  exact ⟨fun t time j => unclipped hB (cool t time j),
    (shadow ha ha' hs hB ht Y hind (fun t time _ => hpert t time) e e0 es room).2⟩

end LongTails.Proofs.SeparableLogisticAlternatingStart

open scoped BigOperators
namespace LongTails.Proofs.SeparableLogisticAlternatingStart

variable {I J : Type*} [Fintype I] [Fintype J]

lemma doseBound {G : I → I → ℝ} {K : J → I → ℝ} {H : J → J → ℝ}
    {s M : ℝ} (Mp : 10 ≤ M) (col : ∀i, (∑j,G i j)=s)
    (pair : ∀j i,-(1/M)≤K j i) (unit : ∀j i,-1≤H j i)
    (c : I → ℝ) (w : J → ℝ) (cn : ∀i,0≤c i) (wn : ∀j,0≤w j)
    (y0 y : I → ℝ) (p0 p : J → ℝ)
    (core : ∀i,y i=y0 i+(∑j,c j*G j i)+(∑j,w j*K j i))
    (helper : ∀i,p i=p0 i+(∑j,c j*K i j)+(∑j,w j*H j i)) :
    s*(∑i,c i) ≤ (∑i,y i)-(∑i,y0 i)+Fintype.card I*(∑j,w j) ∧
    ∀j,p0 j-(∑i,c i)/M-(∑i,w i)≤p j := by
  have inv : 1/M≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have kk (j : J) (i : I) : -1 ≤ K j i := by linarith [pair j i]
  have co (i) : y0 i+(∑j,c j*G j i)-(∑j,w j) ≤ y i := by
    have low := Finset.sum_le_sum (s:=Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (kk j i) (wn j)
    simp only [mul_neg_one,Finset.sum_neg_distrib] at low
    linarith [core i]
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => co i
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  rw [Finset.sum_comm (f:=fun i j => c j*G j i)] at sum
  simp_rw [← Finset.mul_sum,col] at sum
  rw [← Finset.sum_mul] at sum
  refine ⟨by linarith,?_⟩
  intro j
  have a := Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (pair j i) (cn i)
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (unit i j) (wn i)
  simp only [mul_neg_one,Finset.sum_neg_distrib] at b
  rw [← Finset.sum_mul] at a
  rw [helper j]
  rw [show (∑ i,c i)*(-(1/M))= -((∑ i,c i)/M) by ring] at a
  linarith only [a,b]

variable {A D : Type*} [Fintype A] [Fintype D]
lemma cumulative {Y : ℕ → D → ℝ} {P : ℕ → A → ℝ} {sM : A → D → ℝ}
    {dM : D → D → ℝ} {hM : A → A → ℝ}
    {u : ℕ → D → ℝ} {w : ℕ → A → ℝ}
    (stepC : ∀t i, Y (t+1) i=Y t i+(∑j,u t j*dM j i)+(∑j,w t j*sM j i))
    (stepH : ∀t i, P (t+1) i=P t i+(∑j,u t j*sM i j)+(∑j,w t j*hM j i))
    (t : ℕ) :
    let c:= fun i=>∑ q∈Finset.range t,u q i
    let k:= fun i=>∑ q∈Finset.range t,w q i
    (∀i,Y t i=Y 0 i+(∑j,c j*dM j i)+(∑j,k j*sM j i)) ∧
    (∀i,P t i=P 0 i+(∑j,c j*sM i j)+(∑j,k j*hM j i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    dsimp only at ih ⊢
    simp only [Finset.sum_range_succ,add_mul,Finset.sum_add_distrib,stepC t,stepH t,ih.1,ih.2]
    constructor <;> intro i <;> ring

lemma cumulativeLow {B : ℝ} (P : ℕ → A → ℝ) (t : ℕ) :
    (∑j,∑q∈Finset.range t, low B (P q j)) ≤ (Fintype.card A:ℝ)*t*Real.exp (-(B/8)) := by
  have pw (i : A) (q : ℕ): low B (P q i) ≤ Real.exp (-(B/8)) := min_le_right ..
  have one (i) := Finset.sum_le_sum (s:=Finset.range t) fun q _ => pw i q
  have all := Finset.sum_le_sum (s:=Finset.univ) fun i _ => one i
  simpa [mul_assoc] using all

end LongTails.Proofs.SeparableLogisticAlternatingStart

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticHelper

namespace LongTails.Proofs.SeparableLogisticAlternatingStart

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def capped (x : I → E) (y : J → E) (B : ℝ) (init : E) : ℕ → E
  | 0 => init
  | t+1 =>
    let w := capped x y B init t
    w+(∑ i,Real.sigmoid (-(B*⟪w,x i⟫)) • x i)+(∑ j,low B ⟪w,y j⟫ • y j)

lemma tailRun (x : I → E) (y : J → E) (init : E) (s M : ℝ)
    {a B δ err d : ℝ} (ha : 0≤a) (ha' : a≤1) (ss : s=1-((Fintype.card I:ℝ)-1)*a)
    (sl : 9/10 ≤ s) (mp : 10≤M) (ratio : 6*(Fintype.card I:ℝ)≤M)
    (gram : ∀j i,⟪x j,x i⟫=column a j i) (pair : ∀j i,-(1/M)≤⟪y j,x i⟫)
    (bound : ∀j i,|⟪y j,x i⟫|≤1) (unit : ∀j i,-1≤⟪y j,y i⟫) (hB : 0≤B)
    {l : List I} {u w : I → ℝ} (tr : trace a B δ err l u w)
    (small : ∀ i,|⟪init,x i⟫-w i|≤d) (start : ∀j,1/5≤⟪init,y j⟫)
    (e : ℕ → ℝ) (e0 : d≤e 0)
    (es : ∀t<l.length,(Fintype.card J:ℝ)*Real.exp (-(B/8))+
      (1+(Fintype.card I:ℝ)*B)*e t+err ≤e (t+1))
    (room : ∀ t≤l.length, (∑i,|u i|)+((l.length:ℝ)-t)*(2*Real.log (2/δ)/B)+
      (Fintype.card I:ℝ)*e t≤1/32)
    (tiny : (Fintype.card J:ℝ)*l.length*Real.exp (-(B/8))≤1/100)
    (P : ℕ → E) (at0 : P 0=init)
    (step : ∀t<l.length,P (t+1)=P t+(∑i,Real.sigmoid (-(B*⟪P t,x i⟫)) • x i)+
      (∑j,Real.sigmoid (-(B*⟪P t,y j⟫)) • y j)) :
    ∀t<l.length, ∃i, δ/2-B*e t ≤ Real.sigmoid (-(B*⟪P t,x i⟫)) := by
  let Q := capped x y B init
  let Y := fun t i => ⟪Q t,x i⟫
  let Z := fun t j => ⟪Q t,y j⟫
  let U := fun t i => Real.sigmoid (-(B*Y t i))
  let D := fun t j => low B (Z t j)
  let A := fun t i => ∑ q∈Finset.range t,U q i
  let W := fun t i => ∑ q∈Finset.range t,D q i
  have un (t i) : 0≤D t i := le_min (Real.sigmoid_nonneg _) (Real.exp_pos _).le
  have ucap (t i) : D t i≤Real.exp (-(B/8)) := min_le_right ..
  have row (t i) : Y (t+1) i=Y t i+(∑j,U t j*⟪x j,x i⟫)+(∑j,D t j*⟪y j,x i⟫) := by
    simp only [Y,Q,capped,inner_add_left,sum_inner,real_inner_smul_left,U,D,Z]
  have help (t j) : Z (t+1) j=Z t j+(∑i,U t i*⟪y j,x i⟫)+(∑i,D t i*⟪y i,y j⟫) := by
    have swap i : ⟪y j,x i⟫=⟪x i,y j⟫ := real_inner_comm _ _
    simp only [Z,Q,capped,inner_add_left,sum_inner,real_inner_smul_left,U,D,Y,swap]
  have col (j) : (∑i,⟪x j,x i⟫)=s := by
    have c (i) : ⟪x j,x i⟫=column a i j := (real_inner_comm _ _).trans (gram i j)
    simp only [c]
    have eq := gram_sum a (fun _:I => (1:ℝ)) j
    simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at eq
    rw [eq,ss];ring
  have measured (t) := cumulative row help t
  have bills (t) := doseBound mp col pair unit (A t) (W t)
    (fun i => Finset.sum_nonneg fun _ _ => Real.sigmoid_nonneg _) (fun i => Finset.sum_nonneg fun _ _ => un _ i)
    (Y 0) (Y t) (Z 0) (Z t) (measured t).1 (measured t).2
  have hs : ((Fintype.card I:ℝ)-1)*a≤1 := by linarith
  have pert (t : ℕ) (_ : t<l.length) (i) :
      |Y (t+1) i-scoreStep a B (Y t) i|≤(Fintype.card J:ℝ)*Real.exp (-(B/8)) := by
    rw [row,scoreStep]
    simp_rw [gram,U]
    rw [add_sub_cancel_left]
    have ones (j) : |D t j*⟪y j,x i⟫| ≤ Real.exp (-(B/8)) := by
      rw [abs_mul,abs_of_nonneg (un t j)]
      simpa using mul_le_mul (ucap t j) (bound j i) (abs_nonneg _) (Real.exp_pos _).le
    exact (Finset.abs_sum_le_sum_abs ..).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) fun j _ => ones j)
  have dust (t : ℕ) (time : t≤l.length) : (∑i,W t i)≤1/100 :=
    (cumulativeLow Z t).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast time) (Nat.cast_nonneg _)) (Real.exp_pos _).le).trans tiny)
  obtain ⟨frozen,hits⟩ := tailClock ha ha' hs hB tr Y Z small pert e e0 es room
    (fun t => ∑ i,A t i) (fun t => ∑ i,W t i) s sl mp ratio start
    (fun t _ => (bills t).1) (fun t _ => (bills t).2) dust
  have equal (t) (time : t≤l.length) : P t=Q t := by
    induction t with
    | zero => exact at0
    | succ t ih =>
      rw [step t (by omega),ih (by omega)]
      change _=Q t+(∑ i,U t i • x i)+(∑j,low B (Z t j) • y j)
      simp only [frozen t (by omega),U,Y,Z]
  intro t time
  rw [equal t time.le]
  exact hits t time

end LongTails.Proofs.SeparableLogisticAlternatingStart
