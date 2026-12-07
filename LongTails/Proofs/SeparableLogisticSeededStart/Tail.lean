import LongTails.Proofs.SeparableLogisticAlternatingStart.Tail

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticHelper

open LongTails.Proofs.SeparableLogisticShadow
open LongTails.Proofs.SeparableLogisticAlternatingStart
namespace LongTails.Proofs.SeparableLogisticSeededStart

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq I] in
private lemma sum_abs_bound {s : I → ℝ} {K : ℝ} (bd : (∑ i,|s i|)≤K) :
    |∑ i,s i|≤K := (Finset.abs_sum_le_sum_abs ..).trans bd

omit [DecidableEq I] [Fintype J] in
noncomputable def clip (B τ p:ℝ) := min (Real.sigmoid (-(B*p))) (Real.exp (-(B*τ)))

lemma tailReserve {C W Z Z₀ M τ r s:ℝ} (sn:9/10 ≤ s)(mp:0 < M)(reserve:1/2048 ≤ M*τ)
    (start:4*τ ≤ Z₀)(mass:s*C ≤ 2/32768+r*W)(size:r*W ≤ 1/32768)(dust:W ≤ τ)
    (temp:Z₀-C/M-W ≤ Z) : τ ≤ Z:=by
  have cp:C ≤ 1/8192:=by
    by_contra! g;have mul:=mul_lt_mul_of_pos_left g (show 0 < s by linarith only [sn])
    nlinarith only [mul,mass,size,sn]
  have d:C/M ≤ τ/4:=(div_le_iff₀ mp).mpr (by nlinarith only [reserve,cp])
  have lp:0 ≤ τ:=by by_contra! n;nlinarith only [reserve,mul_nonpos_of_nonneg_of_nonpos mp.le n.le]
  linarith only [start,temp,dust,d,lp]

noncomputable def tailCapped (x : I → E) (y : J → E) (B τ : ℝ) (init : E) : ℕ → E
  | 0 => init
  | t+1 =>
    let w := tailCapped x y B τ init t
    w+(∑ i,Real.sigmoid (-(B*⟪w,x i⟫)) • x i)+(∑ j,clip B τ ⟪w,y j⟫ • y j)

lemma afterBurn (x : I → E) (y : J → E) (init : E) (s M : ℝ)
    {a B δ err d τ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ss : s=1-((Fintype.card I:ℝ)-1)*a)
    (sl : 9/10 ≤ s) (mp : 10 ≤ M) (reserve : 1/2048 ≤ M*τ)
    (gram : ∀j i,⟪x j,x i⟫=column a j i) (pair : ∀j i,-(1/M) ≤ ⟪y j,x i⟫)
    (bound : ∀j i,|⟪y j,x i⟫| ≤ 1) (unit : ∀j i,-1 ≤ ⟪y j,y i⟫) (hB : 0 ≤ B)
    {l : List I} {u w : I → ℝ} (tr : trace a B δ err l u w)
    (small : ∀ i,|⟪init,x i⟫-w i| ≤ d) (start : ∀j,4*τ ≤ ⟪init,y j⟫)
    (e : ℕ → ℝ) (e0 : d ≤ e 0)
    (es : ∀t<l.length,(Fintype.card J:ℝ)*Real.exp (-(B*τ))+
      (1+(Fintype.card I:ℝ)*B)*e t+err  ≤ e (t+1))
    (room : ∀ t ≤ l.length, (∑i,|u i|)+((l.length:ℝ)-t)*(2*Real.log (2/δ)/B)+
      (Fintype.card I:ℝ)*e t ≤ 1/32768)
    (tiny : (Fintype.card J:ℝ)*l.length*Real.exp (-(B*τ)) ≤ min τ (1/(32768*(Fintype.card I:ℝ))))
    (P : ℕ → E) (at0 : P 0=init)
    (step : ∀t<l.length,P (t+1)=P t+(∑i,Real.sigmoid (-(B*⟪P t,x i⟫)) • x i)+
      (∑j,Real.sigmoid (-(B*⟪P t,y j⟫)) • y j)) :
    ∀t<l.length, ∃i, δ/2-B*e t ≤ Real.sigmoid (-(B*⟪P t,x i⟫)) := by
  let Q := tailCapped x y B τ init
  let Y := fun t i => ⟪Q t,x i⟫
  let Z := fun t j => ⟪Q t,y j⟫
  let U := fun t i => Real.sigmoid (-(B*Y t i))
  let D := fun t j => clip B τ (Z t j)
  let A := fun t i => ∑ q∈Finset.range t,U q i
  let W := fun t i => ∑ q∈Finset.range t,D q i
  have un (t i) : 0 ≤ D t i := le_min (Real.sigmoid_nonneg _) (Real.exp_pos _).le
  have ucap (t i) : D t i ≤ Real.exp (-(B*τ)) := min_le_right ..
  have row (t i) : Y (t+1) i=Y t i+(∑j,U t j*⟪x j,x i⟫)+(∑j,D t j*⟪y j,x i⟫) := by
    simp only [Y,Q,tailCapped,inner_add_left,sum_inner,real_inner_smul_left,U,D,Z]
  have help (t j) : Z (t+1) j=Z t j+(∑i,U t i*⟪y j,x i⟫)+(∑i,D t i*⟪y i,y j⟫) := by
    have swap i : ⟪y j,x i⟫=⟪x i,y j⟫ := real_inner_comm _ _
    simp only [Z,Q,tailCapped,inner_add_left,sum_inner,real_inner_smul_left,U,D,Y,swap]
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
  have hs : ((Fintype.card I:ℝ)-1)*a ≤ 1 := by linarith
  have pert (t : ℕ) (_ : t<l.length) (i) :
      |Y (t+1) i-scoreStep a B (Y t) i| ≤ (Fintype.card J:ℝ)*Real.exp (-(B*τ)) := by
    rw [row,scoreStep]
    simp_rw [gram,U]
    rw [add_sub_cancel_left]
    have ones (j) : |D t j*⟪y j,x i⟫| ≤ Real.exp (-(B*τ)) := by
      rw [abs_mul,abs_of_nonneg (un t j)]
      simpa using mul_le_mul (ucap t j) (bound j i) (abs_nonneg _) (Real.exp_pos _).le
    exact (Finset.abs_sum_le_sum_abs ..).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) fun j _ => ones j)
  have dust (t : ℕ) (time : t ≤ l.length) : (∑i,W t i) ≤ min τ (1/(32768*(Fintype.card I:ℝ))) := by
    dsimp only [W];rw [Finset.sum_comm]
    have inner (j:ℕ):(∑i,D j i) ≤ Fintype.card J*Real.exp (-(B*τ)):=by
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>ucap j i)
    have all:=Finset.sum_le_sum (s:=Finset.range t) (fun j _=>inner j)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at all
    have inc:(t:ℝ) ≤ l.length:=by exact_mod_cast time
    nlinarith only [all,tiny,mul_le_mul_of_nonneg_right inc (show 0 ≤ (Fintype.card J:ℝ)*Real.exp (-(B*τ)) by positivity)]
  have target:=shadowAll ha ha' hs hB tr Y small pert e e0 es room
  have frozen (t:ℕ)(time:t ≤ l.length)(j:J):clip B τ (Z t j)=Real.sigmoid (-(B*Z t j)):=by
    apply min_eq_left
    apply LongTails.Proofs.SeparableLogisticAlternatingStart.Simulator.sigmoid_tail hB
    have st := abs_le.mp (sum_abs_bound (target t time))
    have sb := abs_le.mp (sum_abs_bound (target 0 (Nat.zero_le _)))
    have inc:=(bills t).1
    have sz:(Fintype.card I:ℝ)*(∑i,W t i) ≤ 1/32768:=by
      by_cases h:(Fintype.card I:ℝ)=0
      · rw [h,zero_mul];norm_num
      have rp:=lt_of_le_of_ne (Nat.cast_nonneg (Fintype.card I):0 ≤ (Fintype.card I:ℝ)) (Ne.symm h)
      have bound:=(le_div_iff₀ (show 0<32768*(Fintype.card I:ℝ) by positivity)).mp ((dust t time).trans (min_le_right ..))
      nlinarith only [bound]
    apply tailReserve sl (by linarith only [mp]) reserve (start j) _ sz ((dust t time).trans (min_le_left ..)) ((bills t).2 j)
    linarith only [inc,st.2,sb.1]
  have hits:= (shadow ha ha' hs hB tr Y small (fun t ht _=>pert t ht) e e0 es room).2
  have equal (t) (time : t ≤ l.length) : P t=Q t := by
    induction t with
    | zero => exact at0
    | succ t ih =>
      rw [step t (by omega),ih (by omega)]
      change _=Q t+(∑ i,U t i • x i)+(∑j,clip B τ (Z t j) • y j)
      simp only [frozen t (by omega),U,Y,Z]
  intro t time
  rw [equal t time.le]
  exact hits t time

end LongTails.Proofs.SeparableLogisticSeededStart
