import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ScoreSchedule
import LongTails.Proofs.SeparableLogisticSeededStart.Execution

open LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticSparseCycle.Replay
variable {I:Type*} [Fintype I]

lemma allMass {G:I→I→ℝ} {B δ M err ghost:ℝ} (entry:∀i j,|G i j| ≤ 1)(bp:0 ≤ B)
    {l:List I} {v w:I→ℝ} (tr:Trace G B δ M err l v w)(vn:∀i,0 ≤ v i)(vm:(∑i,v i) ≤ M)
    (ψ:ℕ→I→ℝ)(e:ℕ→ℝ)(init:∀i,|ψ 0 i-w i| ≤ e 0)
    (step:∀t<l.length,∀i,|ψ (t+1) i-advance G B (ψ t) i| ≤ ghost)
    (grow:∀t<l.length,ghost+(1+Fintype.card I*B)*e t+err ≤ e (t+1)):
    ∀t ≤ l.length,(∑i,|ψ t i|) ≤ M+(Fintype.card I:ℝ)*e t:=by
  intro t tt
  by_cases endT:t=l.length
  · subst t
    have endErr:=(tr.replay entry bp ψ e init (fun t ht _=>step t ht) grow).1
    have bd(i): |ψ l.length i| ≤ v i+e l.length:=by
      have h:=abs_add_le (ψ l.length i-v i) (v i)
      rw [sub_add_cancel,abs_of_nonneg (vn i)] at h
      linarith only [h,endErr i]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bd i)).trans (by simp [Finset.sum_add_distrib,nsmul_eq_mul,vm])
  · induction tr with
    | nil => simp at tt endT;omega
    | @cons k l v u w mass pos heat back rest ih =>
      have early:t ≤ l.length:=by simp only [List.length_cons] at tt endT;omega
      by_cases eq:t=l.length
      · subst t
        have endErr:=(rest.replay entry bp ψ e init (fun t ht _=>step t (by simp;omega)) (fun t ht=>grow t (by simp;omega))).1
        have bd(i): |ψ l.length i| ≤ u i+e l.length:=by
          have h:=abs_add_le (ψ l.length i-u i) (u i)
          rw [sub_add_cancel,abs_of_nonneg (pos i)] at h
          linarith only [h,endErr i]
        exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bd i)).trans (by simp [Finset.sum_add_distrib,nsmul_eq_mul,mass])
      · exact ih pos mass init (fun t ht=>step t (by simp;omega)) (fun t ht=>grow t (by simp;omega)) early eq
end LongTails.Proofs.SeparableLogisticSparseCycle.Replay

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Proofs.SeparableLogisticSeededStart
open LongTails.Proofs.SeparableLogisticAlternatingStart
namespace LongTails.Proofs.SeparableLogisticSparseCycle
variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [DecidableEq I] in
lemma afterBurn (x : I → E) (y : J → E) (init : E) (s M : ℝ)
    {B δ err d τ mass : ℝ} {G:I→I→ℝ} (sum:∀i,∑j,G i j=s)(entry:∀i j,|G i j| ≤ 1)
    (sl : 9/10 ≤ s) (mp : 10 ≤ M) (reserve : 1/2048 ≤ M*τ)
    (gram : ∀j i,⟪x j,x i⟫=G j i) (pair : ∀j i,-(1/M) ≤ ⟪y j,x i⟫)
    (bound : ∀j i,|⟪y j,x i⟫| ≤ 1) (unit : ∀j i,-1 ≤ ⟪y j,y i⟫) (hB : 0 ≤ B)
    {l : List I} {u w : I → ℝ} (tr : Trace G B δ mass err l u w)(un:∀i,0 ≤ u i)(um:(∑i,u i) ≤ mass)
    (small : ∀ i,|⟪init,x i⟫-w i| ≤ d) (start : ∀j,4*τ ≤ ⟪init,y j⟫)
    (e : ℕ → ℝ) (e0 : d ≤ e 0)
    (es : ∀t<l.length,(Fintype.card J:ℝ)*Real.exp (-(B*τ))+
      (1+(Fintype.card I:ℝ)*B)*e t+err  ≤ e (t+1))
    (room : ∀ t ≤ l.length, mass+
      (Fintype.card I:ℝ)*e t ≤ 1/32768)
    (tiny : (Fintype.card J:ℝ)*l.length*Real.exp (-(B*τ)) ≤ min τ (1/(32768*(Fintype.card I:ℝ))))
    (P : ℕ → E) (at0 : P 0=init)
    (step : ∀t<l.length,P (t+1)=P t+(∑i,Real.sigmoid (-(B*⟪P t,x i⟫)) • x i)+
      (∑j,Real.sigmoid (-(B*⟪P t,y j⟫)) • y j)) :
    ∀t<l.length, ∃i, δ-B*e t ≤ Real.sigmoid (-(B*⟪P t,x i⟫)) := by
  let Q := tailCapped x y B τ init
  let Y := fun t i => ⟪Q t,x i⟫
  let Z := fun t j => ⟪Q t,y j⟫
  let U := fun t i => Real.sigmoid (-(B*Y t i))
  let D := fun t j => clip B τ (Z t j)
  let A := fun t i => ∑ q∈Finset.range t,U q i
  let W := fun t i => ∑ q∈Finset.range t,D q i
  have weights (t i) : 0 ≤ D t i := le_min (Real.sigmoid_nonneg _) (Real.exp_pos _).le
  have ucap (t i) : D t i ≤ Real.exp (-(B*τ)) := min_le_right ..
  have row (t i) : Y (t+1) i=Y t i+(∑j,U t j*⟪x j,x i⟫)+(∑j,D t j*⟪y j,x i⟫) := by
    simp only [Y,Q,tailCapped,inner_add_left,sum_inner,real_inner_smul_left,U,D,Z]
  have help (t j) : Z (t+1) j=Z t j+(∑i,U t i*⟪y j,x i⟫)+(∑i,D t i*⟪y i,y j⟫) := by
    have swap i : ⟪y j,x i⟫=⟪x i,y j⟫ := real_inner_comm _ _
    simp only [Z,Q,tailCapped,inner_add_left,sum_inner,real_inner_smul_left,U,D,Y,swap]
  have col (j) : (∑i,⟪x j,x i⟫)=s := by
    simpa only [gram] using sum j
  have measured (t) := cumulative row help t
  have bills (t) := doseBound mp col pair unit (A t) (W t)
    (fun i => Finset.sum_nonneg fun _ _ => Real.sigmoid_nonneg _) (fun i => Finset.sum_nonneg fun _ _ => weights _ i)
    (Y 0) (Y t) (Z 0) (Z t) (measured t).1 (measured t).2
  have pert (t : ℕ) (_ : t<l.length) (i) :
      |Y (t+1) i-advance G B (Y t) i| ≤ (Fintype.card J:ℝ)*Real.exp (-(B*τ)) := by
    rw [row,LongTails.Proofs.SeparableLogisticObtuse.advance]
    simp only [gram,U]
    rw [add_sub_cancel_left]
    have ones (j) : |D t j*⟪y j,x i⟫| ≤ Real.exp (-(B*τ)) := by
      rw [abs_mul,abs_of_nonneg (weights t j)]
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
  have ini(i):|Y 0 i-w i| ≤ e 0:=(small i).trans e0
  have target (t)(ht:t ≤ l.length):(∑i,|Y t i|) ≤ 1/32768:=
    (LongTails.Proofs.SeparableLogisticSparseCycle.Replay.allMass entry hB tr un um Y e ini pert es t ht).trans (room t ht)
  have frozen (t:ℕ)(time:t ≤ l.length)(j:J):clip B τ (Z t j)=Real.sigmoid (-(B*Z t j)):=by
    apply min_eq_left
    apply LongTails.Proofs.SeparableLogisticAlternatingStart.Simulator.sigmoid_tail hB
    have st := abs_le.mp ((Finset.abs_sum_le_sum_abs ..).trans (target t time))
    have sb := abs_le.mp ((Finset.abs_sum_le_sum_abs ..).trans (target 0 (Nat.zero_le _)))
    have inc:=(bills t).1
    have sz:(Fintype.card I:ℝ)*(∑i,W t i) ≤ 1/32768:=by
      by_cases h:(Fintype.card I:ℝ)=0
      · rw [h,zero_mul];norm_num
      have rp:=lt_of_le_of_ne (Nat.cast_nonneg (Fintype.card I):0 ≤ (Fintype.card I:ℝ)) (Ne.symm h)
      have bound:=(le_div_iff₀ (show 0<32768*(Fintype.card I:ℝ) by positivity)).mp ((dust t time).trans (min_le_right ..))
      nlinarith only [bound]
    apply tailReserve sl (by linarith only [mp]) reserve (start j) _ sz ((dust t time).trans (min_le_left ..)) ((bills t).2 j)
    linarith only [inc,st.2,sb.1]
  have hits:=(tr.replay entry hB Y e ini (fun t ht _=>pert t ht) es).2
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

end LongTails.Proofs.SeparableLogisticSparseCycle

open LongTails.Proofs.SeparableLogisticSeededStart (Kit rows tagOf covers actualData counted sumTag)
open LongTails.Proofs.SeparableLogisticObtuse (Trace Network)
open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticSparseCycle
set_option maxHeartbeats 1500000 in
lemma stoppedTrace {p:Params} {r m T:ℕ} {c σ s M f B δ d err mass:ℝ} {G:Fin r→Fin r→ℝ} {θ:Fin r→ℝ} {x:Fin r→Point p}
    (K:Kit x θ c σ s m M) (v:(Fin r ⊕ (Fin m × Option Bool)) ≃ Fin p.n)
    (rp:0 < p.R)(gp:0 < p.γ)(price:‖K.V‖=p.R/p.γ)(sz:∀i,‖x i‖=1)(ml:0 < m)
    (net:Network G f s)(bp:0 ≤ B)(sl:9/10 ≤ s)(su:s ≤ 1)(sp:256 ≤ σ)
    (eq:M=(m:ℝ)*((T:ℝ)+1))(mu:M ≤ m*σ/8)(Mmin:10 ≤ M)(reserve:1/2048 ≤ M*(1/(64*σ)))
    (gram:∀i j,⟪x i,x j⟫=G i j)(zn:∀i,0 ≤ θ i)
    {cal:List (Fin r)} {u:Fin r→ℝ} (tr:Trace G B δ mass err cal u θ)(up:∀i,0 ≤ u i)(um:(∑i,u i) ≤ mass)
    (dust:(T:ℝ)*(p.n:ℝ)*Real.exp (-(B*(1/(16*σ)))) ≤ d)(db:d ≤ 1/(16*σ))
    (e:ℕ→ℝ) (e0:d ≤ e 0)
    (es:∀t<cal.length,(3*(m:ℝ))*Real.exp (-(B*(1/(64*σ))))+(1+(r:ℝ)*B)*e t+err ≤ e (t+1))
    (room:∀t ≤ cal.length,mass+(r:ℝ)*e t ≤ 1/32768)
    (tiny:3*(m:ℝ)*cal.length*Real.exp (-(B*(1/(64*σ)))) ≤ min (1/(64*σ)) (1/(32768*(r:ℝ))))
    (acc:(p.n:ℝ)*p.ε < 1/2) (tailAcc:∀t<cal.length,(p.n:ℝ)*p.ε < δ-B*e t):
    ∃D:Instance p,∀t ≤ cal.length,p.ε < loss D.val ((stoppedStep D.val (B*(p.n:ℝ)/p.R^2))^[t] 0) := by
  classical
  let X:=rows K
  let tag:=tagOf v
  let P:=point (X ∘ tag) B
  have onto:Function.Surjective tag:=covers ml v
  obtain ⟨D,actual⟩:=actualData K tag onto rp gp sz price
  have sz' (i):‖X i‖ ≤ 1:=by
    cases i with
    | inl i => exact (sz i).le
    | inr k => cases k with | none => exact K.unit.le | some b => exact K.bounded b
  have bound (i j):|⟪X i,X j⟫| ≤ 1:=(abs_real_inner_le_norm ..).trans (by simpa using mul_le_mul (sz' i) (sz' j) (norm_nonneg _) zero_le_one)
  have col(i):∑j,⟪x j,x i⟫=s:=by simp_rw [gram,net.symmetric _ i];exact net.row i
  obtain ⟨start,cold,early⟩:=LongTails.Proofs.SeparableLogisticSeededStart.burnEndOfGram K T tag onto bp (by exact_mod_cast ml : 1 ≤ (m:ℝ)) sl sp eq mu col sz' zn
    (counted v) (by simpa using dust) db
  let y:=fun j:Fin m × Option Bool=>X (.inr j.2)
  let P':=fun t:ℕ=>P (T+1+t)
  have card:(Fintype.card (Fin m × Option Bool):ℝ)=3*(m:ℝ):=by simp;ring
  have pair (j i):-(1/M) ≤ ⟪y j,x i⟫:=by
    cases eqj:j.2 with
    | none => simp only [y,eqj,X,rows,K.clean];linarith only [one_div_nonneg.mpr (by linarith only [Mmin] : 0 ≤ M)]
    | some b => simp only [y,eqj,X,rows,K.cross];rw [←neg_div];apply div_le_div_of_nonneg_right _ (by linarith only [Mmin]);linarith only [su,zn i]
  have step (t:ℕ) (_:t<cal.length) : P' (t+1)=P' t+(∑i,Real.sigmoid (-(B*⟪P' t,x i⟫)) • x i)+
      (∑j,Real.sigmoid (-(B*⟪P' t,y j⟫)) • y j) := by
    change P (T+1+t)+(∑i,Real.sigmoid (-(B*⟪P' t,X (tag i)⟫)) • X (tag i))=_
    rw [sumTag v (fun j=>Real.sigmoid (-(B*⟪P' t,X j⟫)) • X j)]
    exact (add_assoc ..).symm
  have hit:=afterBurn x y (P (T+1)) s M net.row net.bounded sl Mmin reserve gram pair
    (fun j i=>bound (.inr j.2) (.inl i)) (fun j i=>(abs_le.mp (bound (.inr j.2) (.inr i.2))).1) bp tr up um start
    (fun j=>cold j.2) e e0 (by simpa only [card,Fintype.card_fin] using es)
    (by simpa only [Fintype.card_fin] using room) (by simpa only [card,Fintype.card_fin] using tiny) P' (by simp [P']) step
  refine ⟨D,?_⟩
  intro t tm
  have miss (v:ℕ) (vm:v≤t) : p.ε<loss D.val ((LongTails.Proofs.SeparableLogisticExecution.step D.val (B*(p.n:ℝ)/p.R^2))^[v] 0) := by
    have pos : ∃i,(p.n:ℝ)*p.ε<Real.sigmoid (-(B*⟪P v,X (tag i)⟫)) := by
      by_cases v0:v<(T+1)
      · obtain ⟨i,fire⟩:=early v v0
        exact ⟨i,acc.trans_le fire⟩
      · let j:=v-(T+1)
        have vj : (T+1)+j=v := by dsimp [j];omega
        have time : j<cal.length := by dsimp [j];omega
        obtain ⟨i,fi⟩:=hit j time
        obtain ⟨i',eq⟩:=onto (.inl i)
        refine ⟨i',?_⟩
        rw [eq,←vj]
        exact (tailAcc j time).trans_le fi
    obtain ⟨i,row⟩:=pos
    have hval:=LongTails.Proofs.SeparableLogisticActiveData.row_loss D.val ((B/p.R) • P v) i
    rw [score_scaled D.val (X ∘ tag) rp.ne' actual B (P v) i] at hval
    rw [path_scaled D.val (X ∘ tag) rp.ne' actual]
    apply lt_of_lt_of_le _ hval
    rw [lt_div_iff₀ (by exact_mod_cast p.n.pos:0<(p.n:ℝ))]
    simpa only [mul_comm,Function.comp_apply] using row
  rw [stopped_of_miss D.val _ t (fun j h=>miss j h.le)]
  exact miss t le_rfl

end LongTails.Proofs.SeparableLogisticSparseCycle
