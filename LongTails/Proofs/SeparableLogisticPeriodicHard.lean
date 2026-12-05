import LongTails.Proofs.SeparableLogisticPeriodicBank

namespace LongTails.Proofs.SeparableLogisticPeriodicHard

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution SeparableLogisticPeriodicBank
open SeparableLogisticPeriodicSchedule SeparableLogisticPeriodicResponse SeparableLogisticPeriodicExtended
open SeparableLogisticPeriodicEmbedding SeparableLogisticPeriodicMix SeparableLogisticPeriodicReplay

variable {T r:ℕ} {ι κ J:Type*} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq ι] [DecidableEq κ]
variable {S:Schedule T r ι κ} (Q:Bank S J)

def mult : Key (A ι κ r)→ℕ
  | none=>1
  | some none=>Q.k
  | some (some i)=>Q.m i

noncomputable def gain (i:Key (A ι κ r)) := Q.B*(mult Q i:ℝ)

lemma real_counts (i:Key (A ι κ r)) : (mult Q i:ℝ)=counts (fun i=>(Q.m i:ℝ)) Q.k i := by
  rcases i with _|(_|i) <;> simp [mult,counts]

lemma gain_eq : gain Q=fun j=>Q.B*counts (fun i=>(Q.m i:ℝ)) Q.k j := by
  funext i;rw [gain,real_counts]

lemma read (v:Controller T r ι κ) (t:Fin T) (i:A ι κ r) :
    base (start (gain Q) (H Q v)) S.a (fun s=>active (S.row s)) (H Q v) t (active i)=
    base (scores Q v) S.a S.row (raw Q v) t i := by
  have init:start (gain Q) (H Q v) (active i)=scores Q v i := by
    rw [gain_eq]
    exact from_zero _ _ _ _ (lt_of_lt_of_le (by norm_num) Q.bp) (by linarith only [Q.kp]) (raw Q v) (scores Q v) i
  unfold base;rw [init];rfl

lemma cold (v:Controller T r ι κ) (hv:box v) (t:Fin T) (i:Key (A ι κ r)) (hi:i≠active (S.row t)) :
    20*Real.log Q.P+1≤base (start (gain Q) (H Q v)) S.a (fun s=>active (S.row s)) (H Q v) t i := by
  have bp:0<Q.B:=lt_of_lt_of_le (by norm_num) Q.bp
  have pp:0<Q.P:=lt_of_lt_of_le (by norm_num) Q.size
  have sp:0<σ Q:=by unfold σ;positivity
  rcases i with _|(_|i)
  · apply Q.anchor.trans
    rw [gain_eq];exact anchor_base _ _ _ _ _ _ S.row S.a S.nonneg t
  · apply Q.helper.trans
    rw [gain_eq]
    apply helper_base _ bp (fun _=>by positivity) le_rfl _ _ _ S.row S.a S.nonneg le_rfl t
    intro i
    exact (abs_le.mp (SeparableLogisticPeriodicBank.bounded Q v hv (active i) helper)).1
  · have ne:i≠S.row t:=by intro h;apply hi;exact congrArg active h
    have sc:=effects S (original Q) (logits Q) sp.le pp.le Q.mass v 0
    have eq:=baseline S (original Q) (logits Q) (σ Q)
    have d:=sc.2.2 t i
    rw [sub_zero,eq.1,eq.2] at d
    have nv:‖v‖≤1:=(pi_norm_le_iff_of_nonneg zero_le_one).mpr hv
    have num:=SeparableLogisticPeriodicContinuity.scales Q.size
    have mag:(1+4*Q.P)*σ Q*‖v‖≤1 := by
      have a:=mul_le_mul_of_nonneg_left nv (show 0≤(1+4*Q.P)*σ Q by positivity)
      have e:1+4*Q.P≤10*Q.P^2:=by nlinarith only [Q.size,sq_nonneg (Q.P-1)]
      exact a.trans ((mul_one _).le.trans ((mul_le_mul_of_nonneg_right e sp.le).trans num.2.2.2.2.2.2))
    change _≤base _ _ _ _ t (active i)
    rw [read Q v t i]
    have z:20*Real.log Q.P+2≤base (logits Q) S.a S.row (original Q) t i:=Q.cold t i ne
    unfold scores raw
    linarith only [(abs_le.mp (d.trans mag)).1,z]

lemma hard {p:Params} {η h:ℝ} (Rp:0<p.R) (scale:p.R*Q.g=p.γ) (stepSize:h=η*p.R^2)
    (hB:Q.B*(p.n:ℝ)=h) (hp:h≤Q.P) (mp:∀i,0<Q.m i) (nums:1+(Q.k+∑i,Q.m i)=(p.n:ℕ))
    (big:∀t,p.ε*h<S.a t) (he:p.ε<Real.log 2) :
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  classical
  have pp:0<Q.P:=lt_of_lt_of_le (by norm_num) Q.size
  have bp:0<Q.B:=lt_of_lt_of_le (by norm_num) Q.bp
  have npos:0<(p.n:ℝ):=by positivity
  have hpos:0<h:=hB ▸ mul_pos bp npos
  have total:∑i,mult Q i=(p.n:ℕ):=by simpa [Fintype.sum_option,mult] using nums
  have gs:∑i,gain Q i=h:=by simp only [gain,←Finset.mul_sum,←Nat.cast_sum,total,hB]
  have gn i:0≤gain Q i:=by unfold gain;positivity
  have rate:=SeparableLogisticPeriodicContinuity.scales Q.size
  have sp:0<σ Q:=rate.1
  have bound:5*Q.P*σ Q≤1 := by
    have num:=rate.2.2.2.2.2.2
    have pd:5*Q.P≤10*Q.P^2:=by nlinarith only [Q.size,sq_nonneg (Q.P-1)]
    exact (mul_le_mul_of_nonneg_right pd sp.le).trans num
  refine witness (mult Q) (fun i=>?_) total none Q.gp Rp scale hpos stepSize S.a Q.odds (fun s=>active (S.row s)) (gain Q)
    (fun i=>?_) Q.dose big he (H Q) (fun v=>start (gain Q) (H Q v)) (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun v hv i=>?_) (fun v hv=>rfl)
    (positive Q) (ν:=1/Q.P^16) (K:=1) (M:=20*Real.log Q.P) (B:=Q.P) rate.2.2.1 sp rate.2.1 zero_le_one ?_
    (SeparableLogisticPeriodicBank.bounded Q) ?_ ?_ (cold Q) ?_ ?_ ?_
  · rcases i with _|(_|j)
    · exact Nat.zero_lt_one
    · exact_mod_cast (show (0:ℝ)<Q.k by linarith only [Q.kp])
    · exact mp j
  · unfold gain
    rw [←hB];field_simp
  · rcases i with _|i <;>rfl
  · intro i
    exact ⟨gn i,(Finset.single_le_sum (s:=Finset.univ) (fun i _=>gn i) (Finset.mem_univ i)).trans (gs.le.trans hp)⟩
  · intro v w _ _ i j
    exact (delta_bound Q v w i j).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  · intro v w _ _ t i
    have z:=SeparableLogisticPeriodicContinuity.variation (gain Q) (H Q v) (H Q w) (fun s=>active (S.row s)) S.a
      (show 0≤5*Q.P*σ Q*‖v-w‖ by positivity) (delta_bound Q v w) gn (gs.le.trans hp) S.nonneg Q.mass t i
    have v0:0≤σ Q:=sp.le
    have num:=rate.2.2.2.2.2.2
    apply z.trans
    change 10*Q.P^2*σ Q≤1 at num
    nlinarith only [mul_le_mul_of_nonneg_right num (norm_nonneg (v-w)),mul_nonneg (mul_nonneg (sq_nonneg Q.P) v0) (norm_nonneg (v-w))]
  · intro v _ t
    rw [read];change base (bias S (logits Q) (σ Q) v) S.a S.row (G S (original Q) (σ Q) v) t (S.row t)=_
    rw [base_mix,intended,show base (logits Q) S.a S.row (original Q) t (S.row t)=Q.odds t from Q.hot t]
  · have dim:=mul_le_mul Q.time Q.labels (by positivity) pp.le
    have rate':=rate.2.2.2.1
    change 2*(1/Q.P^16)*Q.P^2≤σ Q/4 at rate'
    change (1/Q.P^16)*((T:ℝ)*(Fintype.card (Key (A ι κ r)):ℝ))*(1+1)≤σ Q/4
    nlinarith only [rate',mul_le_mul_of_nonneg_left dim (show 0≤1/Q.P^16 by positivity)]
  · linarith only [rate.2.2.2.2.1,
      show Q.P*Real.exp (-(20*Real.log Q.P))*(1+1)=2*Q.P*Real.exp (-(20*Real.log Q.P)) by ring]

end LongTails.Proofs.SeparableLogisticPeriodicHard
