import LongTails.Proofs.TimedLocalEvents

open MeasureTheory DistributedTemplate LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open LongTails.Proofs.DistributedExecution

namespace LongTails.Proofs.TimedLocal.Scenario

noncomputable section

variable {p : Params} (S : Scenario p)

lemma notice {c : S.Config} (h : S.ValidRun c) (v : Node p) (e : Notice p)
    (o : OracleState S.O) (he : event S.O S.A c c.time = some ((v,e),o)) :
    S.allowed v c.time (c.wakeTime v) (c.oracle.computation v) (c.oracle.communication v)
      e (o.computation v) (o.communication v) ∧
    ∀ i, i ≠ v → o.computation i = c.oracle.computation i ∧
      o.communication i = c.oracle.communication i := by
  cases e with
  | wake =>
    obtain ⟨rfl,ht⟩ := wake_event _ _ _ _ _ _ he
    exact ⟨⟨ht,rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩
  | computed y =>
    obtain ⟨s,hs,rfl⟩ := computed_event _ _ _ _ _ _ _ he
    simp only [allowed,Function.update_self]
    exact ⟨⟨hs,True.intro⟩,fun i hi => ⟨Function.update_of_ne hi _ _,True.intro⟩⟩
  | received b =>
    obtain ⟨l,hl,rfl⟩ := received_event _ _ _ _ _ _ _ he
    change (communication p).answer c.oracle.communication c.time = some ((v,b),l) at hl
    unfold communication at hl
    dsimp only at hl
    split at hl
    · rename_i hh
      have hr := Classical.choose_spec hh
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Option.some.inj hl
      simp only [allowed]
      exact ⟨⟨hr.1 _,S.box h _ _ hr.1,rfl,Function.update_self _ _ _⟩,fun i hi => ⟨True.intro,Function.update_of_ne hi _ _⟩⟩
    · contradiction

lemma update_views {c c' : S.Config} (h : S.ValidRun c) (v : Node p) (e : Notice p)
    (o : OracleState S.O) (he : event S.O S.A c c.time = some ((v,e),o))
    (hs : step S.O S.A c = some c') :
    c'.time = c.time ∧ c'.deadline = c.deadline ∧
    S.view c' v = S.act v c.time (o.computation v) (o.communication v)
      (S.reply v c.time (c.workers v) e) ∧
    ∀ i, i ≠ v → S.view c' i = S.view c i := by
  have hh := (S.notice h v e o he).2
  unfold step at hs
  rw [ite_eq_right (not_lt.mpr h.before),he] at hs
  unfold reply
  cases hr : S.A.query v (S.A.update v (c.workers v) (S.A.clock c.time) e) (S.A.clock c.time) with
  | mk a w =>
    simp only [hr] at hs
    cases a with
    | compute j =>
      simp only [Option.some.injEq] at hs
      subst c'
      refine ⟨rfl,rfl,?_,?_⟩
      · simp [view,act]
      · intro i hi
        simp [view,Function.update_of_ne hi,(hh i hi).1,(hh i hi).2]
    | communicate q =>
      obtain ⟨i,b⟩ := q
      simp only [Option.some.injEq] at hs
      subst c'
      refine ⟨rfl,rfl,?_,?_⟩
      · simp [view,act,O,system,communication,frame]
        split <;> simp
      · intro j hj
        obtain ⟨ha,hb⟩ := hh j hj
        simp only [view,Function.update_of_ne hj,ha]
        simp only [O,system,communication] at hb ⊢
        split <;> simp [Function.update_of_ne hj,hb]
    | advance j =>
      simp only [Option.some.injEq] at hs
      subst c'
      refine ⟨rfl,rfl,?_,?_⟩
      · simp [view,act]
        rfl
      · intro i hi
        simp [view,Function.update_of_ne hi,(hh i hi).1,(hh i hi).2]

def total (c : S.Config) := ∑ v, S.left (S.view c v).w (S.view c v).wake

lemma event_progress {c c' : S.Config} (h : S.ValidRun c) (v : Node p) (e : Notice p)
    (o : OracleState S.O) (he : event S.O S.A c c.time = some ((v,e),o))
    (hs : step S.O S.A c = some c') :
    S.ValidRun c' ∧ S.total c' < S.total c := by
  obtain ⟨ht,hd,hv,hn⟩ := S.update_views h v e o he hs
  have hr := S.react v c.time (c.wakeTime v) (c.workers v) (c.oracle.computation v)
    (o.computation v) (c.oracle.communication v) (o.communication v) e
    (h.before.trans h.limit) (h.live v) (S.notice h v e o he).1
  rw [← hv] at hr
  constructor
  · refine ⟨ht.trans_le (h.before.trans hd.symm.le), hd.trans_le h.limit, ?_, ?_⟩
    · intro i
      change S.Live i c'.time (S.view c' i).w (S.view c' i).s (S.view c' i).l
      rw [ht]
      by_cases hi : i = v
      · subst i
        exact hr.1
      · rw [hn i hi]
        exact h.live i
    · intro i
      change (S.view c' i).w = _ → (S.view c' i).wake = 0
      by_cases hi : i = v
      · subst i
        exact fun h' => (hr.2.1 h').elim
      · rw [hn i hi]
        exact h.wake i
  · apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i = v
      · subst i
        exact hr.2.2.le
      · rw [hn i hi]
    · exact ⟨v,Finset.mem_univ _,hr.2.2⟩

def rank (c : S.Config) : ℕ :=
  2*S.total c + if c.time < c.deadline ∧ event S.O S.A c c.time = none then 1 else 0

lemma progress (c c' : S.Config) (h : S.ValidRun c) (hs : step S.O S.A c = some c') :
    S.ValidRun c' ∧ S.rank c' < S.rank c := by
  cases he : event S.O S.A c c.time with
  | some evt =>
    obtain ⟨⟨v,e⟩,o⟩ := evt
    obtain ⟨h',hlt⟩ := S.event_progress h v e o he hs
    refine ⟨h',?_⟩
    unfold rank
    split_ifs <;> omega
  | none =>
    have hne : c.time ≠ c.deadline := by
      intro hh
      rw [(step_terminal_iff _ _ _ h.before).mpr ⟨hh,he⟩] at hs
      contradiction
    simp only [step,ite_eq_right (not_lt.mpr h.before),he,ite_eq_right hne,Option.some.injEq] at hs
    subst c'
    have ht := nextTime_spec _ _ _ (S.next_exists c h.before)
    have h' := S.jump h ht.1.2.1 (fun t hl hu => S.silent (by
      cases hh : event S.O S.A c t with
      | none => rfl
      | some x =>
        exact (not_lt_of_ge (ht.2 ⟨hl,hu.le.trans ht.1.2.1,Or.inr (by simp [hh])⟩) hu).elim))
    refine ⟨h',?_⟩
    let t := nextTime (event S.O S.A c) c.time c.deadline
    have hh : ¬(t < c.deadline ∧ event S.O S.A { c with time := t } t = none) := by
      rintro ⟨hlt,hq⟩
      have hh := ht.1.2.2.resolve_left hlt.ne
      change (event S.O S.A { c with time := t } t).isSome at hh
      simp [hq] at hh
    unfold rank
    rw [ite_eq_right hh,ite_eq_left (show c.time < c.deadline ∧ event S.O S.A c c.time = none from
      ⟨lt_of_le_of_ne h.before hne,he⟩)]
    exact Nat.lt_succ_self _

lemma init_run {T : Time} (h : T ≤ S.a.limit) (x : Unit) :
    S.ValidRun (initial S.O S.A T (x,S.ξ)) :=
  ⟨zero_le,h,fun _ => Live.initial rfl,fun _ _ => rfl⟩

lemma finite (x : Unit) : FiniteEvents S.O S.A S.a.limit (x,S.ξ) := by
  intro T ht
  exact termination_of_rank _ _ S.ValidRun S.rank S.progress _ (S.init_run ht x)

lemma executed (x : Unit) :
    execute S.O S.A S.a.limit x S.ξ = (S.state S.a.stages 0).1.1 := by
  obtain ⟨k,hk⟩ := S.finite x S.a.limit le_rfl
  have hu (j : ℕ) (c : S.Config) (hc : S.ValidRun c) : S.ValidRun (run S.O S.A j c) := by
    induction j generalizing c with
    | zero => exact hc
    | succ j ih =>
      rw [run]
      cases he : step S.O S.A c with
      | none => exact hc
      | some c' => exact ih c' (S.progress _ _ hc he).1
  have h := S.final_data (hu k _ (S.init_run le_rfl x)) (run_deadline _ _ _ _) hk 0
  rw [execute_eq_terminal S.O S.A S.a.limit (x,S.ξ) k hk]
  change S.A.output ((run S.O S.A k _).workers 0) = _
  rw [h]
  rfl

end

end LongTails.Proofs.TimedLocal.Scenario
