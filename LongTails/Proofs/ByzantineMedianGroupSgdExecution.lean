import LongTails.Algorithms.ByzantineMedianGroupSgd
import LongTails.Proofs.DistributedExecution

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.types false

namespace LongTails.Proofs.ByzantineMedianGroupSgdExecution

open MeasureTheory
open DistributedTemplate
open LongTails.Setups.ByzantineDistributedConvex
open LongTails.Algorithms.ByzantineMedianGroupSgd

variable {p : Params}

structure RoundData (cfg : Config p) (g : Fin p.n → Point p → p.Ω → Point p)
    (samples : Samples p) (selected : Fin cfg.iterations) (s : State p) : Prop where
  point : s.point = trajectory p cfg g samples s.iteration
  index : s.outputIndex = selected.val
  selected_point : s.selected =
    if selected.val ≤ s.iteration then trajectory p cfg g samples selected.val else p.x0

lemma initial_round_data (cfg : Config p) (g : Fin p.n → Point p → p.Ω → Point p)
    (samples : Samples p) (selected : Fin cfg.iterations) (v : Fin 1) :
    RoundData cfg g samples selected ((algorithm p cfg).initial v selected) := by
  refine ⟨rfl, rfl, ?_⟩
  by_cases h : selected.val = 0
  · simp [algorithm, h, trajectory]
  · simp only [algorithm, Nat.le_zero, ite_eq_right h]

lemma advanceStep_round_data (cfg : Config p) (g : Fin p.n → Point p → p.Ω → Point p)
    (samples : Samples p) (selected : Fin cfg.iterations) (s : State p)
    (values : RoundReply p)
    (hd : RoundData cfg g samples selected s)
    (hvalues : ∀ q, values q = roundMeans p g s.point (samples s.iteration) q) :
    RoundData cfg g samples selected (advanceStep p cfg s values) := by
  refine ⟨?_, hd.index, ?_⟩
  · change proj p (s.point - cfg.η • estimate p values) =
      trajectory p cfg g samples (s.iteration + 1)
    rw [hd.point]
    have he : estimate p values =
        estimate p (roundMeans p g (trajectory p cfg g samples s.iteration)
          (samples s.iteration)) := by
      congr 1
      funext q
      rw [hvalues q, hd.point]
    rw [he]
    rfl
  · have hpoint : proj p (s.point - cfg.η • estimate p values) =
        trajectory p cfg g samples (s.iteration + 1) := by
      rw [hd.point]
      have he : estimate p values =
          estimate p (roundMeans p g (trajectory p cfg g samples s.iteration)
            (samples s.iteration)) := by
        congr 1
        funext q
        rw [hvalues q, hd.point]
      rw [he]
      rfl
    simp only [advanceStep, hpoint, hd.index, hd.selected_point]
    by_cases he : s.iteration + 1 = selected.val
    · simp [he]
    · have hle : selected.val ≤ s.iteration + 1 ↔ selected.val ≤ s.iteration := by omega
      simp [he, hle]

lemma RoundData.update_wakeAt {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {samples : Samples p}
    {selected : Fin cfg.iterations} {s : State p}
    (hd : RoundData cfg g samples selected s) (t : Time) :
    RoundData cfg g samples selected { s with wakeAt := t } :=
  ⟨hd.point, hd.index, hd.selected_point⟩

noncomputable def O (p : Params) (g : Fin p.n → Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) := system p g P

noncomputable def A (p : Params) (cfg : Config p) := algorithm p cfg

lemma computation_pending_none_submit (p : Params)
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (s : ComputationState p) (time : Time) (query : RoundQuery p)
    (h : s.pending = none) :
    ((system p g P).computation.submit 0 s time query).pending =
      some (time + roundTime p, query) := by
  simp [system, computation, h]

lemma computation_pending_some_submit (p : Params)
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (s : ComputationState p) (time : Time) (query : RoundQuery p)
    (finish : Time) (old : RoundQuery p)
    (h : s.pending = some (finish, old)) :
    ((system p g P).computation.submit 0 s time query).pending = some (finish, old) := by
  simp [system, computation, h]

lemma computation_answer_some {p : Params}
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (s : ComputationState p) (time : Time) :
    ((system p g P).computation.answer 0 s time).isSome ↔
      ∃ finish query, s.pending = some (finish, query) ∧ finish ≤ time := by
  cases h : s.pending with
  | none => simp [system, computation, h]
  | some entry =>
      rcases entry with ⟨finish, query⟩
      by_cases ht : finish ≤ time <;> simp [system, computation, h, ht]

noncomputable def ackState (p : Params) (s : ComputationState p) : ComputationState p :=
  { s with pending := none, used := s.used + 1 }

noncomputable def ackOracle {p : Params} {g : Fin p.n → Point p → p.Ω → Point p}
    {P : ProbabilityMeasure (Samples p)} {cfg : Config p}
    (c : ExecutionState (system p g P) (algorithm p cfg)) : OracleState (system p g P) :=
  { c.oracle with computation := Function.update c.oracle.computation 0 (ackState p (c.oracle.computation 0)) }

def ComputedData (p : Params) (g : Fin p.n → Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) (cfg : Config p)
    (c : ExecutionState (system p g P) (algorithm p cfg)) (time : Time)
    (values : RoundReply p) (next : OracleState (system p g P)) : Prop :=
  ∃ finish query, (c.oracle.computation 0).pending = some (finish, query) ∧ finish ≤ time ∧
    values = roundMeans p g query.point ((c.oracle.computation 0).seed query.round) ∧
    next = ackOracle c

lemma computed_event_data {p : Params}
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (cfg : Config p) (c : ExecutionState (system p g P) (algorithm p cfg))
    (time : Time) (values : RoundReply p) (next : OracleState (system p g P))
    (he : event (system p g P) (algorithm p cfg) c time =
      some ((0, .computed values), next)) :
    ComputedData p g P cfg c time values next := by
  have ho : (system p g P).answer c.oracle time = some ((0, .computed values), next) := by
    rcases DistributedExecution.event_cases (system p g P) (algorithm p cfg) c time 0
      (.computed values) next he with h | ⟨h, _⟩
    · exact h
    · cases h
  rcases DistributedExecution.oracle_answer_cases (system p g P) c.oracle next time 0
    (.computed values) ho with h | h
  · obtain ⟨reply, state, hn, ha, hnxt⟩ := h
    cases hn
    unfold system computation at ha
    dsimp only at ha
    cases hp : (c.oracle.computation 0).pending with
    | none => simp [hp] at ha
    | some entry =>
        rcases entry with ⟨finish, query⟩
        by_cases ht : finish ≤ time
        · simp only [hp] at ha
          rw [ite_eq_left ht] at ha
          simp only [Option.some.injEq] at ha
          have hval : roundMeans p g query.point ((c.oracle.computation 0).seed query.round) =
              values := by simpa using congrArg Prod.fst ha
          have hstate : state = ackState p (c.oracle.computation 0) := by
            simpa [ackState] using (congrArg Prod.snd ha).symm
          refine ⟨finish, query, hp, ht, ?_, ?_⟩
          · exact hval.symm
          · rw [hnxt, hstate]
            rfl
        · simp [hp, ht] at ha
  · obtain ⟨reply, state, hn, _⟩ := h
    cases hn
lemma wake_event_data {p : Params}
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (cfg : Config p) (c : ExecutionState (system p g P) (algorithm p cfg))
    (time : Time) (next : OracleState (system p g P))
    (he : event (system p g P) (algorithm p cfg) c time = some ((0, .wake), next)) :
    next = c.oracle ∧ c.wakeTime 0 ≤ time :=
  DistributedExecution.wake_event (system p g P) (algorithm p cfg) c time 0 next he

lemma event_ready_iff {p : Params}
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (cfg : Config p) (c : ExecutionState (system p g P) (algorithm p cfg)) (time : Time) :
    (event (system p g P) (algorithm p cfg) c time).isSome ↔
      (∃ finish query, (c.oracle.computation 0).pending = some (finish, query) ∧ finish ≤ time) ∨
        c.wakeTime 0 ≤ time := by
  rw [DistributedExecution.event_ready, DistributedExecution.oracle_ready]
  simp only [Fin.exists_fin_one]
  rw [computation_answer_some]
  simp [system, communication]

lemma nextTime_exists {p : Params}
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (cfg : Config p) (c : ExecutionState (system p g P) (algorithm p cfg))
    (hc : c.time ≤ c.deadline) :
    ∃ t, IsLeast {t | c.time ≤ t ∧ t ≤ c.deadline ∧
      (t = c.deadline ∨ (event (system p g P) (algorithm p cfg) c t).isSome)} t := by
  classical
  let times : Finset Time :=
    ((c.oracle.computation 0).pending.map Prod.fst).toFinset ∪ {c.wakeTime 0}
  apply DistributedExecution.nextTime_exists_of_thresholds (event (system p g P) (algorithm p cfg) c)
    times c.time c.deadline hc
  intro t
  rw [event_ready_iff]
  constructor
  · rintro (⟨finish, query, hp, ht⟩ | hw)
    · refine ⟨finish, ?_, ht⟩
      dsimp only [times]
      apply Finset.mem_union_left
      cases h : (c.oracle.computation 0).pending with
      | none => simp [h] at hp
      | some entry =>
          rcases entry with ⟨f, q⟩
          have hfq : (f, q) = (finish, query) := by
            rw [h] at hp
            exact Option.some.inj hp
          cases hfq
          simp [h]
    · exact ⟨c.wakeTime 0, Finset.mem_union_right _ (Finset.mem_singleton_self _), hw⟩
  · rintro ⟨finish, hfinish, ht⟩
    dsimp only [times] at hfinish
    rcases Finset.mem_union.mp hfinish with hfinish | hfinish
    · left
      rw [Option.mem_toFinset] at hfinish
      cases h : (c.oracle.computation 0).pending with
      | none =>
          rw [h] at hfinish
          exact (Option.not_mem_none finish hfinish).elim
      | some entry =>
          rcases entry with ⟨f, q⟩
          rw [h] at hfinish
          simp only [Option.map_some, Option.mem_some_iff] at hfinish
          subst hfinish
          exact ⟨f, q, rfl, ht⟩
    · have hw : finish = c.wakeTime 0 := Finset.mem_singleton.mp hfinish
      exact Or.inr (hw ▸ ht)


structure Consistent {p : Params} (cfg : Config p)
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (samples : Samples p) (selected : Fin cfg.iterations)
    (c : ExecutionState (system p g P) (algorithm p cfg)) : Prop where
  data : RoundData cfg g samples selected (c.workers 0)
  iter_le : (c.workers 0).iteration ≤ cfg.iterations
  seed : (c.oracle.computation 0).seed = samples
  pending_query : ∀ finish query, (c.oracle.computation 0).pending = some (finish, query) →
    query.point = (c.workers 0).point ∧ query.round = (c.workers 0).iteration
  pending_iff : (c.oracle.computation 0).pending.isSome = (c.workers 0).pending
  pending_iter : (c.workers 0).pending = true →
    (c.workers 0).iteration < cfg.iterations

lemma initial_consistent (cfg : Config p) (g : Fin p.n → Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) (samples : Samples p)
    (selected : Fin cfg.iterations) (T : Time) :
    Consistent cfg g P samples selected
      (initial (system p g P) (algorithm p cfg) T (selected, samples)) := by
  refine ⟨initial_round_data cfg g samples selected 0, Nat.zero_le _, rfl, ?_, ?_, ?_⟩
  · intro finish query h
    simp [initial, system, computation, Oracle.initial] at h
  · simp [initial, system, computation, Oracle.initial, algorithm]
  · simp [initial, algorithm]

lemma update_wake (cfg : Config p) (s : State p) (clock : ClockReading) :
    (algorithm p cfg).update 0 s clock .wake = s := rfl

lemma update_computed (cfg : Config p) (s : State p) (clock : ClockReading)
    (values : RoundReply p) :
    (algorithm p cfg).update 0 s clock (.computed values) = advanceStep p cfg s values := rfl

lemma query_pending (cfg : Config p) (s : State p) (clock : ClockReading)
    (h : s.pending = true) :
    (algorithm p cfg).query 0 s clock =
      (.advance 0, { s with wakeAt := timeBudget p cfg + 1 }) := by
  simp [algorithm, h]

lemma query_submit (cfg : Config p) (s : State p) (clock : ClockReading)
    (h : s.pending = false) (hk : s.iteration < cfg.iterations) :
    (algorithm p cfg).query 0 s clock =
      (.compute ⟨s.point, s.iteration⟩,
        { s with pending := true, wakeAt := timeBudget p cfg + 1 }) := by
  simp [algorithm, h, hk]

lemma query_idle (cfg : Config p) (s : State p) (clock : ClockReading)
    (h : s.pending = false) (hk : ¬ s.iteration < cfg.iterations) :
    (algorithm p cfg).query 0 s clock =
      (.advance 0, { s with wakeAt := timeBudget p cfg + 1 }) := by
  simp [algorithm, h, hk]


structure Core {p : Params} (cfg : Config p)
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (samples : Samples p) (selected : Fin cfg.iterations)
    (s : State p) (o : OracleState (system p g P)) : Prop where
  data : RoundData cfg g samples selected s
  iter_le : s.iteration ≤ cfg.iterations
  seed : (o.computation 0).seed = samples
  pending_query : ∀ finish query, (o.computation 0).pending = some (finish, query) →
    query.point = s.point ∧ query.round = s.iteration
  pending_iff : (o.computation 0).pending.isSome = s.pending
  pending_iter : s.pending = true → s.iteration < cfg.iterations

lemma consistent_core {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {c : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : Consistent cfg g P samples selected c) :
    Core cfg g P samples selected (c.workers 0) c.oracle :=
  ⟨hc.data, hc.iter_le, hc.seed, hc.pending_query, hc.pending_iff, hc.pending_iter⟩

lemma core_advance {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {s : State p} {o : OracleState (system p g P)} (hc : Core cfg g P samples selected s o)
    {s' : State p} {target : ClockReading}
    (h : (algorithm p cfg).query 0 s 0 = (.advance target, s')) :
    Core cfg g P samples selected s' o := by
  by_cases hp : s.pending
  · rw [query_pending cfg s 0 hp] at h
    cases h
    exact ⟨hc.data.update_wakeAt _, hc.iter_le, hc.seed, hc.pending_query, hc.pending_iff, hc.pending_iter⟩
  · have hp' : s.pending = false := by simpa using hp
    by_cases hk : s.iteration < cfg.iterations
    · rw [query_submit cfg s 0 hp' hk] at h
      cases h
    · rw [query_idle cfg s 0 hp' hk] at h
      cases h
      exact ⟨hc.data.update_wakeAt _, hc.iter_le, hc.seed, hc.pending_query, hc.pending_iff, hc.pending_iter⟩
noncomputable def submitState {p : Params} {g : Fin p.n → Point p → p.Ω → Point p}
    {P : ProbabilityMeasure (Samples p)} (o : OracleState (system p g P))
    (time : Time) (query : RoundQuery p) : OracleState (system p g P) :=
  { o with computation := Function.update o.computation 0 ((system p g P).computation.submit 0 (o.computation 0) time query) }

lemma core_submit {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {s : State p} {o : OracleState (system p g P)} (hc : Core cfg g P samples selected s o)
    {s' : State p} {query : RoundQuery p} (time : Time)
    (h : (algorithm p cfg).query 0 s 0 = (.compute query, s')) :
    Core cfg g P samples selected s'
      (submitState o time query) := by
  have hp : s.pending = false := by
    by_contra htrue
    have ht : s.pending = true := by simpa using htrue
    rw [query_pending cfg s 0 ht] at h
    cases h
  have hk : s.iteration < cfg.iterations := by
    by_contra hk
    rw [query_idle cfg s 0 hp hk] at h
    cases h
  rw [query_submit cfg s 0 hp hk] at h
  cases h
  have hpend : (o.computation 0).pending = none := by
    have := hc.pending_iff
    simpa [hp] using this
  have hseed : ((system p g P).computation.submit 0 (o.computation 0) time
      ⟨s.point, s.iteration⟩).seed = samples := by
    simp [system, computation, hpend, hc.seed]
  refine ⟨⟨hc.data.point, hc.data.index, hc.data.selected_point⟩, ?_, hseed, ?_, ?_, ?_⟩
  · simpa using hc.iter_le
  · intro finish q hpq
    dsimp only [submitState] at hpq
    rw [Function.update_self] at hpq
    rw [computation_pending_none_submit p g P (o.computation 0) time _ hpend] at hpq
    cases Option.some.inj hpq
    exact ⟨rfl, rfl⟩
  · dsimp only [submitState]
    rw [Function.update_self]
    rw [computation_pending_none_submit p g P (o.computation 0) time _ hpend]
    rfl
  · intro _
    simpa using hk

lemma answer_seed {p : Params} {g : Fin p.n → Point p → p.Ω → Point p}
    {P : ProbabilityMeasure (Samples p)} {s : ComputationState p} {time : Time}
    {reply : RoundReply p} {state : ComputationState p}
    (h : ((system p g P).computation.answer 0 s time = some (reply, state))) :
    state.seed = s.seed := by
  unfold system computation at h
  dsimp only at h
  cases hp : s.pending with
  | none => simp [hp] at h
  | some entry =>
      rcases entry with ⟨finish, query⟩
      by_cases ht : finish ≤ time
      · simp only [hp] at h
        rw [ite_eq_left ht] at h
        simp only [Option.some.injEq] at h
        have hs : state = ackState p s := by
          simpa [ackState] using (congrArg Prod.snd h).symm
        rw [hs]
        rfl
      · simp [hp, ht] at h

lemma query_not_communicate (cfg : Config p) (s : State p) (clock : ClockReading)
    (query : Fin 1 × List Bool) (state : State p) :
    (algorithm p cfg).query 0 s clock ≠ (.communicate query, state) := by
  simp only [algorithm]
  split_ifs <;> simp

noncomputable def commState {p : Params} {g : Fin p.n → Point p → p.Ω → Point p}
    {P : ProbabilityMeasure (Samples p)} (o : OracleState (system p g P))
    (time : Time) (target : Fin 1) (bits : List Bool) : OracleState (system p g P) :=
  { o with communication := ((system p g P).communication.submit o.communication time 0 (target, bits ++ List.replicate clockBits false)) }

lemma step_oracle_compute {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : c.time ≤ c.deadline)
    {notification : Event (ComputeReply p) (CommReply p)}
    {oracle : OracleState (system p g P)} {query : ComputeQuery p} {state : State p}
    (he : event (system p g P) (algorithm p cfg) c c.time = some ((0, notification), oracle))
    (hq : (algorithm p cfg).query 0
      ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) notification)
      ((algorithm p cfg).clock c.time) = (.compute query, state))
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    next.oracle = submitState oracle c.time query := by
  unfold step at hstep
  simp only [ite_eq_right (not_lt.mpr hc), he, hq] at hstep
  cases hstep
  rfl

lemma step_oracle_advance {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : c.time ≤ c.deadline)
    {notification : Event (ComputeReply p) (CommReply p)}
    {oracle : OracleState (system p g P)} {target : ClockReading} {state : State p}
    (he : event (system p g P) (algorithm p cfg) c c.time = some ((0, notification), oracle))
    (hq : (algorithm p cfg).query 0
      ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) notification)
      ((algorithm p cfg).clock c.time) = (.advance target, state))
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    next.oracle = oracle := by
  unfold step at hstep
  simp only [ite_eq_right (not_lt.mpr hc), he, hq] at hstep
  cases hstep
  rfl
lemma step_consistent {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : Consistent cfg g P samples selected c)
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    Consistent cfg g P samples selected next := by
  classical
  have hcore := consistent_core hc
  have hctime : c.time ≤ c.deadline := by
    by_contra h
    have hlt : c.deadline < c.time := lt_of_not_ge h
    simp [step, hlt] at hstep
  unfold step at hstep
  rw [ite_eq_right (not_lt.mpr hctime)] at hstep
  cases he : event (system p g P) (algorithm p cfg) c c.time with
  | none =>
      by_cases ht : c.time = c.deadline
      · rw [ht] at he
        rw [ht] at hstep
        simp [step, he] at hstep
      · simp only [he, ite_eq_right ht, Option.some.injEq] at hstep
        subst next
        exact ⟨hc.data, hc.iter_le, hc.seed, hc.pending_query, hc.pending_iff, hc.pending_iter⟩
  | some result =>
      rcases result with ⟨⟨v, notification⟩, oracle⟩
      have hv : v = 0 := Fin.eq_zero v
      subst v
      cases notification with
      | wake =>
          have hw := wake_event_data g P cfg c c.time oracle he
          obtain ⟨ho, _⟩ := hw
          subst oracle
          have hupd : (algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) .wake =
              c.workers 0 := update_wake cfg (c.workers 0) ((algorithm p cfg).clock c.time)
          by_cases hp : (c.workers 0).pending
          · have hq0 := query_pending cfg (c.workers 0) ((algorithm p cfg).clock c.time) hp
            have hq : (algorithm p cfg).query 0
                ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) .wake)
                ((algorithm p cfg).clock c.time) = (.advance 0, { c.workers 0 with wakeAt := timeBudget p cfg + 1 }) := by
              simpa [hupd] using hq0
            simp only [he, hq] at hstep
            cases hstep
            have hcore' := core_advance hcore hq0
            refine ⟨hcore'.data, hcore'.iter_le, ?_, hcore'.pending_query, hcore'.pending_iff, hcore'.pending_iter⟩
            exact hcore'.seed
          · have hp' : (c.workers 0).pending = false := by simpa using hp
            by_cases hk : (c.workers 0).iteration < cfg.iterations
            · have hq0 := query_submit cfg (c.workers 0) ((algorithm p cfg).clock c.time) hp' hk
              have hq : (algorithm p cfg).query 0
                  ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) .wake)
                  ((algorithm p cfg).clock c.time) =
                  (.compute ⟨(c.workers 0).point, (c.workers 0).iteration⟩,
                    { (c.workers 0) with pending := true, wakeAt := timeBudget p cfg + 1 }) := by
                simpa [hupd] using hq0
              simp only [he, hq] at hstep
              cases hstep
              have hcore' := core_submit hcore (time := c.time) hq0
              refine ⟨hcore'.data, hcore'.iter_le, ?_, hcore'.pending_query, hcore'.pending_iff, hcore'.pending_iter⟩
              exact hcore'.seed
            · have hq0 := query_idle cfg (c.workers 0) ((algorithm p cfg).clock c.time) hp' hk
              have hq : (algorithm p cfg).query 0
                  ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) .wake)
                  ((algorithm p cfg).clock c.time) = (.advance 0, { c.workers 0 with wakeAt := timeBudget p cfg + 1 }) := by
                simpa [hupd] using hq0
              simp only [he, hq] at hstep
              cases hstep
              have hcore' := core_advance hcore hq0
              refine ⟨hcore'.data, hcore'.iter_le, ?_, hcore'.pending_query, hcore'.pending_iff, hcore'.pending_iter⟩
              exact hcore'.seed
      | computed values =>
          have hcd := computed_event_data g P cfg c c.time values oracle he
          rcases hcd with ⟨finish, query, hpending, hfinish, hvalues, hnext⟩
          have hpq := hc.pending_query finish query hpending
          have hpbool : (c.workers 0).pending = true := by
            have := hc.pending_iff
            rw [hpending] at this
            simpa using this
          have hiter := hc.pending_iter hpbool
          have hvalues' : ∀ q, values q = roundMeans p g (c.workers 0).point
              (samples (c.workers 0).iteration) q := by
            intro q
            rw [hvalues, hc.seed]
            simp [hpq.1, hpq.2]
          have hdata := advanceStep_round_data cfg g samples selected (c.workers 0) values
            hc.data hvalues'
          have hseed : (oracle.computation 0).seed = samples := by
            rw [hnext]
            dsimp only [ackOracle, ackState]
            exact hc.seed
          have hcore' : Core cfg g P samples selected
              (advanceStep p cfg (c.workers 0) values) oracle := by
            refine ⟨hdata, ?_, hseed, ?_, ?_, ?_⟩
            · simpa [advanceStep] using Nat.succ_le_of_lt hiter
            · intro f q hq
              rw [hnext] at hq
              dsimp only [ackOracle, ackState] at hq
              simp at hq
            · rw [hnext]
              dsimp only [ackOracle, ackState]
              simp [advanceStep]
            · intro hp
              simp [advanceStep] at hp
          have hupd : (algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time)
              (.computed values) = advanceStep p cfg (c.workers 0) values := update_computed cfg (c.workers 0) _ values
          have hiter' : (advanceStep p cfg (c.workers 0) values).iteration =
              (c.workers 0).iteration + 1 := rfl
          by_cases hk' : (advanceStep p cfg (c.workers 0) values).iteration < cfg.iterations
          · have hq0 := query_submit cfg (advanceStep p cfg (c.workers 0) values) ((algorithm p cfg).clock c.time) (by simp [advanceStep]) hk'
            have hq : (algorithm p cfg).query 0
                ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) (.computed values))
                ((algorithm p cfg).clock c.time) =
                (.compute ⟨(advanceStep p cfg (c.workers 0) values).point, (advanceStep p cfg (c.workers 0) values).iteration⟩, { advanceStep p cfg (c.workers 0) values with pending := true, wakeAt := timeBudget p cfg + 1 }) := by
              simpa [hupd] using hq0
            simp only [he, hq] at hstep
            cases hstep
            have hcore'' := core_submit hcore' (time := c.time) hq0
            refine ⟨hcore''.data, hcore''.iter_le, ?_, hcore''.pending_query, hcore''.pending_iff, hcore''.pending_iter⟩
            exact hcore''.seed
          · have hq0 := query_idle cfg (advanceStep p cfg (c.workers 0) values) ((algorithm p cfg).clock c.time) (by simp [advanceStep]) hk'
            have hq : (algorithm p cfg).query 0
                ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) (.computed values))
                ((algorithm p cfg).clock c.time) =
                (.advance 0, { advanceStep p cfg (c.workers 0) values with wakeAt := timeBudget p cfg + 1 }) := by
              simpa [hupd] using hq0
            simp only [he, hq] at hstep
            cases hstep
            have hcore'' := core_advance hcore' hq0
            refine ⟨hcore''.data, hcore''.iter_le, ?_, hcore''.pending_query, hcore''.pending_iff, hcore''.pending_iter⟩
            exact hcore''.seed
      | received reply =>
          obtain ⟨state, ha, _⟩ := DistributedExecution.received_event
            (system p g P) (algorithm p cfg) c c.time 0 reply oracle he
          simp [system, communication] at ha

noncomputable def toState (cfg : Config p) (s : (algorithm p cfg).State) : State p := s

noncomputable def progress (cfg : Config p) (s : State p) : ℕ :=
  3 * s.iteration + if s.pending then 2 else if s.iteration < cfg.iterations then 0 else 1

lemma progress_le {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {s : State p} {o : OracleState (system p g P)}
    (hc : Core cfg g P samples selected s o) :
    progress cfg s ≤ 3 * (cfg.iterations : ℕ) + 1 := by
  unfold progress
  by_cases hp : s.pending
  · have hlt := hc.pending_iter hp
    have := hc.iter_le
    simp [hp]
    omega
  · have hp' : s.pending = false := by simpa using hp
    by_cases hk : s.iteration < cfg.iterations
    · have := hc.iter_le
      simp [hp', hk]
      omega
    · have hge : cfg.iterations ≤ s.iteration := le_of_not_gt hk
      have heq : s.iteration = cfg.iterations := le_antisymm hc.iter_le hge
      simp [hp', hk, heq]


@[nolint unusedArguments]
lemma step_progress_or_idle {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : Consistent cfg g P samples selected c)
    (hbudget : c.deadline ≤ timeBudget p cfg)
    {oracle : OracleState (system p g P)}
    (he : event (system p g P) (algorithm p cfg) c c.time = some ((0, Event.wake), oracle))
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    progress cfg (toState cfg (next.workers 0)) ≥ progress cfg (toState cfg (c.workers 0)) ∧
      (progress cfg (toState cfg (next.workers 0)) > progress cfg (toState cfg (c.workers 0)) ∨
        next.wakeTime 0 > c.deadline) := by
  classical
  have hctime : c.time ≤ c.deadline := by
    by_contra h
    have hlt : c.deadline < c.time := lt_of_not_ge h
    simp [step, hlt] at hstep
  unfold step at hstep
  rw [ite_eq_right (not_lt.mpr hctime)] at hstep
  have hupd : (algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) .wake =
      c.workers 0 := update_wake cfg (c.workers 0) ((algorithm p cfg).clock c.time)
  by_cases hp : (c.workers 0).pending
  · have hq0 := query_pending cfg (c.workers 0) ((algorithm p cfg).clock c.time) hp
    have hq : (algorithm p cfg).query 0
        ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) .wake)
        ((algorithm p cfg).clock c.time) =
        (.advance 0, { c.workers 0 with wakeAt := timeBudget p cfg + 1 }) := by
      simpa [hupd] using hq0
    simp only [he, hq] at hstep
    cases hstep
    refine ⟨le_of_eq ?_, Or.inr ?_⟩
    · rfl
    · change max c.time (timeBudget p cfg + 1) > c.deadline
      have htimeB : c.time ≤ timeBudget p cfg := hctime.trans hbudget
      have hmax : max c.time (timeBudget p cfg + 1) = timeBudget p cfg + 1 :=
        max_eq_right (le_of_lt (lt_of_le_of_lt htimeB (lt_add_of_pos_right _ zero_lt_one)))
      rw [hmax]
      exact lt_of_le_of_lt hbudget (lt_add_of_pos_right _ zero_lt_one)
  · have hp' : (c.workers 0).pending = false := by simpa using hp
    by_cases hk : (c.workers 0).iteration < cfg.iterations
    · have hq0 := query_submit cfg (c.workers 0) ((algorithm p cfg).clock c.time) hp' hk
      have hq : (algorithm p cfg).query 0
          ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) .wake)
          ((algorithm p cfg).clock c.time) =
          (.compute ⟨(c.workers 0).point, (c.workers 0).iteration⟩,
            { (c.workers 0) with pending := true, wakeAt := timeBudget p cfg + 1 }) := by
        simpa [hupd] using hq0
      simp only [he, hq] at hstep
      cases hstep
      have hgt : progress cfg (({ (c.workers 0) with pending := true, wakeAt := timeBudget p cfg + 1 } : State p)) >
          progress cfg (c.workers 0 : State p) := by
        simp [progress, hp', hk]
      exact ⟨le_of_lt hgt, Or.inl hgt⟩
    · have hq0 := query_idle cfg (c.workers 0) ((algorithm p cfg).clock c.time) hp' hk
      have hq : (algorithm p cfg).query 0
          ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) .wake)
          ((algorithm p cfg).clock c.time) =
          (.advance 0, { c.workers 0 with wakeAt := timeBudget p cfg + 1 }) := by
        simpa [hupd] using hq0
      simp only [he, hq] at hstep
      cases hstep
      refine ⟨le_of_eq ?_, Or.inr ?_⟩
      · rfl
      · change max c.time (timeBudget p cfg + 1) > c.deadline
        have htimeB : c.time ≤ timeBudget p cfg := hctime.trans hbudget
        have hmax : max c.time (timeBudget p cfg + 1) = timeBudget p cfg + 1 :=
          max_eq_right (le_of_lt (lt_of_le_of_lt htimeB (lt_add_of_pos_right _ zero_lt_one)))
        rw [hmax]
        exact lt_of_le_of_lt hbudget (lt_add_of_pos_right _ zero_lt_one)


@[nolint unusedArguments]
lemma step_progress_computed {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : Consistent cfg g P samples selected c)
    (hbudget : c.deadline ≤ timeBudget p cfg)
    (values : RoundReply p) (oracle : OracleState (system p g P))
    (he : event (system p g P) (algorithm p cfg) c c.time = some ((0, .computed values), oracle))
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    progress cfg (toState cfg (next.workers 0)) > progress cfg (toState cfg (c.workers 0)) := by
  classical
  have hctime : c.time ≤ c.deadline := by
    by_contra h
    have hlt : c.deadline < c.time := lt_of_not_ge h
    simp [step, hlt] at hstep
  unfold step at hstep
  rw [ite_eq_right (not_lt.mpr hctime)] at hstep
  have hcd := computed_event_data g P cfg c c.time values oracle he
  rcases hcd with ⟨finish, query, hpending, hfinish, hvalues, hnext⟩
  have hpbool : (c.workers 0).pending = true := by
    have := hc.pending_iff
    rw [hpending] at this
    simpa using this
  have hiter := hc.pending_iter hpbool
  have hupd : (algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time)
      (.computed values) = advanceStep p cfg (c.workers 0) values := update_computed cfg (c.workers 0) _ values
  by_cases hk' : (advanceStep p cfg (c.workers 0) values).iteration < cfg.iterations
  · have hq0 := query_submit cfg (advanceStep p cfg (c.workers 0) values)
      ((algorithm p cfg).clock c.time) (by simp [advanceStep]) hk'
    have hq : (algorithm p cfg).query 0
        ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) (.computed values))
        ((algorithm p cfg).clock c.time) =
        (.compute ⟨(advanceStep p cfg (c.workers 0) values).point, (advanceStep p cfg (c.workers 0) values).iteration⟩, { advanceStep p cfg (c.workers 0) values with pending := true, wakeAt := timeBudget p cfg + 1 }) := by
      simpa [hupd] using hq0
    simp only [he, hq] at hstep
    cases hstep
    have hgt : progress cfg (({ advanceStep p cfg (c.workers 0) values with pending := true, wakeAt := timeBudget p cfg + 1 } : State p)) >
        progress cfg (c.workers 0 : State p) := by
      simp [progress, advanceStep, hpbool]
    exact hgt
  · have hq0 := query_idle cfg (advanceStep p cfg (c.workers 0) values)
      ((algorithm p cfg).clock c.time) (by simp [advanceStep]) hk'
    have hq : (algorithm p cfg).query 0
        ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) (.computed values))
        ((algorithm p cfg).clock c.time) =
        (.advance 0, { advanceStep p cfg (c.workers 0) values with wakeAt := timeBudget p cfg + 1 }) := by
      simpa [hupd] using hq0
    simp only [he, hq] at hstep
    cases hstep
    have hstepiter : (advanceStep p cfg (c.workers 0) values).iteration =
        (c.workers 0).iteration + 1 := rfl
    have hnew : (advanceStep p cfg (c.workers 0) values).iteration = cfg.iterations := by
      rw [hstepiter]
      omega
    have hold : progress cfg (c.workers 0 : State p) = 3 * (c.workers 0).iteration + 2 := by
      dsimp [progress]
      split_ifs <;> omega
    have hnewp : progress cfg (({ advanceStep p cfg (c.workers 0) values with wakeAt := timeBudget p cfg + 1 } : State p)) =
        3 * (cfg.iterations : ℕ) + 1 := by
      dsimp [progress, advanceStep]
      split_ifs <;> omega
    have hgt : progress cfg (({ advanceStep p cfg (c.workers 0) values with wakeAt := timeBudget p cfg + 1 } : State p)) >
        progress cfg (c.workers 0 : State p) := by
      rw [hold, hnewp]
      omega
    exact hgt


lemma sub_lt_sub_of_le_of_lt {a b c : ℕ} (hbc : b ≤ c) (hab : a < b) :
    c - b < c - a := by
  omega

noncomputable def progressBound (cfg : Config p) : ℕ := 3 * (cfg.iterations : ℕ) + 1

noncomputable def stepRank (cfg : Config p) (T : Time) (s : State p) (wake : Time) : ℕ :=
  2 * (progressBound cfg - progress cfg s) + if wake ≤ T then 1 else 0

@[nolint unusedArguments]
lemma stepRank_lt_of_progress {cfg : Config p} {T : Time} {old next : State p}
    {oldWake newWake : Time}
    (hboundOld : progress cfg old ≤ progressBound cfg)
    (hboundNext : progress cfg next ≤ progressBound cfg)
    (hprogress : progress cfg next > progress cfg old) :
    stepRank cfg T next newWake < stepRank cfg T old oldWake := by
  have hsub : progressBound cfg - progress cfg next < progressBound cfg - progress cfg old :=
    sub_lt_sub_of_le_of_lt hboundNext hprogress
  have h2 : 2 * (progressBound cfg - progress cfg next) <
      2 * (progressBound cfg - progress cfg old) := by omega
  unfold stepRank
  split_ifs <;> omega

@[nolint unusedArguments]
lemma stepRank_lt_of_wake {cfg : Config p} {T : Time} {old next : State p}
    {oldWake newWake : Time}
    (hboundOld : progress cfg old ≤ progressBound cfg)
    (hboundNext : progress cfg next ≤ progressBound cfg)
    (hprogress : progress cfg next ≥ progress cfg old)
    (holdWake : oldWake ≤ T) (hnewWake : T < newWake) :
    stepRank cfg T next newWake < stepRank cfg T old oldWake := by
  by_cases hstrict : progress cfg next > progress cfg old
  · have hsub : progressBound cfg - progress cfg next < progressBound cfg - progress cfg old :=
      sub_lt_sub_of_le_of_lt hboundNext hstrict
    unfold stepRank
    split_ifs <;> omega
  · have heq : progress cfg next = progress cfg old := by
      exact le_antisymm (le_of_not_gt hstrict) hprogress
    unfold stepRank
    rw [heq]
    have hnew' : ¬ newWake ≤ T := not_le.mpr hnewWake
    simp [hnew', holdWake]

lemma rank_two_mul_lt {a b x y : ℕ} (h : a < b) (hx : x ≤ 1) : 2 * a + x < 2 * b + y := by
  omega

noncomputable def executionRank {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    (T : Time) (c : ExecutionState (system p g P) (algorithm p cfg)) : ℕ :=
  2 * stepRank cfg T (toState cfg (c.workers 0)) (c.wakeTime 0) +
    if c.time = T ∨ (event (system p g P) (algorithm p cfg) c c.time).isSome then 0 else 1

lemma event_rank_decrease {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : Consistent cfg g P samples selected c)
    (hbudget : c.deadline ≤ timeBudget p cfg)
    {oracle : OracleState (system p g P)}
    (he : event (system p g P) (algorithm p cfg) c c.time =
      some ((0, Event.wake), oracle))
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    2 * stepRank cfg c.deadline (toState cfg (next.workers 0)) (next.wakeTime 0) <
      2 * stepRank cfg c.deadline (toState cfg (c.workers 0)) (c.wakeTime 0) := by
  classical
  have hctime : c.time ≤ c.deadline := by
    by_contra h
    have hlt : c.deadline < c.time := lt_of_not_ge h
    simp [step, hlt] at hstep
  have hcoreOld := consistent_core hc
  have hboundOld := progress_le hcoreOld
  have hcNext := step_consistent hc hstep
  have hboundNext := progress_le (consistent_core hcNext)
  have hr := step_progress_or_idle hc hbudget he hstep
  by_cases hgt : progress cfg (toState cfg (next.workers 0)) >
      progress cfg (toState cfg (c.workers 0))
  · have h := stepRank_lt_of_progress (cfg := cfg) (T := c.deadline) (old := toState cfg (c.workers 0))
      (next := toState cfg (next.workers 0)) (oldWake := c.wakeTime 0) (newWake := next.wakeTime 0)
      hboundOld hboundNext hgt
    omega
  · have hge := hr.1
    have heq : progress cfg (toState cfg (next.workers 0)) = progress cfg (toState cfg (c.workers 0)) := by
      apply le_antisymm _ hge
      exact le_of_not_gt hgt
    have hw := (wake_event_data g P cfg c c.time oracle he).2
    have hidle : next.wakeTime 0 > c.deadline := by
      rcases hr.2 with h | h
      · exact absurd h hgt
      · exact h
    have h := stepRank_lt_of_wake (cfg := cfg) (T := c.deadline) (old := toState cfg (c.workers 0))
      (next := toState cfg (next.workers 0)) (oldWake := c.wakeTime 0) (newWake := next.wakeTime 0)
      hboundOld hboundNext (le_of_eq heq.symm) (hw.trans hctime) hidle
    omega

lemma computed_rank_decrease {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : Consistent cfg g P samples selected c)
    (hbudget : c.deadline ≤ timeBudget p cfg)
    (values : RoundReply p) (oracle : OracleState (system p g P))
    (he : event (system p g P) (algorithm p cfg) c c.time =
      some ((0, .computed values), oracle))
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    2 * stepRank cfg c.deadline (toState cfg (next.workers 0)) (next.wakeTime 0) <
      2 * stepRank cfg c.deadline (toState cfg (c.workers 0)) (c.wakeTime 0) := by
  classical
  have hcoreOld := consistent_core hc
  have hboundOld := progress_le hcoreOld
  have hboundNext := progress_le (consistent_core (step_consistent hc hstep))
  have hgt := step_progress_computed hc hbudget values oracle he hstep
  have h := stepRank_lt_of_progress (cfg := cfg) (T := c.deadline) (old := toState cfg (c.workers 0))
    (next := toState cfg (next.workers 0)) (oldWake := c.wakeTime 0) (newWake := next.wakeTime 0)
    hboundOld hboundNext hgt
  omega

lemma nextTime_some_or_deadline {p : Params}
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (cfg : Config p) (c : ExecutionState (system p g P) (algorithm p cfg))
    (hc : c.time ≤ c.deadline) :
    nextTime (event (system p g P) (algorithm p cfg) c) c.time c.deadline = c.deadline ∨
      (event (system p g P) (algorithm p cfg)
        { c with time := nextTime (event (system p g P) (algorithm p cfg) c) c.time c.deadline }
        (nextTime (event (system p g P) (algorithm p cfg) c) c.time c.deadline)).isSome := by
  have hex := nextTime_exists g P cfg c hc
  exact (DistributedExecution.nextTime_spec (event (system p g P) (algorithm p cfg) c)
    c.time c.deadline hex).1.2.2

lemma step_rank_decrease {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : Consistent cfg g P samples selected c)
    (hbudget : c.deadline ≤ timeBudget p cfg)
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    executionRank (cfg := cfg) (g := g) (P := P) c.deadline next <
      executionRank (cfg := cfg) (g := g) (P := P) c.deadline c := by
  classical
  cases he : event (system p g P) (algorithm p cfg) c c.time with
  | none =>
      have htime : c.time ≤ c.deadline := by
        by_contra h
        have hlt : c.deadline < c.time := lt_of_not_ge h
        simp [step, hlt] at hstep
      have hdone : c.time ≠ c.deadline := by
        intro h
        have hn := (DistributedExecution.step_terminal_iff (system p g P) (algorithm p cfg) c htime).mpr ⟨h, he⟩
        rw [hn] at hstep
        cases hstep
      unfold step at hstep
      rw [ite_eq_right (not_lt.mpr htime)] at hstep
      simp only [he, ite_eq_right hdone, Option.some.injEq] at hstep
      subst next
      have hready := nextTime_some_or_deadline g P cfg c htime
      simp only [executionRank, hready, he, Option.isSome_none, Bool.false_eq_true,
        or_false, hdone, ite_false, Nat.add_zero]
      exact Nat.lt_succ_self _
  | some result =>
      rcases result with ⟨⟨v, notification⟩, oracle⟩
      have hv : v = 0 := Fin.eq_zero v
      subst v
      cases notification with
      | wake =>
          have he0 : event (system p g P) (algorithm p cfg) c c.time = some ((0, .wake), oracle) := by
            simpa using he
          have hr := event_rank_decrease hc hbudget he0 hstep
          have hab : stepRank cfg c.deadline (toState cfg (next.workers 0)) (next.wakeTime 0) <
              stepRank cfg c.deadline (toState cfg (c.workers 0)) (c.wakeTime 0) := by
            exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp (by simpa [mul_comm] using hr)
          have hx : (if next.time = c.deadline ∨
              (event (system p g P) (algorithm p cfg) next next.time).isSome then 0 else 1) ≤ 1 := by
            split_ifs <;> omega
          simp only [executionRank]
          exact rank_two_mul_lt hab hx
      | computed values =>
          have he0 : event (system p g P) (algorithm p cfg) c c.time = some ((0, .computed values), oracle) := by
            simpa using he
          have hr := computed_rank_decrease hc hbudget values oracle he0 hstep
          have hab : stepRank cfg c.deadline (toState cfg (next.workers 0)) (next.wakeTime 0) <
              stepRank cfg c.deadline (toState cfg (c.workers 0)) (c.wakeTime 0) := by
            exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp (by simpa [mul_comm] using hr)
          have hx : (if next.time = c.deadline ∨
              (event (system p g P) (algorithm p cfg) next next.time).isSome then 0 else 1) ≤ 1 := by
            split_ifs <;> omega
          simp only [executionRank]
          exact rank_two_mul_lt hab hx
      | received reply =>
          obtain ⟨state, ha, _⟩ := DistributedExecution.received_event
            (system p g P) (algorithm p cfg) c c.time 0 reply oracle he
          simp [system, communication] at ha


example {a b c : ℕ} (hbc : b ≤ c) (hab : a < b) : c - b < c - a := by
  omega

lemma finiteEvents (cfg : Config p) (g : Fin p.n → Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) (selected : Fin cfg.iterations) (samples : Samples p) :
    FiniteEvents (system p g P) (algorithm p cfg) (timeBudget p cfg) (selected, samples) := by
  intro T hT
  apply DistributedExecution.termination_of_rank (system p g P) (algorithm p cfg)
    (fun c => Consistent cfg g P samples selected c ∧ c.time ≤ c.deadline ∧
      c.deadline ≤ timeBudget p cfg)
    (fun c => executionRank (cfg := cfg) (g := g) (P := P) c.deadline c)
  · intro c next hc hs
    refine ⟨⟨step_consistent hc.1 hs,
      DistributedExecution.step_time_le_deadline (system p g P) (algorithm p cfg) c next hc.2.1 hs,
      by simpa only [DistributedExecution.step_deadline (system p g P) (algorithm p cfg) c next hs]
        using hc.2.2⟩, ?_⟩
    rw [DistributedExecution.step_deadline (system p g P) (algorithm p cfg) c next hs]
    exact step_rank_decrease hc.1 hc.2.2 hs
  · exact ⟨initial_consistent cfg g P samples selected T, by exact zero_le, hT⟩


structure Timing {p : Params} (cfg : Config p)
    (g : Fin p.n → Point p → p.Ω → Point p) (P : ProbabilityMeasure (Samples p))
    (c : ExecutionState (system p g P) (algorithm p cfg)) : Prop where
  pending_finish : ∀ finish query, (c.oracle.computation 0).pending = some (finish, query) →
    finish = (((c.workers 0).iteration + 1 : ℕ) : Time) * roundTime p
  timely : ∀ finish query, (c.oracle.computation 0).pending = some (finish, query) →
    c.time ≤ finish
  idle_wake : (c.workers 0).pending = false →
    (c.workers 0).iteration = (cfg.iterations : ℕ) ∨ c.wakeTime 0 ≤ c.time
  idle_time : (c.workers 0).pending = false →
    (c.workers 0).iteration < (cfg.iterations : ℕ) →
    c.time = ((c.workers 0).iteration : Time) * roundTime p

lemma initial_timing (cfg : Config p) (g : Fin p.n → Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) (T : Time) (seed : (algorithm p cfg).Seed × Samples p) :
    Timing cfg g P (initial (system p g P) (algorithm p cfg) T seed) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro finish query h
    simp [initial, system, computation, Oracle.initial] at h
  · intro finish query h
    simp [initial, system, computation, Oracle.initial] at h
  · intro _
    exact Or.inr (by simp [initial])
  · intro _ _
    simp [initial]

lemma query_compute_inv {p : Params} {cfg : Config p} {s : State p} {clock : ClockReading}
    {query : RoundQuery p} {s' : State p}
    (h : (algorithm p cfg).query 0 s clock = (.compute query, s')) :
    s.pending = false ∧ s.iteration < (cfg.iterations : ℕ) ∧
      query = ⟨s.point, s.iteration⟩ ∧
      s' = { s with pending := true, wakeAt := timeBudget p cfg + 1 } := by
  by_cases hp : s.pending = true
  · rw [query_pending cfg s clock hp] at h
    cases h
  · have hp' : s.pending = false := by simpa using hp
    by_cases hk : s.iteration < (cfg.iterations : ℕ)
    · rw [query_submit cfg s clock hp' hk] at h
      cases h
      exact ⟨hp', hk, rfl, rfl⟩
    · rw [query_idle cfg s clock hp' hk] at h
      cases h

lemma query_advance_inv {p : Params} {cfg : Config p} {s : State p} {clock : ClockReading}
    {target : ClockReading} {s' : State p}
    (h : (algorithm p cfg).query 0 s clock = (.advance target, s')) :
    s'.pending = s.pending ∧ s'.iteration = s.iteration ∧ s'.point = s.point ∧
      (s.pending = true ∨ (cfg.iterations : ℕ) ≤ s.iteration) := by
  by_cases hp : s.pending = true
  · rw [query_pending cfg s clock hp] at h
    cases h
    exact ⟨rfl, rfl, rfl, Or.inl hp⟩
  · have hp' : s.pending = false := by simpa using hp
    by_cases hk : s.iteration < (cfg.iterations : ℕ)
    · rw [query_submit cfg s clock hp' hk] at h
      cases h
    · rw [query_idle cfg s clock hp' hk] at h
      cases h
      exact ⟨rfl, rfl, rfl, Or.inr (le_of_not_gt hk)⟩

lemma step_workers_zero {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    {notification : Event (ComputeReply p) (CommReply p)}
    {oracle : OracleState (system p g P)} {action : Action (ComputeQuery p) 1} {state : State p}
    (he : event (system p g P) (algorithm p cfg) c c.time = some ((0, notification), oracle))
    (hq : (algorithm p cfg).query 0
      ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) notification)
      ((algorithm p cfg).clock c.time) = (action, state))
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    next.workers 0 = state := by
  have hs := DistributedExecution.step_event_state (system p g P) (algorithm p cfg) c next 0
    notification oracle action state he hq hstep
  rw [hs.1]
  simp

lemma step_wake_zero {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    {notification : Event (ComputeReply p) (CommReply p)}
    {oracle : OracleState (system p g P)} {action : Action (ComputeQuery p) 1} {state : State p}
    (he : event (system p g P) (algorithm p cfg) c c.time = some ((0, notification), oracle))
    (hq : (algorithm p cfg).query 0
      ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) notification)
      ((algorithm p cfg).clock c.time) = (action, state))
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    next.wakeTime 0 = (match action with
      | .advance target => max c.time ((algorithm p cfg).timer target)
      | .compute query => c.time
      | .communicate query => c.time) := by
  have hs := DistributedExecution.step_event_state (system p g P) (algorithm p cfg) c next 0
    notification oracle action state he hq hstep
  rw [hs.2]
  cases action <;> simp [algorithm]

lemma step_time_event_some {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    {notification : Event (ComputeReply p) (CommReply p)}
    {oracle : OracleState (system p g P)}
    (hctime : c.time ≤ c.deadline)
    (he : event (system p g P) (algorithm p cfg) c c.time = some ((0, notification), oracle))
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    next.time = c.time := by
  unfold step at hstep
  rw [ite_eq_right (not_lt.mpr hctime)] at hstep
  rw [he] at hstep
  cases hq : (algorithm p cfg).query 0
      ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) notification)
      ((algorithm p cfg).clock c.time) with
  | mk action state =>
      cases action <;> simp only [hq, Option.some.injEq] at hstep <;> subst next <;> rfl

lemma step_timing {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {c next : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : Consistent cfg g P samples selected c)
    (ht : Timing cfg g P c)
    (hbudget : c.deadline ≤ timeBudget p cfg)
    (hstep : step (system p g P) (algorithm p cfg) c = some next) :
    Timing cfg g P next := by
  classical
  have hctime : c.time ≤ c.deadline := by
    by_contra h
    have hlt : c.deadline < c.time := lt_of_not_ge h
    simp [step, hlt] at hstep
  have htimeBudget : c.time ≤ timeBudget p cfg := hctime.trans hbudget
  have hstep0 : step (system p g P) (algorithm p cfg) c = some next := hstep
  cases he : event (system p g P) (algorithm p cfg) c c.time with
  | none =>
      have htne : c.time ≠ c.deadline := by
        intro h
        have hn := (DistributedExecution.step_terminal_iff (system p g P) (algorithm p cfg) c hctime).mpr ⟨h, he⟩
        rw [hn] at hstep0
        cases hstep0
      have hshape := hstep0
      unfold step at hshape
      rw [ite_eq_right (not_lt.mpr hctime)] at hshape
      simp only [he, ite_eq_right htne, Option.some.injEq] at hshape
      subst next
      have hex := nextTime_exists g P cfg c hctime
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro finish query hp
        exact ht.pending_finish finish query hp
      · intro finish query hp
        have hle := ht.timely finish query hp
        have hready : (event (system p g P) (algorithm p cfg) c finish).isSome := by
          rw [event_ready_iff]
          exact Or.inl ⟨finish, query, hp, le_rfl⟩
        exact DistributedExecution.nextTime_le_ready _ _ _ _ hex hle hready
      · intro hp
        rcases ht.idle_wake hp with h | h
        · exact Or.inl h
        · exact Or.inr (h.trans (DistributedExecution.nextTime_ge _ _ _))
      · intro hp hlt'
        have hw : c.wakeTime 0 ≤ c.time := by
          rcases ht.idle_wake hp with h | h
          · exact (Nat.lt_irrefl _ (h ▸ hlt')).elim
          · exact h
        have hready : (event (system p g P) (algorithm p cfg) c c.time).isSome := by
          rw [event_ready_iff]
          exact Or.inr hw
        rw [he] at hready
        simp at hready
  | some result =>
      rcases result with ⟨⟨v, notification⟩, oracle⟩
      have hv : v = 0 := Fin.eq_zero v
      subst v
      cases notification with
      | wake =>
          obtain ⟨ho, _⟩ := wake_event_data g P cfg c c.time oracle he
          subst oracle
          have hupd : (algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) .wake =
              c.workers 0 := update_wake cfg (c.workers 0) ((algorithm p cfg).clock c.time)
          cases hq : (algorithm p cfg).query 0
              ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) .wake)
              ((algorithm p cfg).clock c.time) with
          | mk action state =>
              cases action with
              | compute query =>
                  have hqi : (algorithm p cfg).query 0 (c.workers 0) ((algorithm p cfg).clock c.time) =
                      (.compute query, state) := by simpa [hupd] using hq
                  have hci := query_compute_inv hqi
                  have hpend0 : (c.workers 0).pending = false := hci.1
                  have hk0 : (c.workers 0).iteration < (cfg.iterations : ℕ) := hci.2.1
                  have htime0 : c.time = ((c.workers 0).iteration : Time) * roundTime p :=
                    ht.idle_time hpend0 hk0
                  have horacle : (c.oracle.computation 0).pending = none := by
                    have := hc.pending_iff
                    simpa [hpend0] using this.symm
                  have hstate : state = { (c.workers 0) with pending := true, wakeAt := timeBudget p cfg + 1 } := hci.2.2.2
                  have hnextwork := step_workers_zero he hq hstep0
                  have hnextoracle := step_oracle_compute hctime he hq hstep0
                  have hnexttime : next.time = c.time := step_time_event_some hctime he hstep0
                  have hiter : (next.workers 0).iteration = (c.workers 0).iteration := by
                    rw [hnextwork, hstate]
                  have hpend : (next.workers 0).pending = true := by
                    rw [hnextwork, hstate]
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro finish q hp
                    rw [hnextoracle] at hp
                    dsimp only [submitState] at hp
                    rw [Function.update_self] at hp
                    rw [computation_pending_none_submit p g P (c.oracle.computation 0) c.time query horacle] at hp
                    cases Option.some.inj hp
                    rw [hiter, htime0]
                    push_cast
                    ring
                  · intro finish q hp
                    rw [hnextoracle] at hp
                    dsimp only [submitState] at hp
                    rw [Function.update_self] at hp
                    rw [computation_pending_none_submit p g P (c.oracle.computation 0) c.time query horacle] at hp
                    cases Option.some.inj hp
                    rw [hnexttime]
                    exact le_add_of_nonneg_right zero_le
                  · intro hp
                    simp [hpend] at hp
                  · intro hp
                    simp [hpend] at hp
              | communicate query =>
                  exact absurd hq (query_not_communicate cfg _ _ query state)
              | advance target =>
                  have hqi : (algorithm p cfg).query 0 (c.workers 0) ((algorithm p cfg).clock c.time) =
                      (.advance target, state) := by simpa [hupd] using hq
                  have hai := query_advance_inv hqi
                  have hnextwork := step_workers_zero he hq hstep0
                  have hnextwake := step_wake_zero he hq hstep0
                  have hnextoracle := step_oracle_advance hctime he hq hstep0
                  have hnexttime : next.time = c.time := step_time_event_some hctime he hstep0
                  have hwakeval : next.wakeTime 0 = max c.time (timeBudget p cfg + 1) := by
                    rw [hnextwake]
                    simp [algorithm]
                  have hwake_gt : next.time < next.wakeTime 0 := by
                    rw [hnexttime, hwakeval]
                    exact lt_of_lt_of_le (lt_of_le_of_lt htimeBudget (lt_add_of_pos_right _ zero_lt_one)) (le_max_right _ _)
                  have hiter : (next.workers 0).iteration = (c.workers 0).iteration := by
                    rw [hnextwork, hai.2.1]
                  have hpend : (next.workers 0).pending = (c.workers 0).pending := by
                    rw [hnextwork, hai.1]
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro finish q hp
                    rw [hnextoracle] at hp
                    rw [hiter]
                    exact ht.pending_finish finish q hp
                  · intro finish q hp
                    rw [hnextoracle] at hp
                    rw [hnexttime]
                    exact ht.timely finish q hp
                  · intro hp
                    rw [hpend] at hp
                    rcases hai.2.2.2 with htrue | hge
                    · exfalso
                      rw [htrue] at hp
                      cases hp
                    · exact Or.inl (by
                        rw [hiter]
                        exact le_antisymm hc.iter_le hge)
                  · intro hp hlt
                    rw [hpend] at hp
                    rcases hai.2.2.2 with htrue | hge
                    · exfalso
                      rw [htrue] at hp
                      cases hp
                    · have heq : (c.workers 0).iteration = (cfg.iterations : ℕ) :=
                        le_antisymm hc.iter_le hge
                      omega
      | computed values =>
          have hcd := computed_event_data g P cfg c c.time values oracle he
          rcases hcd with ⟨finish, query, hpending, hfinish, hvalues, horacleEq⟩
          have hpendbool : (c.workers 0).pending = true := by
            have := hc.pending_iff
            rw [hpending] at this
            simpa using this
          have hiterlt : (c.workers 0).iteration < (cfg.iterations : ℕ) := hc.pending_iter hpendbool
          have hfinish_eq : finish = (((c.workers 0).iteration + 1 : ℕ) : Time) * roundTime p :=
            ht.pending_finish finish query hpending
          have htimely := ht.timely finish query hpending
          have htime_eq : c.time = (((c.workers 0).iteration + 1 : ℕ) : Time) * roundTime p :=
            (le_antisymm htimely hfinish).trans hfinish_eq
          have horacle : (oracle.computation 0).pending = none := by
            rw [horacleEq]
            dsimp only [ackOracle, ackState]
            simp
          have hupd : (algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time)
              (.computed values) = advanceStep p cfg (c.workers 0) values := update_computed cfg (c.workers 0) _ values
          cases hq : (algorithm p cfg).query 0
              ((algorithm p cfg).update 0 (c.workers 0) ((algorithm p cfg).clock c.time) (.computed values))
              ((algorithm p cfg).clock c.time) with
          | mk action state =>
              cases action with
              | compute query' =>
                  have hqi : (algorithm p cfg).query 0 (advanceStep p cfg (c.workers 0) values)
                      ((algorithm p cfg).clock c.time) = (.compute query', state) := by simpa [hupd] using hq
                  have hci := query_compute_inv hqi
                  have hstate : state = { advanceStep p cfg (c.workers 0) values with pending := true, wakeAt := timeBudget p cfg + 1 } := hci.2.2.2
                  have hnextwork := step_workers_zero he hq hstep0
                  have hnextoracle := step_oracle_compute hctime he hq hstep0
                  have hnexttime : next.time = c.time := step_time_event_some hctime he hstep0
                  have hiter : (next.workers 0).iteration =
                      (advanceStep p cfg (c.workers 0) values).iteration := by
                    rw [hnextwork, hstate]
                  have hpend : (next.workers 0).pending = true := by
                    rw [hnextwork, hstate]
                  have htime0 : c.time = (((advanceStep p cfg (c.workers 0) values).iteration : ℕ) : Time) *
                      roundTime p := by
                    rw [show (advanceStep p cfg (c.workers 0) values).iteration =
                      (c.workers 0).iteration + 1 from rfl, htime_eq]
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro finish' q hp
                    rw [hnextoracle] at hp
                    dsimp only [submitState] at hp
                    rw [Function.update_self] at hp
                    rw [computation_pending_none_submit p g P (oracle.computation 0) c.time query' horacle] at hp
                    cases Option.some.inj hp
                    rw [hiter, htime0]
                    push_cast
                    ring
                  · intro finish' q hp
                    rw [hnextoracle] at hp
                    dsimp only [submitState] at hp
                    rw [Function.update_self] at hp
                    rw [computation_pending_none_submit p g P (oracle.computation 0) c.time query' horacle] at hp
                    cases Option.some.inj hp
                    rw [hnexttime]
                    exact le_add_of_nonneg_right zero_le
                  · intro hp
                    simp [hpend] at hp
                  · intro hp
                    simp [hpend] at hp
              | communicate query' =>
                  exact absurd hq (query_not_communicate cfg _ _ query' state)
              | advance target =>
                  have hqi : (algorithm p cfg).query 0 (advanceStep p cfg (c.workers 0) values)
                      ((algorithm p cfg).clock c.time) = (.advance target, state) := by simpa [hupd] using hq
                  have hai := query_advance_inv hqi
                  have hnextwork := step_workers_zero he hq hstep0
                  have hnextwake := step_wake_zero he hq hstep0
                  have hnextoracle := step_oracle_advance hctime he hq hstep0
                  have hnexttime : next.time = c.time := step_time_event_some hctime he hstep0
                  have hwakeval : next.wakeTime 0 = max c.time (timeBudget p cfg + 1) := by
                    rw [hnextwake]
                    simp [algorithm]
                  have hwake_gt : next.time < next.wakeTime 0 := by
                    rw [hnexttime, hwakeval]
                    exact lt_of_lt_of_le (lt_of_le_of_lt htimeBudget (lt_add_of_pos_right _ zero_lt_one)) (le_max_right _ _)
                  have hiter : (next.workers 0).iteration =
                      (advanceStep p cfg (c.workers 0) values).iteration := by
                    rw [hnextwork, hai.2.1]
                  have hpend : (next.workers 0).pending =
                      (advanceStep p cfg (c.workers 0) values).pending := by
                    rw [hnextwork, hai.1]
                  have hadviter : (advanceStep p cfg (c.workers 0) values).iteration =
                      (c.workers 0).iteration + 1 := rfl
                  have hadvpend : (advanceStep p cfg (c.workers 0) values).pending = false := rfl
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro finish' q hp
                    rw [hnextoracle] at hp
                    rw [horacleEq] at hp
                    dsimp only [ackOracle, ackState] at hp
                    simp at hp
                  · intro finish' q hp
                    rw [hnextoracle] at hp
                    rw [horacleEq] at hp
                    dsimp only [ackOracle, ackState] at hp
                    simp at hp
                  · intro hp
                    rw [hpend, hadvpend] at hp
                    rcases hai.2.2.2 with htrue | hge
                    · exfalso
                      rw [hadvpend] at htrue
                      cases htrue
                    · exact Or.inl (by rw [hiter, hadviter]; omega)
                  · intro hp hlt
                    rw [hpend, hadvpend] at hp
                    rcases hai.2.2.2 with htrue | hge
                    · exfalso
                      rw [hadvpend] at htrue
                      cases htrue
                    · have heq : (next.workers 0).iteration = (cfg.iterations : ℕ) := by
                        rw [hiter, hadviter]
                        omega
                      omega
      | received reply =>
          obtain ⟨state, ha, _⟩ := DistributedExecution.received_event
            (system p g P) (algorithm p cfg) c c.time 0 reply oracle he
          simp [system, communication] at ha


lemma run_consistent (cfg : Config p) (g : Fin p.n → Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) (samples : Samples p)
    (selected : Fin cfg.iterations) (k : ℕ) :
    ∀ c, Consistent cfg g P samples selected c →
      Consistent cfg g P samples selected
        (run (system p g P) (algorithm p cfg) k c) := by
  induction k with
  | zero => intro c hc; simpa only [run] using hc
  | succ k ih =>
      intro c hc
      cases hs : step (system p g P) (algorithm p cfg) c with
      | none => simpa only [run, hs] using hc
      | some next => simpa only [run, hs] using ih next (step_consistent hc hs)

lemma run_timing (cfg : Config p) (g : Fin p.n → Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) (samples : Samples p)
    (selected : Fin cfg.iterations) (T : Time) (hT : T ≤ timeBudget p cfg) (k : ℕ) :
    ∀ c, c.deadline = T → Consistent cfg g P samples selected c → Timing cfg g P c →
      Timing cfg g P (run (system p g P) (algorithm p cfg) k c) := by
  induction k with
  | zero => intro c _ _ ht; simpa only [run] using ht
  | succ k ih =>
      intro c hd hc ht
      cases hs : step (system p g P) (algorithm p cfg) c with
      | none => simpa only [run, hs] using ht
      | some next =>
          have hdnext : next.deadline = T := by
            rw [DistributedExecution.step_deadline (system p g P) (algorithm p cfg) c next hs, hd]
          simpa only [run, hs] using ih next hdnext (step_consistent hc hs)
            (step_timing hc ht (by rw [hd]; exact hT) hs)

lemma terminal_iteration {p : Params} {cfg : Config p}
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    {samples : Samples p} {selected : Fin cfg.iterations}
    {c : ExecutionState (system p g P) (algorithm p cfg)}
    (hc : Consistent cfg g P samples selected c) (ht : Timing cfg g P c)
    (hdeadline : c.deadline = timeBudget p cfg) (htime : c.time ≤ c.deadline)
    (hterm : step (system p g P) (algorithm p cfg) c = none) :
    (c.workers 0).iteration = (cfg.iterations : ℕ) := by
  classical
  obtain ⟨htimeEq, heNone⟩ :=
    (DistributedExecution.step_terminal_iff (system p g P) (algorithm p cfg) c htime).mp hterm
  have htimeEq' : c.time = timeBudget p cfg := htimeEq.trans hdeadline
  by_cases hp : (c.workers 0).pending
  · have hpSome : (c.oracle.computation 0).pending.isSome = true := by
      have := hc.pending_iff
      simpa [hp] using this
    obtain ⟨⟨finish, query⟩, hpending⟩ := Option.isSome_iff_exists.mp hpSome
    have hfinish := ht.pending_finish finish query hpending
    have hiter := hc.pending_iter hp
    have hfinish_le : finish ≤ timeBudget p cfg := by
      rw [hfinish]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hiter) zero_le
    have hisSome : (event (system p g P) (algorithm p cfg) c c.time).isSome := by
      rw [event_ready_iff]
      exact Or.inl ⟨finish, query, hpending, by rw [htimeEq']; exact hfinish_le⟩
    rw [heNone] at hisSome
    simp at hisSome
  · have hp' : (c.workers 0).pending = false := by simpa using hp
    rcases ht.idle_wake hp' with h | h
    · exact h
    · have hisSome : (event (system p g P) (algorithm p cfg) c c.time).isSome := by
        rw [event_ready_iff]
        exact Or.inr h
      rw [heNone] at hisSome
      simp at hisSome

lemma completed_output (cfg : Config p) (g : Fin p.n → Point p → p.Ω → Point p)
    (samples : Samples p) (selected : Fin cfg.iterations) (s : State p)
    (hd : RoundData cfg g samples selected s) (hdone : (cfg.iterations : ℕ) ≤ s.iteration) :
    (algorithm p cfg).output s = output p cfg g (selected, samples) := by
  have hi : selected.val ≤ s.iteration := selected.isLt.le.trans hdone
  exact hd.selected_point.trans (ite_eq_left hi)

lemma execute_output (cfg : Config p) (g : Fin p.n → Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) (samples : Samples p) (selected : Fin cfg.iterations) :
    execute (system p g P) (algorithm p cfg) (timeBudget p cfg) selected samples =
      output p cfg g (selected, samples) := by
  obtain ⟨k, hk⟩ := finiteEvents cfg g P selected samples (timeBudget p cfg) le_rfl
  rw [DistributedExecution.execute_eq_terminal (system p g P) (algorithm p cfg)
    (timeBudget p cfg) (selected, samples) k hk]
  let c := run (system p g P) (algorithm p cfg) k
    (initial (system p g P) (algorithm p cfg) (timeBudget p cfg) (selected, samples))
  have hcons : Consistent cfg g P samples selected c :=
    run_consistent cfg g P samples selected k
      (initial (system p g P) (algorithm p cfg) (timeBudget p cfg) (selected, samples))
      (initial_consistent cfg g P samples selected (timeBudget p cfg))
  have htim : Timing cfg g P c :=
    run_timing cfg g P samples selected (timeBudget p cfg) le_rfl k
      (initial (system p g P) (algorithm p cfg) (timeBudget p cfg) (selected, samples))
      rfl (initial_consistent cfg g P samples selected (timeBudget p cfg))
      (initial_timing cfg g P (timeBudget p cfg) (selected, samples))
  have hdeadline : c.deadline = timeBudget p cfg := by
    dsimp only [c]
    rw [DistributedExecution.run_deadline]
    rfl
  have htimele : c.time ≤ c.deadline := by
    dsimp only [c]
    exact DistributedExecution.run_time_le_deadline (system p g P) (algorithm p cfg) _ k (by simp [initial])
  have hdone : (c.workers 0).iteration = (cfg.iterations : ℕ) :=
    terminal_iteration hcons htim hdeadline htimele hk
  exact completed_output cfg g samples selected (c.workers 0) hcons.data (le_of_eq hdone.symm)

end LongTails.Proofs.ByzantineMedianGroupSgdExecution
