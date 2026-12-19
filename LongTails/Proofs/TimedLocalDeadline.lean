import LongTails.Proofs.TimedLocalTrace

open MeasureTheory DistributedTemplate LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open LongTails.Proofs.DistributedExecution

namespace LongTails.Proofs.TimedLocal.Scenario

noncomputable section

variable {p : Params} (S : Scenario p)

structure Quiet (c : S.Config) (t : Time) : Prop where
  compute : ∀ v u j, (c.oracle.computation v).pending = some (u,j) → t < u
  network : ∀ v, ¬Ready (p := p) c.oracle.communication v t
  wake : ∀ v, t < c.wakeTime v

lemma silent {c : S.Config} {t : Time} (he : event S.O S.A c t = none) : S.Quiet c t := by
  have hh : ¬(event S.O S.A c t).isSome := by simp [he]
  rw [S.possible] at hh
  exact ⟨fun v u j h => lt_of_not_ge fun ht => hh (.inl (.inl ⟨v,u,j,h,ht⟩)),
    fun v hv => hh (.inl (.inr ⟨v,hv⟩)),fun v => lt_of_not_ge fun ht => hh (.inr ⟨v,ht⟩)⟩

lemma wired {k : ℕ} (hk : k < S.a.stages) : S.cut k ≤ S.start (k+1) :=
  le_trans le_self_add (S.wire k hk 0 ((0,0),0) (0,0))

lemma monotone {k : ℕ} (hk : k < S.a.stages) : S.start k ≤ S.start (k+1) :=
  (le_trans le_self_add (S.work k hk 0 ((0,0),0))).trans (S.wired hk)

lemma sent_by {c : S.Config} (h : S.ValidRun c) {t : Time} (hs : S.Quiet c t)
    {k : ℕ} (hk : k < S.a.stages) (ht : S.cut k ≤ t)
    (prev : ∀ v, k ≤ (c.oracle.communication v).read) :
    Complete (p := p) c.oracle.communication k := by
  intro v
  have hw := h.wake v
  have hn := hs.compute v
  have hr := prev v
  have hl := h.live v
  generalize c.workers v = w at hw hl
  generalize c.oracle.computation v = s at hn hl
  generalize c.oracle.communication v = l at hr hl ⊢
  cases hl with
  | initial =>
    have hu := hs.wake v
    rw [hw rfl] at hu
    exact (not_lt_of_ge zero_le hu).elim
  | busy j _ u _ _ hu =>
    change k ≤ j at hr
    change k < j
    by_contra! h'
    obtain rfl := Nat.le_antisymm hr h'
    exact (not_lt_of_ge (hu.trans ht) (hn u _ rfl)).elim
  | wait j => exact Nat.lt_succ_of_le hr
  | finished => exact hk

lemma all_by {c : S.Config} (h : S.ValidRun c) {t : Time} (hs : S.Quiet c t)
    (k : ℕ) (hk : k ≤ S.a.stages) (ht : S.start k ≤ t) :
    ∀ v, k ≤ (c.oracle.communication v).read := by
  induction k with
  | zero => exact fun _ => Nat.zero_le _
  | succ k ih =>
    have hc := S.sent_by h hs hk ((S.wired hk).trans ht)
      (ih (Nat.le_of_succ_le hk) ((S.monotone hk).trans ht))
    have hd : arrival (p := p) c.oracle.communication k ≤ t := by
      apply Finset.sup_le
      exact fun i _ => (S.record h i k (hc i)).1.trans ht
    intro v
    have hh := ih (Nat.le_of_succ_le hk) ((S.monotone hk).trans ht) v
    by_contra! hf
    have he : (c.oracle.communication v).read = k := Nat.le_antisymm (Nat.le_of_lt_succ hf) hh
    apply hs.network v
    unfold Ready
    rw [he]
    exact ⟨hc,hd⟩

lemma final_data {c : S.Config} (h : S.ValidRun c) (hc : c.deadline = S.a.limit)
    (he : step S.O S.A c = none) (v : Node p) :
    (c.workers v : State p) = .done (S.state S.a.stages v) := by
  obtain ⟨ht,hq⟩ := (step_terminal_iff S.O S.A c h.before).mp he
  have hs := S.silent hq
  have ha := S.all_by h hs S.a.stages le_rfl (S.last.trans (ht.trans hc).symm.le) v
  have hw := h.wake v
  have hl := h.live v
  generalize c.workers v = w at hw hl ⊢
  generalize c.oracle.computation v = s at hl
  generalize c.oracle.communication v = l at ha hl
  cases hl with
  | initial =>
    have hu := hs.wake v
    rw [hw rfl] at hu
    exact (not_lt_of_ge zero_le hu).elim
  | busy _ _ _ hk | wait _ _ hk => exact (not_lt_of_ge ha hk).elim
  | finished => rfl

lemma jump {c : S.Config} (h : S.ValidRun c) {u : Time} (hu : u ≤ c.deadline)
    (hq : ∀ t, c.time ≤ t → t < u → S.Quiet c t) :
    S.ValidRun { c with time := u } := by
  refine ⟨hu,h.limit,?_,h.wake⟩
  intro v
  change S.Live v u (c.workers v) (c.oracle.computation v) (c.oracle.communication v)
  have hw := h.wake v
  have hl := h.live v
  generalize he : c.workers v = w at hw hl ⊢
  generalize hf : c.oracle.computation v = s at hl ⊢
  generalize hg : c.oracle.communication v = l at hl ⊢
  cases hl with
  | initial ht =>
    apply Live.initial
    by_contra hn
    have hw' := (hq 0 ht.le (lt_of_le_of_ne zero_le (Ne.symm hn))).wake v
    rw [hw rfl] at hw'
    exact (lt_irrefl _ hw')
  | busy k l b hk hl hb ht =>
    refine Live.busy k l b hk hl hb ?_
    by_contra! h'
    have hh := (hq _ ht h').compute v b (S.job k v)
    rw [hf] at hh
    exact (not_lt_of_ge hb (hh rfl))
  | wait k l hk hl ht =>
    refine Live.wait k l hk hl ?_
    by_contra! h'
    have hh := S.all_by h (hq _ ht h') (k+1) hk le_rfl v
    rw [hg] at hh
    exact Nat.not_succ_le_self k hh
  | finished l hl => exact Live.finished l hl

end

end LongTails.Proofs.TimedLocal.Scenario
