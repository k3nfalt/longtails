import LongTails.Proofs.TimedLocalDeadline

open MeasureTheory DistributedTemplate LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open LongTails.Proofs.DistributedExecution

namespace LongTails.Proofs.TimedLocal.Scenario

noncomputable section

variable {p : Params} (S : Scenario p)

structure Local (p : Params) where
  w : State p
  s : Processor p
  l : Port
  wake : Time

def view (c : S.Config) (v : Node p) : Local p :=
  ⟨c.workers v, c.oracle.computation v, c.oracle.communication v, c.wakeTime v⟩

def count : State p → ℕ
  | .start _ _ => 0
  | .working k _ => 2*k+1
  | .submit _ _ _ => 0
  | .sent k _ _ => 2*k+2
  | .done _ => 2*S.a.stages+1

def left (w : State p) (wake : Time) :=
  2 * (2*S.a.stages+1 - S.count w) + if wake ≤ S.a.limit then 1 else 0

def improved (v : Node p) (t : Time) (old : ℕ) (x : Local p) : Prop :=
  S.Live v t x.w x.s x.l ∧ x.w ≠ .start 0 (S.a.first v) ∧ S.left x.w x.wake < old

def act (v : Node p) (t : Time) (s : Processor p) (l : Port) :
    Action (Job p) (p.m+1) × State p → Local p
  | (.compute j,w) => ⟨w,S.O.computation.submit v s t j,l,t⟩
  | (.communicate (_,b),w) => ⟨w,s,
      if l.read < l.sent then l else { l with sent := l.sent+1, log := Function.update l.log l.sent (t + p.b * (frame b).length,frame b) },t⟩
  | (.advance _,w) => ⟨w,s,l,max t (S.a.limit+1)⟩

abbrev Notice (p : Params) := Event (Value p) (Inbox p)

def reply (v : Node p) (t : Time) (w : State p) (e : Notice p) :
    Action (Job p) (p.m+1) × State p :=
  S.A.query v (S.A.update v w (S.A.clock t) e) (S.A.clock t)

def allowed (v : Node p) (t wake : Time) (s : Processor p) (l : Port)
    (e : Notice p) (s' : Processor p) (l' : Port) : Prop :=
  match e with
  | .wake => wake ≤ t ∧ s' = s ∧ l' = l
  | .computed y => S.O.computation.answer v s t = some (y,s') ∧ l' = l
  | .received box => l.read < l.sent ∧ box = delivered (S.bits l.read) v ∧ s' = s ∧
      l' = { l with read := l.read + 1 }

lemma start_ok (v : Node p) (k : ℕ) (l : logType) (t : Time) (old : ℕ)
    (hk : k ≤ S.a.stages) (hl : S.Logged v k l) (ht : t ≤ S.start k)
    (ho : 2 * (2*S.a.stages+1-2*k) ≤ old) :
    S.improved v t old (S.act v t ⟨S.ξ,k,none⟩ ⟨k,k,l⟩
      (S.A.query v (.start k (S.state k v)) (S.A.clock t))) := by
  by_cases h : k < S.a.stages
  · have hu := (add_le_add_left ht _).trans (S.work k h v (S.state k v))
    have ht' : t ≤ S.cut k := le_trans le_self_add hu
    have he : S.A.query v (.start k (S.state k v)) (S.A.clock t) =
        (.compute (S.job k v),State.working k (S.state k v)) := ite_eq_left h
    rw [he]
    refine ⟨Live.busy k l _ h hl hu ht',by simp [act],?_⟩
    change S.left (.working k _) t < old
    simp only [left,count]
    split <;> omega
  · have he : S.A.query v (.start k (S.state k v)) (S.A.clock t) =
        (.advance 0,State.done (S.state k v)) := ite_eq_right h
    rw [he]
    have heq : k = S.a.stages := by omega
    subst k
    refine ⟨Live.finished l hl,by simp [act],?_⟩
    change S.left (.done (S.state S.a.stages v)) (max t (S.a.limit+1)) < old
    have hu : ¬ max t (S.a.limit+1) ≤ S.a.limit := not_le.mpr ((lt_add_one _).trans_le (le_max_right _ _))
    simp only [left,count,ite_eq_right hu]
    omega

lemma emit_ok (v : Node p) (k : ℕ) (l : logType) (t wake : Time)
    (hk : k < S.a.stages) (hl : S.Logged v k l) (ht : t ≤ S.cut k) :
    S.improved v t (S.left (.working k (S.state k v)) wake)
      (S.act v t ⟨S.ξ,k+1,none⟩ ⟨k,k,l⟩
        (S.reply v t (.working k (S.state k v)) (.computed (S.value k v)))) := by
  let b := S.bits k v
  let l' := Function.update l k (t + p.b * b.length,b)
  have hl' : S.Logged v (k+1) l' := by
    intro j hj
    by_cases hj' : j = k
    · subst j
      unfold l'
      rw [Function.update_self]
      exact ⟨(add_le_add_left ht _).trans (S.wire k hk v _ _),rfl⟩
    · unfold l'
      rw [Function.update_of_ne hj']
      exact hl j (by omega)
  change S.improved v t _ ⟨.sent k (S.state k v) (S.value k v),_,(if k < k then ⟨k,k,l⟩ else ⟨k+1,k,l'⟩),t⟩
  rw [ite_eq_right (lt_irrefl _)]
  refine ⟨Live.wait k l' hk hl' (ht.trans (S.wired hk)),by simp,?_⟩
  simp only [left,count]
  split_ifs <;> omega

lemma sleep_lt (w : State p) {t wake : Time} (ht : t ≤ S.a.limit) (hw : wake ≤ t) :
    S.left w (max t (S.a.limit+1)) < S.left w wake := by
  have hu : ¬ max t (S.a.limit+1) ≤ S.a.limit := by
    exact not_le.mpr ((lt_add_one _).trans_le (le_max_right _ _))
  simp [left,hu,hw.trans ht]

lemma react (v : Node p) (t wake : Time) (w : State p) (s s' : Processor p) (l l' : Port)
    (e : Notice p) (ht : t ≤ S.a.limit) (h : S.Live v t w s l) (he : S.allowed v t wake s l e s' l') :
    S.improved v t (S.left w wake) (S.act v t s' l' (S.reply v t w e)) := by
  cases e with
  | wake =>
    obtain ⟨hw,rfl,rfl⟩ := he
    cases h with
    | initial ht' =>
      exact S.start_ok v 0 _ t _ (Nat.zero_le _) (fun _ hj => (Nat.not_lt_zero _ hj).elim)
        (by rw [ht',S.zero]) (by simp [left,count])
    | busy k l u hk hl hu ht' =>
      exact ⟨Live.busy k l u hk hl hu ht',by simp [reply,A,algorithm,act], S.sleep_lt _ ht hw⟩
    | wait k l hk hl ht' =>
      exact ⟨Live.wait k l hk hl ht',by simp [reply,A,algorithm,act], S.sleep_lt _ ht hw⟩
    | finished l hl =>
      exact ⟨Live.finished l hl,by simp [reply,A,algorithm,act], S.sleep_lt _ ht hw⟩
  | computed y =>
    obtain ⟨ha,rfl⟩ := he
    cases h with
    | busy k l u hk hl hu ht' =>
      by_cases hu' : u ≤ t
      · simp [O,system,computation,hu'] at ha
        obtain ⟨rfl,rfl⟩ := ha
        exact S.emit_ok v k l t wake hk hl ht'
      · simp [O,system,computation,hu'] at ha
    | _ => simp [O,system,computation] at ha
  | received box =>
    obtain ⟨hr,rfl,rfl,rfl⟩ := he
    cases h with
    | wait k l hk hl ht' =>
      exact S.start_ok v (k+1) l t _ hk hl ht' (by simp only [left,count]; omega)
    | _ => exact (lt_irrefl _ hr).elim

end

end LongTails.Proofs.TimedLocal.Scenario
