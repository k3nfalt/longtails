import LongTails.Algorithms.TimedLocalProtocol
import LongTails.Proofs.DistributedExecution

open MeasureTheory DistributedTemplate LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open LongTails.Proofs.DistributedExecution

namespace LongTails.Proofs.TimedLocal

noncomputable section

variable {p : Params}

def frame (bits : List Bool) := bits ++ List.replicate clockBits false

def delivered (packets : Node p → List Bool) (v : Node p) : Inbox p :=
  fun i => if (v = 0 ∧ i ≠ 0) ∨ (v ≠ 0 ∧ i = 0) then packets i else []

structure Scenario (p : Params) where
  a : Protocol p
  g : Point p → p.Ω → Point p
  P : ProbabilityMeasure (Samples p)
  ξ : Samples p
  start : ℕ → Time
  cut : ℕ → Time
  zero : start 0 = 0
  last : start a.stages ≤ a.limit
  work : ∀ k < a.stages, ∀ v s, start k + calls (a.job k v s) * p.h ≤ cut k
  wire : ∀ k < a.stages, ∀ v s y,
    cut k + p.b * (frame (a.packet k v s y)).length ≤ start (k+1)

namespace Scenario

variable (S : Scenario p)

abbrev O := system p S.g S.P
abbrev A := algorithm S.a
abbrev Config := ExecutionState S.O S.A

def resultAt (k : ℕ) (d : Node p → Data p) (v : Node p) :=
  evaluate S.g (S.a.job k v (d v)) (S.ξ k v.val)

def words (k : ℕ) (d : Node p → Data p) (v : Node p) :=
  frame (S.a.packet k v (d v) (S.resultAt k d v))

def state : ℕ → Node p → Data p
  | 0 => S.a.first
  | k+1 => fun v => S.a.receive k v (state k v) (S.resultAt k (state k) v)
    (delivered (S.words k (state k)) v)

def job (k : ℕ) (v : Node p) := S.a.job k v (S.state k v)
def value (k : ℕ) (v : Node p) := S.resultAt k (S.state k) v
def bits (k : ℕ) (v : Node p) := S.words k (S.state k) v

abbrev logType := ℕ → Time × List Bool

def Logged (v : Node p) (k : ℕ) (l : logType) : Prop :=
  ∀ j < k, (l j).1 ≤ S.start (j+1) ∧ (l j).2 = S.bits j v

inductive Live (v : Node p) (t : Time) : State p → Processor p → Port → Prop
  | initial (ht : t = 0) :
    Live v t (.start 0 (S.a.first v)) ⟨S.ξ,0,none⟩ ⟨0,0,fun _ => (0,[])⟩
  | busy (k : ℕ) (l : logType) (u : Time) (hk : k < S.a.stages) (hl : S.Logged v k l)
      (hu : u ≤ S.cut k) (ht : t ≤ S.cut k) :
    Live v t (.working k (S.state k v)) ⟨S.ξ,k,some (u,S.job k v)⟩ ⟨k,k,l⟩
  | wait (k : ℕ) (l : logType) (hk : k < S.a.stages) (hl : S.Logged v (k+1) l)
      (ht : t ≤ S.start (k+1)) :
    Live v t (.sent k (S.state k v) (S.value k v)) ⟨S.ξ,k+1,none⟩ ⟨k+1,k,l⟩
  | finished (l : logType) (hl : S.Logged v S.a.stages l) :
    Live v t (.done (S.state S.a.stages v)) ⟨S.ξ,S.a.stages,none⟩ ⟨S.a.stages,S.a.stages,l⟩

structure ValidRun (c : S.Config) : Prop where
  before : c.time ≤ c.deadline
  limit : c.deadline ≤ S.a.limit
  live : ∀ v, S.Live v c.time (c.workers v) (c.oracle.computation v) (c.oracle.communication v)
  wake : ∀ v, (c.workers v : State p) = .start 0 (S.a.first v) → c.wakeTime v = 0

lemma record {c : S.Config} (h : S.ValidRun c) (v : Node p) :
    S.Logged v (c.oracle.communication v).sent (c.oracle.communication v).log := by
  suffices hh : ∀ (w : State p) (s : Processor p) (l : Port), S.Live v c.time w s l → S.Logged v l.sent l.log from
    hh _ _ _ (h.live v)
  intro w s l hl
  cases hl with
  | initial => exact fun j hj => (Nat.not_lt_zero _ hj).elim
  | busy _ _ _ _ hl | wait _ _ _ hl | finished _ hl => exact hl

lemma box {c : S.Config} (h : S.ValidRun c) (v : Node p) (k : ℕ)
    (hc : Complete (p := p) c.oracle.communication k) :
    incoming (p := p) c.oracle.communication v k = delivered (S.bits k) v := by
  funext i
  unfold incoming delivered
  rw [(S.record h i k (hc i)).2]

lemma compute_ready (v : Node p) (s : Processor p) (t : Time) :
    (S.O.computation.answer v s t).isSome ↔ ∃ u j, s.pending = some (u,j) ∧ u ≤ t := by
  cases he : s.pending with
  | none => simp [O,system,computation,he]
  | some val =>
    rcases val with ⟨u,j⟩
    by_cases hu : u ≤ t <;> simp [O,system,computation,he,hu]

lemma network_ready (l : Links p) (t : Time) :
    (S.O.communication.answer l t).isSome ↔ ∃ v, Ready l v t := by
  change ((communication p).answer l t).isSome ↔ _
  unfold communication
  dsimp only
  split <;> simp_all

lemma possible (c : S.Config) (t : Time) :
    (event S.O S.A c t).isSome ↔
      ((∃ v u j, (c.oracle.computation v).pending = some (u,j) ∧ u ≤ t) ∨
        (∃ v, Ready (p := p) c.oracle.communication v t)) ∨ ∃ v, c.wakeTime v ≤ t := by
  rw [event_ready,oracle_ready]
  exact or_congr (or_congr (exists_congr fun v => S.compute_ready v _ _) (S.network_ready _ _)) Iff.rfl

lemma next_exists (c : S.Config) (ht : c.time ≤ c.deadline) :
    ∃ t, IsLeast {t | c.time ≤ t ∧ t ≤ c.deadline ∧
      (t = c.deadline ∨ (event S.O S.A c t).isSome)} t := by
  classical
  let l : Links p := c.oracle.communication
  let comp := Finset.univ.biUnion fun v =>
    ((c.oracle.computation v : Processor p).pending.map Prod.fst).toFinset
  let net := (Finset.univ.filter fun v => Complete l (l v).read).image
    fun v => arrival l (l v).read
  apply nextTime_exists_of_thresholds _ (comp ∪ net ∪ Finset.univ.image c.wakeTime) _ _ ht
  intro t
  rw [S.possible]
  simp only [comp,net,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,
    Option.mem_toFinset,Option.mem_def,Option.map_eq_some_iff,Finset.mem_image,
    Finset.mem_filter,Ready,Prod.exists]
  unfold l
  constructor
  · rintro ((⟨v,u,j,hj,hu⟩ | ⟨v,hv,hu⟩) | ⟨v,hv⟩)
    · exact ⟨u,Or.inl (Or.inl ⟨v,u,j,hj,rfl⟩),hu⟩
    · exact ⟨_,Or.inl (Or.inr ⟨v,hv,rfl⟩),hu⟩
    · exact ⟨_,Or.inr ⟨v,rfl⟩,hv⟩
  · rintro ⟨u,((⟨v,w,j,hj,rfl⟩ | ⟨v,hv,rfl⟩) | ⟨v,rfl⟩),hu⟩
    · exact Or.inl (Or.inl ⟨v,w,j,hj,hu⟩)
    · exact Or.inl (Or.inr ⟨v,hv,hu⟩)
    · exact Or.inr ⟨v,hu⟩

end Scenario
end

end LongTails.Proofs.TimedLocal
