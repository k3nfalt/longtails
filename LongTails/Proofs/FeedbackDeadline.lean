import LongTails.Proofs.DistributedExecution
import LongTails.Proofs.FeedbackTrajectory

open DistributedTemplate
open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.TimedErrorFeedback
open LongTails.Algorithms.FeedbackPackets
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

noncomputable section

open LongTails.Proofs.DistributedExecution

section

variable {n : ℕ} {Q R B X : Type} {O : Oracle Q R B n}
    {A : Algorithm Q R B X n} {T : Time} {x : X} {c d : ExecutionState O A}

def Settles (T : Time) (x : X) (c : ExecutionState O A) : Prop :=
  ∃ k, step O A (run O A k c) = none ∧
    (c.deadline = T → A.output ((run O A k c).workers A.root) = x)

lemma earlier (h : step O A c = some d) (hd : Settles T x d) : Settles T x c := by
  obtain ⟨k,hk,hx⟩ := hd
  refine ⟨k+1, ?_⟩
  rw [run,h]
  exact ⟨hk,fun ht => hx ((step_deadline O A c d h).trans ht)⟩

lemma jump {t : Time} (hc : c.time < t) (hd : t ≤ c.deadline)
    (hs : ∀ s, c.time ≤ s → s < t → event O A c s = none)
    (ht : t = c.deadline ∨ (event O A c t).isSome) :
    step O A c = some { c with time := t } := by
  have h : IsLeast {s | c.time ≤ s ∧ s ≤ c.deadline ∧
      (s = c.deadline ∨ (event O A c s).isSome)} t := by
    refine ⟨⟨hc.le,hd,ht⟩,?_⟩
    intro s he
    obtain ⟨h₁,h₂,h₃⟩ := he
    rcases h₃ with rfl|h₃
    · exact hd
    · by_contra! hlt
      rw [hs s h₁ hlt] at h₃
      contradiction
  have he := (nextTime_spec (event O A c) c.time c.deadline ⟨_,h⟩).unique h
  have hl := hc.trans_le hd
  simp only [step,ite_eq_right (not_lt.mpr hl.le),hs c.time le_rfl hc,ite_eq_right hl.ne, he]

lemma parked (hc : c.time ≤ c.deadline)
    (hs : ∀ s, s ≤ c.deadline → event O A c s = none)
    (hx : c.deadline = T → A.output (c.workers A.root) = x) : Settles T x c := by
  have hd : step O A { c with time := c.deadline } = none :=
    (step_terminal_iff O A _ le_rfl).mpr ⟨rfl,hs _ le_rfl⟩
  rcases hc.eq_or_lt with he|he
  · exact ⟨0,(step_terminal_iff O A _ hc).mpr ⟨he,hs _ hc⟩,hx⟩
  · exact earlier (jump he le_rfl (fun s _ h => hs s h.le) (Or.inl rfl)) ⟨0,hd,hx⟩

lemma waitFor {finish : Time} (ht : c.time < finish) (hc : c.time ≤ c.deadline)
    (hb : finish ≤ T)
    (hs : ∀ s, s ≤ c.deadline → s < finish → event O A c s = none)
    (he : finish ≤ c.deadline → (event O A c finish).isSome)
    (hd : finish ≤ c.deadline → Settles T x {c with time := finish}) :
    Settles T x c := by
  rcases le_or_gt finish c.deadline with h|h
  · exact earlier (jump ht h (fun s _ hl => hs s (hl.le.trans h) hl) (Or.inr (he h))) (hd h)
  · exact parked hc (fun s hs' => hs s hs' (hs'.trans_lt h))
      (fun e => ((h.trans_le hb).ne e).elim)

end

namespace Trial

variable {p : Params} (a : Trial p) (T : Time)

abbrev O := system p a.g a.r
abbrev A := protocol p a.c T
abbrev Run := ExecutionState a.O (a.A T)
abbrev EventAt := Event (Data (Point p)) Packet

def os (u v : Local (Point p)) (l : Link) : OracleState a.O :=
  ⟨![u,v],l⟩

def scene (d t : Time) (k : ℕ) (l r : Node p) (x y : Time)
    (u v : Local (Point p)) (m : Link) : a.Run T :=
  ⟨t,d,![l,r],![x,y],k,a.os u v m⟩

lemma change₀ {α : Type} (x y z : α) : Function.update ![x,y] 0 z = ![z,y] := by
  funext i; fin_cases i <;> simp

lemma change₁ {α : Type} (x y z : α) : Function.update ![x,y] 1 z = ![x,z] := by
  funext i; fin_cases i <;> simp

lemma pair {α : Type} (f : Fin 2 → α) : f = ![f 0,f 1] := by
  funext i; fin_cases i <;> rfl

lemma park_time {d t : Time} (hd : d ≤ T) (ht : t ≤ d) : max t (T+1) = T+1 :=
  max_eq_right (ht.trans (hd.trans (le_add_of_nonneg_right zero_le_one)))

lemma asleep {d t s : Time} {k : ℕ} {l r : Node p}
    {u v : Local (Point p)} {m : Link} (hd : d ≤ T) (hs : s ≤ d)
    (h : a.O.answer (a.os u v m) s = none) :
    event a.O (a.A T) (a.scene T d t k l r (T+1) (T+1) u v m) s = none := by
  have hlt : s < T+1 := lt_of_le_of_lt (hs.trans hd) (lt_add_one _)
  have hh : ![T+1,T+1] = fun _ : Fin 2 => T+1 := (pair (fun _ => T+1)).symm
  simp [event,scene,h,hh,not_le.mpr hlt]

variable {d t : Time} {k : ℕ} {l r : Node p}
    {u v : Local (Point p)} {m : Link}

lemma wake₀ (hd : d ≤ T) (ht : t ≤ d)
    (h : a.O.answer (a.os u v m) t = none)
    (hw : act a.c 0 l = (.advance 0,l)) :
    step a.O (a.A T) (a.scene T d t k l r t (T+1) u v m) =
      some (a.scene T d t 1 l r (T+1) (T+1) u v m) := by
  have he : event a.O (a.A T) (a.scene T d t k l r t (T+1) u v m) t =
      some ((0,.wake),a.os u v m) := by
    have hn : ¬ T+1 ≤ t := not_le.mpr (lt_of_le_of_lt (ht.trans hd) (lt_add_one _))
    have hr : (List.finRange 2).rotate k = [0,1] ∨ (List.finRange 2).rotate k = [1,0] := by
      rw [← List.rotate_mod]
      have hh : k % (List.finRange 2).length < 2 := by simp; omega
      interval_cases k % (List.finRange 2).length <;> decide
    rcases hr with hr|hr <;> simp [event,scene,h,hr,hn]
  erw [step,ite_eq_right (not_lt.mpr ht),he]
  simp only [scene, A, protocol, react, Matrix.cons_val_zero, hw, change₀, park_time T hd ht]
  rfl

lemma wake₁ (hd : d ≤ T) (ht : t ≤ d) (w : Time)
    (h : a.O.answer (a.os u v m) t = none)
    (hw : act a.c 1 r = (.advance 0,r))
    (hn : w = T+1 ∨ k = 1) :
    step a.O (a.A T) (a.scene T d t k l r w t u v m) =
      some (a.scene T d t 2 l r w (T+1) u v m) := by
  have he : event a.O (a.A T) (a.scene T d t k l r w t u v m) t =
      some ((1,.wake),a.os u v m) := by
    have hlt : ¬ T+1 ≤ t := not_le.mpr (lt_of_le_of_lt (ht.trans hd) (lt_add_one _))
    rcases hn with rfl|rfl
    · have hr : (List.finRange 2).rotate k = [0,1] ∨ (List.finRange 2).rotate k = [1,0] := by
        rw [← List.rotate_mod]
        have hh : k % (List.finRange 2).length < 2 := by simp; omega
        interval_cases k % (List.finRange 2).length <;> decide
      rcases hr with hr|hr <;> simp [event,scene,h,hr,hlt]
    · rw [event]
      simp [scene,h,show (List.finRange 2).rotate 1 = [1,0] by decide]
  erw [step,ite_eq_right (not_lt.mpr ht),he]
  simp only [scene, A, protocol, react, Matrix.cons_val_one, Matrix.cons_val_zero,
    hw, change₁, park_time T hd ht]
  rfl

end Trial

end

end LongTails.Proofs.TimedFeedback
