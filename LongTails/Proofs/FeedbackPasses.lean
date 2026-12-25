import LongTails.Proofs.FeedbackTransitions

open DistributedTemplate
open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.TimedErrorFeedback
open LongTails.Algorithms.FeedbackPackets
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

noncomputable section

namespace Trial

variable {p : Params} (a : Trial p)
open Node

variable (T : Time)

variable {d t u : Time} {out : Point p} (k : ℕ)

lemma pass_active₀ (j : ℕ) (hd : d ≤ T) (ht : t ≤ d) (hu : t < u) (hb : u ≤ T)
    (cont : u ≤ d → Settles T out
      (a.wire₀ T k d u (u + a.send 0 k) u)) :
    Settles T out {a.active₀ T k d t u t with turn := j} := by
  have hw : step a.O (a.A T) {a.active₀ T k d t u t with turn := j} =
      some (a.active₀ T k d t u (T+1)) := by
    apply a.wake₀ T hd ht
    · rw [a.ans₀ k u t,ite_eq_right (not_le.mpr hu)]
    · rfl
  apply earlier hw
  apply waitFor (finish := u) hu ht hb
  · intro s hs hsu
    apply a.asleep T hd hs
    rw [a.ans₀ k u s,ite_eq_right (not_le.mpr hsu)]
  · intro _
    simp only [event,active₀,scene,ans₀,ite_eq_left le_rfl,Option.isSome_some]
  · intro he
    exact earlier (a.compute₀ T k he) (cont he)

lemma pass_wire₀ (hd : d ≤ T) (ht : t ≤ d) (hu : t < u) (hb : u ≤ T)
    (cont : u ≤ d → Settles T out
      (a.active₁ T k d u (u + a.cpu) u)) :
    Settles T out (a.wire₀ T k d t u t) := by
  have hw : step a.O (a.A T) (a.wire₀ T k d t u t) =
      some (a.wire₀ T k d t u (T+1)) := by
    apply a.wake₀ T hd ht
    · rw [a.ans_link k k 0 u t,ite_eq_right (not_le.mpr hu)]
    · rfl
  apply earlier hw
  apply waitFor (finish := u) hu ht hb
  · intro s hs hsu
    apply a.asleep T hd hs
    rw [a.ans_link k k 0 u s,ite_eq_right (not_le.mpr hsu)]
  · intro _
    simp only [event,wire₀,scene,ans_link,ite_eq_left le_rfl,Option.isSome_some]
  · intro he
    exact earlier (a.deliver₀ T k he) (cont he)

lemma pass_active₁ (hd : d ≤ T) (ht : t ≤ d) (hu : t < u) (hb : u ≤ T)
    (ha : a.aligned k) (cont : u ≤ d → Settles T out
      (a.wire₁ T k d u (u + a.send 1 k) u)) :
    Settles T out (a.active₁ T k d t u t) := by
  have hw : step a.O (a.A T) (a.active₁ T k d t u t) =
      some (a.active₁ T k d t u (T+1)) := by
    apply a.wake₁ T hd ht
    · rw [a.ans₁ k u t,ite_eq_right (not_le.mpr hu)]
    · rfl
    · exact Or.inl rfl
  apply earlier hw
  apply waitFor (finish := u) hu ht hb
  · intro s hs hsu
    apply a.asleep T hd hs
    rw [a.ans₁ k u s,ite_eq_right (not_le.mpr hsu)]
  · intro _
    simp only [event,active₁,scene,ans₁,ite_eq_left le_rfl,Option.isSome_some]
  · intro he
    exact earlier (a.compute₁ T k he ha) (cont he)

lemma pass_wire₁ (hd : d ≤ T) (ht : t ≤ d) (hu : t < u) (hb : u ≤ T)
    (ha : a.aligned k) (cont : u ≤ d → Settles T out
      (if k+1 < a.c.N then a.active₀ T (k+1) d u (u + a.cpu) u
       else a.final T (k+1) d u)) :
    Settles T out (a.wire₁ T k d t u t) := by
  have hw : step a.O (a.A T) (a.wire₁ T k d t u t) =
      some (a.wire₁ T k d t u (T+1)) := by
    apply a.wake₁ T hd ht
    · rw [a.ans_link k (k+1) 1 u t,ite_eq_right (not_le.mpr hu)]
    · rfl
    · exact Or.inl rfl
  apply earlier hw
  apply waitFor (finish := u) hu ht hb
  · intro s hs hsu
    apply a.asleep T hd hs
    rw [a.ans_link k (k+1) 1 u s,ite_eq_right (not_le.mpr hsu)]
  · intro _
    simp only [event,wire₁,scene,ans_link,ite_eq_left le_rfl,Option.isSome_some]
  · intro he
    exact earlier (a.deliver₁ T k hd he ha) (cont he)

lemma finish (hd : d ≤ T) (ht : t ≤ d) :
    Settles T (a.mom k).x (a.final T k d t) := by
  apply parked ht
  · intro s hs
    apply a.asleep T hd hs
    exact a.ans_idle k s
  · intro _
    rfl

end Trial

end

end LongTails.Proofs.TimedFeedback
