import LongTails.Proofs.FeedbackPasses
import LongTails.Proofs.FeedbackInitialization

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

def stamp (k : ℕ) : Time :=
  k * (2*a.cpu) + ((∑ i ∈ Finset.range k, a.bits i : ℕ) : Time) * p.b

lemma stamp_zero : a.stamp 0 = 0 := by simp [stamp]

lemma stamp_next (k : ℕ) :
    a.stamp (k+1) = a.stamp k + a.cpu + a.send 0 k + a.cpu + a.send 1 k := by
  simp only [stamp, Finset.sum_range_succ, bits, send, Nat.cast_add, Nat.cast_succ]
  ring

lemma stamp_le (k : ℕ) (h : k ≤ a.c.N) : a.stamp k ≤ a.stamp a.c.N := by
  have hm : Monotone a.stamp := monotone_nat_of_le_succ fun i => by
    rw [stamp_next]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right zero_le)
        zero_le) zero_le) zero_le
  exact hm h

lemma enough {f : Point p → ℝ} {u : Point p} (h : a.Calibrated) (H : a.Geometry f u) :
    a.stamp a.c.N ≤ a.c.N * (4 * a.c.m * p.h + 2048 * (p.d + 1 : Time) * p.b) := by
  have hb := Nat.cast_le (α := Time) |>.mpr (a.traffic h H)
  unfold stamp cpu
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (show 0 ≤ p.b from zero_le)))
  push_cast
  exact le_of_eq (by ring)

lemma network_pos (h : valid p) (i : Fin 2) (k : ℕ) : 0 < a.send i k := by
  have hb := h.2.2.2.2.2
  unfold send msg wire
  rw [List.length_append,List.length_replicate]
  positivity

variable {d : Time}

lemma scheduled (hp : valid p) (hm : 0 < a.c.m) (hd : d ≤ T) (hb : a.stamp a.c.N ≤ T)
    (ha : ∀ k < a.c.N, a.aligned k)
    (j k : ℕ) (hk : k < a.c.N) (ht : a.stamp k ≤ d) :
    Settles T (a.mom a.c.N).x
      {a.active₀ T k d (a.stamp k) (a.stamp k + a.cpu) (a.stamp k) with turn := j} := by
  have hc : 0 < a.cpu := by
    have hh := hp.2.2.2.2.1
    unfold cpu
    positivity
  have h₄ := (a.stamp_le (k+1) hk).trans hb
  have h₃ := (le_add_of_nonneg_right (show 0 ≤ a.send 1 k from zero_le) :
    a.stamp k + a.cpu + a.send 0 k + a.cpu ≤ _)
  rw [a.stamp_next k] at h₄
  have hu := h₃.trans h₄
  have hv := (le_add_of_nonneg_right hc.le).trans hu
  have hw := (le_add_of_nonneg_right (a.network_pos hp 0 k).le).trans hv
  apply a.pass_active₀ T k j hd ht (lt_add_of_pos_right _ hc) hw
  intro h₁
  apply a.pass_wire₀ T k hd h₁ (lt_add_of_pos_right _ (a.network_pos hp 0 k)) hv
  intro h₂
  apply a.pass_active₁ T k hd h₂ (lt_add_of_pos_right _ hc) hu (ha k hk)
  intro h₃'
  apply a.pass_wire₁ T k hd h₃' (lt_add_of_pos_right _ (a.network_pos hp 1 k)) h₄ (ha k hk)
  intro h₄'
  rw [← stamp_next] at h₄' ⊢
  split
  next he => exact scheduled hp hm hd hb ha 1 (k+1) he h₄'
  next he =>
    have hn : k+1 = a.c.N := by omega
    rw [hn] at h₄' ⊢
    exact a.finish T _ hd h₄'
termination_by a.c.N - k

lemma settles (hp : valid p) (hm : 0 < a.c.m) (hd : d ≤ T) (hb : a.stamp a.c.N ≤ T)
    (ha : ∀ k < a.c.N, a.aligned k) (seed : (a.A T).Seed × a.O.Seed) :
    Settles T (a.mom a.c.N).x (initial a.O (a.A T) d seed) := by
  rw [a.boot_eq]
  apply earlier (a.begin_step T d)
  unfold launched
  by_cases hn : 0 < a.c.N
  · rw [ite_eq_left hn]
    have hc : 0 < a.cpu := by
      have hh := hp.2.2.2.2.1
      unfold cpu
      positivity
    have hw := a.scheduled T hp hm hd hb ha 2 0 hn (by rw [stamp_zero]; exact zero_le)
    rw [stamp_zero,zero_add] at hw
    apply earlier (d := {a.active₀ T 0 d 0 a.cpu 0 with turn := 2}) _ hw
    apply a.wake₁ T hd (show (0 : Time) ≤ d from zero_le)
    · erw [a.ans₀ 0 a.cpu 0,ite_eq_right (not_le.mpr hc)]
    · rfl
    · exact Or.inr rfl
  · rw [ite_eq_right hn,show a.c.N = 0 by omega]
    apply earlier (d := {a.final T 0 d 0 with turn := 2})
    · apply a.wake₁ T hd zero_le
      · exact a.ans_idle _ _
      · rfl
      · exact Or.inl rfl
    apply parked (show (0 : Time) ≤ d from zero_le)
    · intro s hs
      apply a.asleep T hd hs
      exact a.ans_idle _ _
    · exact fun _ => rfl

lemma actual (hp : valid p) (hm : 0 < a.c.m) (hb : a.stamp a.c.N ≤ T)
    (ha : ∀ k < a.c.N, a.aligned k) (seed : (a.A T).Seed × a.O.Seed) :
    FiniteEvents a.O (a.A T) T seed ∧
      execute a.O (a.A T) T seed.1 seed.2 = (a.mom a.c.N).x := by
  constructor
  · intro d hd
    obtain ⟨k,hk,_⟩ := a.settles T hp hm hd hb ha seed
    exact ⟨k,hk⟩
  · obtain ⟨k,hk,hx⟩ := a.settles T hp hm le_rfl hb ha seed
    exact (DistributedExecution.execute_eq_terminal a.O (a.A T) T seed k hk).trans (hx rfl)

end Trial

end

end LongTails.Proofs.TimedFeedback
