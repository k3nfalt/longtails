import LongTails.Proofs.FeedbackService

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

def cpu := ((2 * a.c.m : ℕ) : Time) * p.h
def send (i : Fin 2) (k : ℕ) := ((a.msg i k).length : Time) * p.b

def active₀ (k : ℕ) (d t f : Time) (w : Time) : a.Run T :=
  a.scene T d t 1 (running (a.state k) []) (idle (a.state k)) w (T+1)
    (a.busyAt k f) (a.idleAt k) none

def wire₀ (k : ℕ) (d t f : Time) (w : Time) : a.Run T :=
  a.scene T d t 1 (waiting (a.state k) (a.z k 0)) (idle (a.state k)) w (T+1)
    (a.idleAt (k+1)) (a.idleAt k) (a.flight 0 k f)

def active₁ (k : ℕ) (d t f : Time) (w : Time) : a.Run T :=
  a.scene T d t 2 (waiting (a.state k) (a.z k 0)) (running (a.state k) (a.msg 0 k)) (T+1) w
    (a.idleAt (k+1)) (a.busyAt k f) none

def wire₁ (k : ℕ) (d t f : Time) (w : Time) : a.Run T :=
  a.scene T d t 2 (waiting (a.state k) (a.z k 0)) (idle (a.state (k+1))) (T+1) w
    (a.idleAt (k+1)) (a.idleAt (k+1)) (a.flight 1 k f)

def final (k : ℕ) (d t : Time) : a.Run T :=
  a.scene T d t 1 (ready (a.state k)) (idle (a.state k)) (T+1) (T+1)
    (a.idleAt k) (a.idleAt k) none

variable {d t : Time} (k : ℕ)

lemma compute₀ (ht : t ≤ d) :
    step a.O (a.A T) (a.active₀ T k d t t (T+1)) =
      some (a.wire₀ T k d t (t + a.send 0 k) t) := by
  have he : event a.O (a.A T) (a.active₀ T k d t t (T+1)) t =
      some ((0,.computed (a.data 0 k)),a.os (a.idleAt (k+1)) (a.idleAt k) none) := by
    simp only [event,active₀,scene,ans₀,ite_eq_left le_rfl]
  erw [step,ite_eq_right (not_lt.mpr ht),he]
  simp only [active₀,wire₀,scene,A,protocol,react,act,Matrix.cons_val_zero,
    ite_eq_left rfl,change₀,os,O,system,channel,index]
  rfl

lemma deliver₀ (ht : t ≤ d) :
    step a.O (a.A T) (a.wire₀ T k d t t (T+1)) =
      some (a.active₁ T k d t (t + a.cpu) t) := by
  have he : event a.O (a.A T) (a.wire₀ T k d t t (T+1)) t =
      some ((1,.received (a.msg 0 k)),a.os (a.idleAt (k+1)) (a.idleAt k) none) := by
    simp only [event,wire₀,scene,ans_link,ite_eq_left le_rfl,sub_zero]
  erw [step,ite_eq_right (not_lt.mpr ht),he]
  simp only [active₁,wire₀,scene,A,protocol,react,act,Matrix.cons_val_one,Matrix.cons_val_zero,
    change₁,os,O,system,engine]
  rfl

lemma compute₁ (ht : t ≤ d) (ha : a.aligned k) :
    step a.O (a.A T) (a.active₁ T k d t t (T+1)) =
      some (a.wire₁ T k d t (t + a.send 1 k) t) := by
  have he : event a.O (a.A T) (a.active₁ T k d t t (T+1)) t =
      some ((1,.computed (a.data 1 k)),a.os (a.idleAt (k+1)) (a.idleAt (k+1)) none) := by
    simp only [event,active₁,scene,ans₁,ite_eq_left le_rfl]
  erw [step,ite_eq_right (not_lt.mpr ht),he]
  have hz : innovation a.c (a.state k) 1 (a.data 1 k) = a.z k 1 := rfl
  simp only [active₁,wire₁,scene,A,protocol,react,act,Matrix.cons_val_one,Matrix.cons_val_zero,
    ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0),change₁,os,O,system,channel,index,hz,ha.2]
  rfl

lemma deliver₁ (hd : d ≤ T) (ht : t ≤ d) (ha : a.aligned k) :
    step a.O (a.A T) (a.wire₁ T k d t t (T+1)) =
      some (if k+1 < a.c.N then a.active₀ T (k+1) d t (t + a.cpu) t
        else a.final T (k+1) d t) := by
  have he : event a.O (a.A T) (a.wire₁ T k d t t (T+1)) t =
      some ((0,.received (a.msg 1 k)),a.os (a.idleAt (k+1)) (a.idleAt (k+1)) none) := by
    simp only [event,wire₁,scene,ans_link,ite_eq_left le_rfl,sub_self]
  erw [step,ite_eq_right (not_lt.mpr ht),he]
  by_cases hn : k+1 < a.c.N <;>
    simp only [active₀,wire₁,final,scene,A,protocol,react,act,Matrix.cons_val_zero,
      change₀,os,O,system,engine,ha.1,index,hn,ite_true,ite_false,park_time T hd ht] <;> rfl

end Trial

end

end LongTails.Proofs.TimedFeedback
