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

def boot (d : Time) : a.Run T := a.scene T d 0 0 (ready (a.state 0)) (idle (a.state 0))
    0 0 (a.idleAt 0) (a.idleAt 0) none

lemma boot_eq (d : Time) (seed : (a.A T).Seed × a.O.Seed) :
    initial a.O (a.A T) d seed = a.boot T d := by
  have h : (a.A T).initial 0 seed.1 = ready (a.state 0) := rfl
  have g : (a.A T).initial 1 seed.1 = idle (a.state 0) := rfl
  unfold initial boot scene Oracle.initial os
  rw [pair (fun v => (a.A T).initial v seed.1), pair (fun _ : Fin 2 => (0 : Time)),
    pair (fun v => a.O.computation.initial v seed.2),h,g]
  rfl

def launched (d : Time) : a.Run T :=
  if 0 < a.c.N then
    a.scene T d 0 1 (running (a.state 0) []) (idle (a.state 0)) 0 0
      (a.busyAt 0 (((2*a.c.m : ℕ) : Time) * p.h)) (a.idleAt 0) none
  else a.scene T d 0 1 (ready (a.state 0)) (idle (a.state 0)) (T+1) 0
    (a.idleAt 0) (a.idleAt 0) none

lemma begin_step (d : Time) :
    step a.O (a.A T) (a.boot T d) = some (a.launched T d) := by
  have he : event a.O (a.A T) (a.boot T d) 0 =
      some ((0,.wake),a.os (a.idleAt 0) (a.idleAt 0) none) := by
    simp [event,boot,scene,ans_idle,show List.finRange 2 = [0,1] by rfl]
  erw [step,ite_eq_right (not_lt.mpr (show (0 : Time) ≤ d from zero_le)),he]
  by_cases hn : 0 < a.c.N <;>
    simp only [boot,launched,scene,A,protocol,react,act,Matrix.cons_val_zero,
      change₀,os,O,system,engine,index,hn,ite_true,ite_false,
      max_eq_right (show 0 ≤ T+1 from zero_le),
      zero_add] <;> rfl

end Trial

end

end LongTails.Proofs.TimedFeedback
