import LongTails.Proofs.FeedbackFilter
import LongTails.Proofs.FeedbackRate

open DistributedTemplate
open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.TimedErrorFeedback
open LongTails.Algorithms.FeedbackPackets
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

noncomputable section

structure Trial (p : Params) where
  c : Config
  g : Duo (Point p → Point p)
  r : Residual p

namespace Trial

variable {p : Params} (a : Trial p)

def codes (w : Frame p) (xs : List (Point p)) : Duo (Code p.d) :=
  fun i => innovation a.c w i (readings (a.g i) (a.r i) xs (request a.c w))

def roll : ℕ → Frame p × List (Point p)
  | 0 => (start p, [])
  | k + 1 =>
    let (w,xs) := roll k
    (next a.c w (a.codes w xs), extend xs (center w.a) (2*a.c.m))

def state (k : ℕ) := (a.roll k).1
def history (k : ℕ) := (a.roll k).2
def z (k : ℕ) := a.codes (a.state k) (a.history k)
def mom (k : ℕ) := (a.state k).a
def y (k : ℕ) := center (a.mom k)
def v (i : Fin 2) (k : ℕ) := (a.state k).v i
def err (i : Fin 2) (k : ℕ) :=
  truth a.c.m (a.g i) (a.history k) - (a.state k).Q i

def G (x : Point p) := a.g 0 x + a.g 1 x
def E (k : ℕ) := a.err 0 k + a.err 1 k
def data (i : Fin 2) (k : ℕ) :=
  readings (a.g i) (a.r i) (a.history k) (request a.c (a.state k))
def msg (i : Fin 2) (k : ℕ) := wire (bound p a.c) k (a.z k i)
def bits (k : ℕ) := (a.msg 0 k).length + (a.msg 1 k).length

lemma next_state (k : ℕ) : a.state (k+1) = next a.c (a.state k) (a.z k) := rfl

lemma next_history (k : ℕ) :
    a.history (k+1) = extend (a.history k) (a.y k) (2*a.c.m) := rfl

lemma history_length (k : ℕ) : (a.history k).length = 2*a.c.m*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [next_history, extend, ih, Nat.mul_succ, add_comm]

lemma index (k : ℕ) : (a.state k).a.k = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

lemma err_zero (i : Fin 2) : a.err i 0 = 0 := by
  change truth a.c.m (a.g i) [] - 0 = 0
  simp [truth, total]

lemma E_zero : a.E 0 = 0 := by simp [E, err_zero]

lemma diff (i : Fin 2) (k : ℕ) :
    a.v i (k+1) - a.v i k = liftCode (spacing a.c k) (a.z k i) := by
  change a.v i k + liftCode (spacing a.c (a.state k).a.k) (a.z k i) - a.v i k = _
  rw [index, add_sub_cancel_left]

lemma velocity (hm : 0 < a.c.m) (i : Fin 2) (k : ℕ) :
    a.v i (k+1) = a.g i (a.y k) + a.err i k - a.err i (k+1) := by
  rw [err, err, next_history, truth_succ hm]
  change a.v i (k+1) = _ + (_ - _) - (_ + _ - ((a.state k).Q i + a.v i (k+1)))
  abel

lemma evolution (hm : 0 < a.c.m) (k : ℕ) :
    a.mom (k+1) = advance p.L (a.mom k) (a.G (center (a.mom k)) + a.E k - a.E (k+1)) := by
  change advance p.L (a.mom k) (a.v 0 (k+1) + a.v 1 (k+1)) = _
  rw [velocity a hm, velocity a hm]
  unfold G E y
  congr 1
  abel

lemma error_step (hm : 0 < a.c.m) (hs : 0 < a.c.s) (i : Fin 2) (k : ℕ) :
    let m : ℝ := a.c.m
    4 * m ^ 3 * ‖a.err i (k+1)‖ ^ 2 ≤
      20 * (energy (a.r i) (a.history (k+1)) - energy (a.r i) (a.history k)) +
      8 * m ^ 3 * p.d * (spacing a.c k) ^ 2 := by
  let H := estimate a.c.m (a.data i k)
  let X := H - (a.state k).Q i - a.v i k
  let T := truth a.c.m (a.g i) (a.history (k+1))
  have hf : 4 * (a.c.m : ℝ) ^ 3 * ‖T-H‖ ^ 2 ≤
      10 * (energy (a.r i) (a.history (k+1)) - energy (a.r i) (a.history k)) :=
    filtered hm (a.g i) (a.r i) (a.history k) (a.y k)
  have hc : a.z k i = quant (spacing a.c k) X := by
    change quant (spacing a.c (a.state k).a.k) X = _
    rw [index]
  have hr : ‖H - (a.state (k+1)).Q i‖ ^ 2 ≤ p.d * (spacing a.c k) ^ 2 := by
    have eq : H - (a.state (k+1)).Q i = X - liftCode (spacing a.c k) (quant (spacing a.c k) X) := by
      rw [← hc, ← diff]
      change H - ((a.state k).Q i + a.v i (k+1)) = _
      unfold X
      abel
    rw [eq]
    exact round_error (by unfold spacing; positivity) _
  have h := square_add (T-H) (H - (a.state (k+1)).Q i)
  rw [sub_add_sub_cancel] at h
  dsimp only
  change 4 * _ * ‖T - (a.state (k+1)).Q i‖ ^ 2 ≤ _
  linarith only [hf, mul_le_mul_of_nonneg_left h
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) a.c.m) 3),
    mul_le_mul_of_nonneg_left hr (pow_nonneg (Nat.cast_nonneg (α := ℝ) a.c.m) 3)]

end Trial

end

end LongTails.Proofs.TimedFeedback
