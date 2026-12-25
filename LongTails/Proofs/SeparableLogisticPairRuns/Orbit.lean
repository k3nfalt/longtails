import LongTails.Proofs.SeparableLogisticPairRuns.Scalar
import LongTails.Proofs.SeparableLogisticPairRuns.Crossing
import Mathlib.Analysis.SpecialFunctions.Exp

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

structure State where
  v : ℝ
  y : ℝ
  z : ℝ

def State.x (w : State) (a : ℝ) := w.y - a * w.v
def State.u (w : State) (a : ℝ) := w.z - 2 * w.y - a * w.v

noncomputable def State.p (w : State) (B a : ℝ) := wt (B * w.x a)
noncomputable def State.q (w : State) (B : ℝ) := wt (B * w.v)
noncomputable def State.r (w : State) (B a : ℝ) := wt (B * w.u a)

structure Frame where
  a : ℝ
  d : ℝ
  s : ℝ

namespace Frame

variable (f : Frame)

def score (w : State) : Fin 3 → ℝ := ![w.v, w.x f.a, w.u f.a]

noncomputable def weight (B : ℝ) (w : State) (i : Fin 3) := wt (B * f.score w i)

noncomputable def next (B : ℝ) (w : State) : State :=
  ⟨w.v + w.q B - f.a * (w.p B f.a + w.r B f.a),
    w.y + f.d * (w.p B f.a - 2 * w.r B f.a), w.z + f.s * w.r B f.a⟩

noncomputable def orbit (B : ℝ) (t : ℕ) : State := (f.next B)^[t] ⟨0, 0, 0⟩

lemma orbit_succ (B : ℝ) (t : ℕ) : f.orbit B (t + 1) = f.next B (f.orbit B t) :=
  Function.iterate_succ_apply' _ _ _

end Frame

abbrev Range := Icc (16/100 : ℝ) (17/100)

structure Plan where
  H : ℝ
  c : ℝ
  B : ℝ
  d : ℝ
  big : 10^200 ≤ H
  high : H ≤ c
  step : H ≤ 10^28 * B
  wide : 4 ≤ d * c
  thin : d ≤ 1/10^20

namespace Plan

variable (F : Plan)

lemma H0 : 0 < F.H := by linarith only [F.big]
lemma c0 : 0 < F.c := F.H0.trans_le F.high
lemma B0 : 0 < F.B := by linarith only [F.H0, F.step]
lemma d0 : 0 < F.d := pos_of_mul_pos_left (by linarith only [F.wide] : 0 < F.d * F.c) F.c0.le

noncomputable def denom (a : ℝ) := F.c - 1 - (1+a)^2 / F.d
noncomputable def S (a : ℝ) := 9 * (1+a)^2 / F.denom a
noncomputable def frame (a : ℝ) : Frame := ⟨a, F.d, F.S a⟩
noncomputable def orb (t : ℕ) (a : ℝ) := (F.frame a).orbit F.B t

lemma orb_succ (t : ℕ) (a : ℝ) :
    F.orb (t+1) a = (F.frame a).next F.B (F.orb t a) := Frame.orbit_succ _ _ _

def Live (a : ℝ) (w : State) := 3/F.H^2 < w.q F.B ∨ 3/F.H^2 < w.p F.B a
def Past (t : ℕ) (a : ℝ) := ∀ i < t, F.Live a (F.orb i a)

variable {a : ℝ}

lemma denom_mem (ha : a ∈ Range) : F.c/2 ≤ F.denom a ∧ F.denom a ≤ F.c := by
  have : (1+a)^2 / F.d ≤ 4*F.c/10 := by
    rw [div_le_iff₀ F.d0]
    nlinarith only [ha.1, ha.2, F.wide]
  unfold denom
  constructor
  · linarith only [this, F.high, F.big]
  · linarith only [div_nonneg (sq_nonneg (1+a)) F.d0.le]

lemma denom_pos (ha : a ∈ Range) : 0 < F.denom a :=
  lt_of_lt_of_le (by linarith only [F.c0]) (F.denom_mem ha).1

lemma S_mem (ha : a ∈ Range) : 10 / F.c ≤ F.S a ∧ F.S a ≤ 30 / F.c := by
  have h := F.denom_mem ha
  unfold S
  rw [div_le_div_iff₀ F.c0 (F.denom_pos ha), div_le_div_iff₀ (F.denom_pos ha) F.c0]
  have lo : 12 ≤ 9 * (1+a)^2 := by nlinarith only [ha.1]
  have hi : 9 * (1+a)^2 ≤ 13 := by nlinarith only [ha.1, ha.2]
  constructor
  · linarith only [h.1, h.2, mul_le_mul_of_nonneg_right lo F.c0.le, F.c0]
  · linarith only [h.1, mul_le_mul_of_nonneg_right hi F.c0.le, F.c0]

lemma S_pos (ha : a ∈ Range) : 0 < F.S a := (div_pos (by norm_num) F.c0).trans_le (F.S_mem ha).1

lemma S_le (ha : a ∈ Range) : F.S a ≤ 1/10^20 :=
  (F.S_mem ha).2.trans ((div_le_iff₀ F.c0).mpr (by linarith only [F.big, F.high]))

lemma cont_S : ContinuousOn F.S Range := by
  unfold S
  apply ContinuousOn.div (by fun_prop) _ fun a h => (F.denom_pos h).ne'
  unfold denom
  fun_prop

lemma wt_cont : Continuous wt := by
  unfold wt
  exact continuous_const.div (by fun_prop) fun _ => by positivity

lemma orb_cont (t : ℕ) :
    ContinuousOn (fun a => (F.orb t a).v) Range ∧
    ContinuousOn (fun a => (F.orb t a).y) Range ∧
    ContinuousOn (fun a => (F.orb t a).z) Range := by
  induction t with
  | zero => exact ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩
  | succ t ih =>
    obtain ⟨v, y, z⟩ := ih
    have s := F.cont_S
    have p : ContinuousOn (fun a => (F.orb t a).p F.B a) Range :=
      wt_cont.comp_continuousOn (by unfold State.x; fun_prop)
    have q : ContinuousOn (fun a => (F.orb t a).q F.B) Range :=
      wt_cont.comp_continuousOn (by fun_prop)
    have r : ContinuousOn (fun a => (F.orb t a).r F.B a) Range :=
      wt_cont.comp_continuousOn (by unfold State.u; fun_prop)
    simp only [orb_succ, Frame.next, frame]
    exact ⟨v.add q |>.sub (continuousOn_id.mul (p.add r)),
      y.add (continuousOn_const.mul (p.sub (continuousOn_const.mul r))), z.add (s.mul r)⟩

end Plan

end LongTails.Proofs.SeparableLogisticPairRuns
