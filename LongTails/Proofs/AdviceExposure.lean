import LongTails.Proofs.AdviceClock
import Mathlib.Probability.Independence.InfinitePi

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

open MeasureTheory

def work (p : Params) : ℕ → ℕ
  | 0 => 0
  | t+1 => work p t + if usable p t then 1 else 0

lemma work_le (p : Params) (T : ℕ) :
    work p T ≤ 2 * (clock p T).k * size p.data (clock p T).k := by
  let b := size p.data (clock p T).k
  suffices hh : ∀ t ≤ T, work p t ≤ (stepNo (clock p t) - 1) * b + (clock p t).r by
    have H := hh T le_rfl
    have hj := (sound p T).stage
    have hr : (clock p T).r < b := (sound p T).count
    have hmul := Nat.mul_le_mul_right b (show stepNo (clock p T) - 1 + 1 ≤
        2 * (clock p T).k by unfold stepNo; omega)
    rw [Nat.add_mul, one_mul] at hmul
    exact (H.trans (Nat.add_le_add_left hr.le _)).trans hmul
  intro t
  induction t with
  | zero => intro; rw [work]; omega
  | succ t ih =>
    intro h
    have ht := Nat.le_of_succ_le h
    have hprev := ih ht
    have hs := sound p t
    have hb : (clock p t).r < b := hs.count.trans_le (size_mono p.data (phase_mono p ht))
    have hj := hs.stage
    have hnext : work p t + 1 ≤ stepNo (clock p t) * b := by
      conv_rhs => rw [show stepNo (clock p t) = stepNo (clock p t) - 1 + 1 by
        unfold stepNo; omega, Nat.add_mul, one_mul]
      omega
    rw [clock_succ, work]
    by_cases hu : usable p t
    · have huse : (clock p t).born ≤ t - (p.delay t).val := hu
      simp only [tick, hu, huse, ↓reduceIte]
      split
      · unfold stepNo at hprev ⊢
        dsimp only
        omega
      next hlast =>
        have he : stepNo (close (clock p t) t) - 1 = stepNo (clock p t) := by
          unfold close stepNo
          split <;> dsimp only <;> omega
        rw [he]
        exact hnext.trans (Nat.le_add_right _ _)
    · have huse : ¬ (clock p t).born ≤ t - (p.delay t).val := hu
      simpa only [tick, hu, huse, ↓reduceIte, Nat.add_zero] using hprev

def hitsBefore (p : Params) {b : ℕ} (z : ℕ → Fin b) : ℕ → ℕ
  | 0 => 0
  | t+1 => hitsBefore p z t + if usable p t ∧ (z t).val = 0 then 1 else 0

def level (p : Params) {b : ℕ} (z : ℕ → Fin b) (t : ℕ) :=
  stepNo (clock p t) + hitsBefore p z t

lemma hits_mono (p : Params) {b : ℕ} (z : ℕ → Fin b) : Monotone (hitsBefore p z) :=
  monotone_nat_of_le_succ (fun t => by rw [hitsBefore]; exact Nat.le_add_right _ _)

lemma level_mono (p : Params) {b : ℕ} (z : ℕ → Fin b) : Monotone (level p z) :=
  fun _ _ h => Nat.add_le_add (step_mono p h) (hits_mono p z h)

lemma level_gain (p : Params) {b : ℕ} (z : ℕ → Fin b) (t : ℕ) (hz : (z t).val = 0) :
    level p z (t - (p.delay t).val) < level p z (t+1) := by
  have hs := Nat.sub_le t (p.delay t).val
  have ht := step_mono p hs
  have hnext := (tick_mono p t).2.1
  have hmono := hits_mono p z hs
  by_cases hu : usable p t
  · unfold level
    rw [hitsBefore, ite_eq_left ⟨hu, hz⟩]
    dsimp only at ht
    omega
  · have hne : stepNo (clock p (t - (p.delay t).val)) ≠ stepNo (clock p t) := by
      intro he
      exact hu ((unchanged p hs he).1.ge.trans (sound p _).age)
    exact Nat.add_lt_add_of_lt_of_le ((lt_of_le_of_ne ht hne).trans_le hnext)
      (hmono.trans (hits_mono p z (Nat.le_succ t)))

end

end LongTails.Proofs.ScheduleAdvice
