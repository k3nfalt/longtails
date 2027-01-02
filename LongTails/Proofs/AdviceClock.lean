import LongTails.Algorithms.ScheduleAdvice
import Mathlib.Tactic.GCongr

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

def clock (p : Params) : ℕ → Clock
  | 0 => start
  | t+1 => tick p.data (clock p t) t (p.delay t).val

lemma clock_succ (p : Params) (t : ℕ) :
    clock p (t+1) = tick p.data (clock p t) t (p.delay t).val := rfl

def stepNo (c : Clock) := c.k + c.j

def usable (p : Params) (t : ℕ) : Prop :=
  (clock p t).born ≤ t - (p.delay t).val

instance (p : Params) (t : ℕ) : Decidable (usable p t) := Nat.decLe _ _

structure Sound (q : Data) (c : Clock) (t : ℕ) : Prop where
  phase : c.k = 1 ∨ c.k = 2 * (c.k / 2)
  stage : c.j < c.k
  count : c.r < size q c.k
  age : c.born ≤ t
  budget : stepNo c ≤ t + 1

lemma size_pos (q : Data) (k : ℕ) : 0 < size q k := Nat.succ_pos _

lemma size_mono (q : Data) : Monotone (size q) := by
  intro i j h
  unfold size
  have hc : (i : ℝ) ≤ j := by exact_mod_cast h
  exact Nat.add_le_add_right (Nat.floor_mono (by gcongr)) _

lemma sound (p : Params) (t : ℕ) : Sound p.data (clock p t) t := by
  induction t with
  | zero =>
    exact ⟨Or.inl rfl, Nat.zero_lt_one, size_pos _ _, le_rfl, le_rfl⟩
  | succ t ih =>
    rw [clock]
    obtain ⟨h, hj, hr, ht, hb⟩ := ih
    unfold stepNo at hb
    unfold tick close
    split_ifs <;> constructor <;> (try dsimp only [stepNo]) <;> first | apply size_pos | assumption | omega

lemma tick_mono (p : Params) (t : ℕ) :
    (clock p t).k ≤ (clock p (t+1)).k ∧
    stepNo (clock p t) ≤ stepNo (clock p (t+1)) ∧
    (clock p t).born ≤ (clock p (t+1)).born ∧
    (stepNo (clock p t) = stepNo (clock p (t+1)) →
      (clock p t).born = (clock p (t+1)).born ∧
      (clock p t).k = (clock p (t+1)).k ∧
      (clock p t).j = (clock p (t+1)).j ∧
      (clock p t).r ≤ (clock p (t+1)).r) := by
  have hj := (sound p t).stage
  have ht := (sound p t).age
  rw [clock_succ p t]
  unfold tick close stepNo
  split_ifs <;> (try dsimp only) <;> omega

lemma phase_mono (p : Params) : Monotone (fun t => (clock p t).k) :=
  monotone_nat_of_le_succ (fun t => (tick_mono p t).1)

lemma step_mono (p : Params) : Monotone (fun t => stepNo (clock p t)) :=
  monotone_nat_of_le_succ (fun t => (tick_mono p t).2.1)

lemma born_mono (p : Params) : Monotone (fun t => (clock p t).born) :=
  monotone_nat_of_le_succ (fun t => (tick_mono p t).2.2.1)

lemma unchanged (p : Params) {s t : ℕ} (h : s ≤ t)
    (e : stepNo (clock p s) = stepNo (clock p t)) :
    (clock p s).born = (clock p t).born ∧
    (clock p s).k = (clock p t).k ∧ (clock p s).j = (clock p t).j ∧
    (clock p s).r ≤ (clock p t).r := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨rfl, rfl, rfl, le_rfl⟩
  | succ t h ih =>
    have e' := le_antisymm (step_mono p h) ((tick_mono p t).2.1.trans e.ge)
    obtain ⟨hb,hk,hj,hr⟩ := ih e'
    obtain ⟨hb',hk',hj',hr'⟩ := (tick_mono p t).2.2.2 (e'.symm.trans e)
    exact ⟨hb.trans hb', hk.trans hk', hj.trans hj', hr.trans hr'⟩

lemma born_same (p : Params) {s t : ℕ} (h : s ≤ t) (h' : (clock p t).born ≤ s) :
    stepNo (clock p s) = stepNo (clock p t) := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    rw [ih ((born_mono p (Nat.le_succ t)).trans h')]
    rw [clock_succ p t] at h' ⊢
    unfold tick close at h' ⊢
    split_ifs at h' ⊢ <;> first | rfl | (simp only at h'; omega)

lemma used_before (p : Params) {s t : ℕ} (h : s < t) (hu : usable p s)
    (e : stepNo (clock p s) = stepNo (clock p t)) :
    (clock p s).r < (clock p t).r := by
  have he := le_antisymm (step_mono p h) (e.ge.trans (tick_mono p s).2.1)
  have he' := e.trans he.symm
  apply lt_of_lt_of_le _ (unchanged p h he).2.2.2
  have hj := (sound p s).stage
  change stepNo (clock p s) = stepNo (clock p (s+1)) at he'
  change (clock p s).r < (clock p (s+1)).r
  rw [clock_succ p s] at he' ⊢
  unfold usable at hu
  simp only [tick, hu, ↓reduceIte, close, stepNo] at he' ⊢
  split_ifs at he' ⊢ <;> (try dsimp only at he' ⊢) <;> omega

def Controls (p : Params) (t k j : ℕ) : Prop :=
  ∀ i < j, ∀ r < size p.data k, ∃ s < t,
    usable p s ∧ (clock p s).k = k ∧ (clock p s).j = i ∧ (clock p s).r = r

lemma controls (p : Params) (t : ℕ) :
    let c := clock p t
    Controls p t (c.k / 2) (c.k / 2) ∧ Controls p t c.k c.j ∧
    ∀ r < c.r, ∃ s < t, usable p s ∧ (clock p s).k = c.k ∧
      (clock p s).j = c.j ∧ (clock p s).r = r := by
  have extend {t k j : ℕ} (h : Controls p t k j) : Controls p (t+1) k j := by
    intro i hi r hr
    obtain ⟨s, hs, hrest⟩ := h i hi r hr
    exact ⟨s, by omega, hrest⟩
  induction t with
  | zero => simp [Controls, clock, start]
  | succ t ih =>
    dsimp only at ih ⊢
    obtain ⟨a,b,c⟩ := ih
    rw [clock_succ p t]
    unfold tick
    by_cases hu : usable p t
    · rw [ite_eq_left (show (clock p t).born ≤ t - (p.delay t).val from hu)]
      have add : ∀ r ≤ (clock p t).r, ∃ s < t+1,
          usable p s ∧ (clock p s).k = (clock p t).k ∧
          (clock p s).j = (clock p t).j ∧ (clock p s).r = r := by
        intro r hr
        rcases lt_or_eq_of_le hr with hr' | rfl
        · obtain ⟨s, hs, hrest⟩ := c r hr'
          exact ⟨s, by omega, hrest⟩
        · exact ⟨t, by omega, hu, rfl, rfl, rfl⟩
      split
      · exact ⟨extend a, extend b, fun r hr => add r (Nat.le_of_lt_succ hr)⟩
      next h =>
        have full : Controls p (t+1) (clock p t).k ((clock p t).j+1) := by
          intro i hi r hr
          rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hi' | rfl
          · exact extend b i hi' r hr
          · exact add r (by omega)
        unfold close
        split
        · exact ⟨extend a, full, fun _ h => (Nat.not_lt_zero _ h).elim⟩
        next h' =>
          have hj := (sound p t).stage
          rw [show (clock p t).j+1 = (clock p t).k by omega] at full
          dsimp only
          rw [show 2 * (clock p t).k / 2 = (clock p t).k by omega]
          exact ⟨full, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · rw [ite_eq_right (show ¬ (clock p t).born ≤ t - (p.delay t).val from hu)]
      refine ⟨extend a, extend b, ?_⟩
      intro r hr
      obtain ⟨s, hs, hrest⟩ := c r hr
      exact ⟨s, by omega, hrest⟩

end

end LongTails.Proofs.ScheduleAdvice
