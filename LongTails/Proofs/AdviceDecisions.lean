import LongTails.Algorithms.ScheduleAdvice
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

open MeasureTheory

variable {q : Data}

lemma measurable_play (k j : ℕ) :
    Measurable (fun G : Tape q => play G k j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have hv : Measurable (fun G : Tape q => avg G k j) := by
      unfold avg
      fun_prop
    have hy : Measurable (fun G : Tape q =>
        Gradient.acceleratedQuery (j, play G k j)) := by
      dsimp only [Gradient.acceleratedQuery]
      apply Measurable.fun_add
      · apply Measurable.fun_const_smul; exact ih.fst
      · apply Measurable.fun_const_smul; exact ih.snd
    simp only [play]
    exact (hy.fun_sub (hv.fun_const_smul (_ : ℝ))).prodMk
      (ih.snd.fun_sub (hv.fun_const_smul (_ : ℝ)))

def decisions (s : State q) : Point q × Point q :=
  (probe s.2.2 s.2.1, report s.2.2 s.2.1)

lemma decisions_fixed {X : Type} [MeasurableSpace X] (n t : ℕ) (c : Clock)
    (G : X → Tape q) (hG : Measurable G) (a : Fin n → ℕ)
    (v : X → Fin n → Point q) (hv : Measurable v) :
    Measurable (fun x => decisions
      ((List.ofFn fun i => (a i, v x i)).foldl advance (t, c, G x))) := by
  induction n generalizing t c G with
  | zero =>
    simp only [List.ofFn_zero, List.foldl_nil, decisions, probe, report]
    have h := (measurable_play c.k c.j).comp hG
    have ho : Measurable (fun x => report (G x) c) := by
      unfold report
      by_cases he : c.k ≤ 6
      · simp only [he, ↓reduceIte]
        exact measurable_const
      · simp only [he, ↓reduceIte]
        exact ((measurable_play _ _).comp hG).fst
    refine Measurable.prodMk ?_ ho
    dsimp only [Gradient.acceleratedQuery]
    apply Measurable.fun_add
    · apply Measurable.fun_const_smul; exact h.fst
    · apply Measurable.fun_const_smul; exact h.snd
  | succ n ih =>
    simp only [List.ofFn_succ, List.foldl_cons, advance]
    have hm : Measurable (fun x => record (G x) c t (a 0, v x 0)) := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun r => ?_
      by_cases he : c.born ≤ t - a 0 ∧ c.k + c.j = i ∧ c.r = r <;>
        simp only [record, he, ↓reduceIte]
      · exact (measurable_pi_apply 0).comp hv
      · exact (measurable_pi_apply r).comp ((measurable_pi_apply i).comp hG)
    exact ih (t+1) (tick q c t (a 0)) _ hm (fun i => a i.succ)
      (fun x i => v x i.succ) (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hv)

lemma decisions_meas (q : Data) (n : ℕ) :
    Measurable (fun z : Unit × (Fin n → Reply q) =>
      decisions ((List.ofFn z.2).foldl advance (0, start, 0))) := by
  let F : (Fin n → ℕ) × (Fin n → Point q) → Point q × Point q :=
    fun z => decisions
      ((List.ofFn fun i => (z.1 i, z.2 i)).foldl advance (0, start, 0))
  have h : Measurable F := by
    apply measurable_from_prod_countable_right
    intro a
    exact decisions_fixed n 0 start (fun _ => 0) measurable_const a _ measurable_id
  have split : Measurable (fun z : Unit × (Fin n → Reply q) =>
      ((fun i => (z.2 i).1), (fun i => (z.2 i).2))) :=
    (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).fst).prodMk
      (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).snd)
  have hm := h.comp split
  simp only [Function.comp_def, F] at hm
  exact hm

lemma method_allowed (q : Data) : measurableMethod (method q) := by
  unfold measurableMethod
  intro n
  dsimp only [method]
  have h := decisions_meas q n
  dsimp only [decisions] at h
  exact h

end

end LongTails.Proofs.ScheduleAdvice
