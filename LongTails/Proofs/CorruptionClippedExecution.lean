import LongTails.Proofs.CorruptionTranscript
import LongTails.Algorithms.CorruptionClippedSearch

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Algorithms.CorruptionClippedSearch
open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (x : E) (η R : ℝ) (m : ℕ) (O : Oracle E E)

def sites (y : ℕ → E) (i : ℕ) := point x η R m y (i / m)

def record (w : Tape O) : ℕ → ℕ → E
  | 0 => fun _ => 0
  | n+1 =>
    let y := record w n
    Function.update y n (reply O w (sites x η R m y) y n)

def answers (w : Tape O) (i : ℕ) := record x η R m O w (i+1) i

lemma point_congr {y z : ℕ → E} (n : ℕ) (h : ∀ i < n * m, y i = z i) :
    point x η R m y n = point x η R m z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have he : (fun i : Fin m => y (n*m+i.val)) = fun i : Fin m => z (n*m+i.val) :=
      funext fun i => h _ (Nat.add_lt_add_left i.isLt _)
    rw [point, point, ih (fun i hi => h i (by omega)), he]

lemma record_prefix (w : Tape O) (n : ℕ) :
    ∀ i < n, record x η R m O w n i = answers x η R m O w i := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi
    obtain rfl | h := eq_or_ne i n
    · rfl
    rw [record, Function.update_of_ne h]
    exact ih i (by omega)

lemma answers_reply (w : Tape O) (n : ℕ) :
    let y := answers x η R m O w
    y n = reply O w (sites x η R m y) y n := by
  dsimp only
  conv_lhs => unfold answers; rw [record, Function.update_self]
  apply reply_congr O (fun _ _ => rfl) _ (record_prefix x η R m O w n)
  intro i hi
  apply point_congr
  intro j hj
  exact record_prefix x η R m O w n j (hj.trans_le ((Nat.div_mul_le_self i m).trans hi))

lemma execute_method (w : Tape O) (N B : ℕ) (j : Fin (N+1)) (hb : N*m ≤ B) :
    execute O (method x η R m N) (fun _ => B) j w =
      point x η R m (answers x η R m O w) j.val := by
  let y := answers x η R m O w
  let u := fun i => (j, i, record x η R m O w i)
  have hq (i : ℕ) : sites x η R m (record x η R m O w i) i = sites x η R m y i :=
    point_congr x η R m _ (fun t ht =>
      record_prefix x η R m O w i t (ht.trans_le (Nat.div_mul_le_self _ _)))
  have hu (i : ℕ) : record x η R m O w (i+1) = Function.update (record x η R m O w i) i (y i) := by
    have he : y i = reply O w (sites x η R m (record x η R m O w i))
        (record x η R m O w i) i := by
      unfold y answers
      rw [record, Function.update_self]
    rw [he, record]
  rw [execute_transcript O (method x η R m N) j w B u (sites x η R m y) y rfl
    (fun i _ => hq i) (fun i _ => answers_reply x η R m O w i)
    (fun i _ => congrArg (fun a => (j, i+1, a)) (hu i))]
  exact point_congr x η R m _ fun i hi => record_prefix x η R m O w B i
    (hi.trans_le ((Nat.mul_le_mul_right m (Nat.le_of_lt_succ j.isLt)).trans hb))

lemma record_congr {w w' : Tape O} (n : ℕ) (hw : ∀ i < n, w i = w' i) :
    record x η R m O w n = record x η R m O w' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [record, record, ih (fun i hi => hw i (by omega))]
    exact congrArg _ (reply_congr O (fun i hi => hw i (by omega))
      (fun _ _ => rfl) (fun _ _ => rfl))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma point_meas (n : ℕ) : Measurable (fun y => point x η R m y n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hb : Measurable (fun y : ℕ → E => batch R (fun i : Fin m => y (n*m+i.val))) :=
      (Finset.measurable_sum _ fun i _ => (measurable_clip R).comp
        (measurable_pi_apply (n*m+i.val))).const_smul _
    exact ih.sub ((hb.norm.inv.smul hb).const_smul _)

variable {g : E → ℝ → E} {p : Measure ℝ} {ξ : ℕ → Tape O → ℝ} {k : ℕ}
  (hs : Stream O g p ξ k)

include hs in
lemma record_meas (n : ℕ) : Measurable (fun w => record x η R m O w n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hq := Measurable.of_eval (fun i : ℕ => (point_meas x η R m (i/m)).comp ih)
    have hr := (hs.meas n).comp (measurable_id.prodMk (hq.prodMk ih))
    apply Measurable.of_eval
    intro i
    by_cases hi : i = n
    · subst i
      simp only [record, Function.update_self]
      exact hr
    simp only [record, Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp ih

include hs in
lemma answers_meas : Measurable (answers x η R m O) :=
  Measurable.of_eval (fun i => (measurable_pi_apply i).comp (record_meas x η R m O hs (i+1)))

include hs in
lemma point_indep (t : ℕ) :
    ProbabilityTheory.IndepFun (fun w => point x η R m (answers x η R m O w) t)
      (fun w => fun i : Fin m => ξ (t*m+i.val) w) (O.law : Measure _) := by
  let w0 : Tape O := (nonempty_of_isProbabilityMeasure (O.law : Measure _)).some
  let extend (a : (i : Fin (t*m)) → O.Seed i) : Tape O :=
    fun i => if h : i < t*m then a ⟨i,h⟩ else w0 i
  have hm : Measurable extend := by
    apply Measurable.of_eval
    intro i
    unfold extend
    split <;> first | exact measurable_const | exact measurable_pi_apply _
  have he : (fun w => point x η R m (answers x η R m O w) t) =
      (fun a => point x η R m (record x η R m O (extend a) (t*m)) t) ∘
        (fun w : Tape O => fun i : Fin (t*m) => w i) := by
    funext w
    dsimp only [Function.comp_apply]
    rw [record_congr x η R m O (w' := w) (t*m) (fun i hi => by simp [extend, hi])]
    exact (point_congr x η R m t (record_prefix x η R m O w (t*m))).symm
  rw [he]
  exact (hs.fresh (t*m)).comp ((point_meas x η R m t).comp
    ((record_meas x η R m O hs (t*m)).comp hm))
    (show Measurable (fun a : ℕ → ℝ => fun i : Fin m => a i) by fun_prop)

end

end LongTails.Proofs.CorruptionClippedSearch
