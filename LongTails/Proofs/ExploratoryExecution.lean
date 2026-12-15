import LongTails.Proofs.ExploratoryProgress
import LongTails.Proofs.Execution

open OracleTemplate LongTails.Setups.AdaptiveNormMixture
open LongTails.Algorithms.ExploratoryAcceleration

namespace LongTails.Proofs.ExploratoryAcceleration

open Classical in
lemma execute_steps (p : Public) (g : Vec p.d → Vec p.d)
    (O : Oracle (Vec p.d) (Vec p.d)) (ho : ∀ k seed x, O.answer k (0, x) seed = g x)
    (n : ℕ) (seed : (algorithm p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    execute O (algorithm p) (fun _ => 1 + 2 * n) seed ξ =
      if g 0 = 0 then 0 else ((step g)^[n] (initial p (g 0))).output := by
  rw [execute_eq_of_answer_eq O g (fun k x s => ho k s x), execute_iterate, add_comm,
    Function.iterate_succ_apply, Function.iterate_mul]
  let a := algorithm p
  let one := fun st : a.State => a.update st (g (a.query st).2)
  have h0 : one (a.initial seed) = if g 0 = 0 then none else some (initial p (g 0), none) :=
    rfl
  change a.output ((one^[2])^[n] (one (a.initial seed))) = _
  rw [h0]
  split
  · rename_i h
    have h1 : one none = none := h0.trans (ite_eq_left h)
    have h2 : (one^[2])^[n] none = none :=
      Function.iterate_fixed (Function.iterate_fixed h1 2) n
    rw [h2]
    rfl
  · have h : (one^[2])^[n] (some (initial p (g 0), none)) =
        some ((step g)^[n] (initial p (g 0)), none) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        erw [Function.iterate_succ_apply' (one^[2]), Function.iterate_succ_apply' (step g), ih]
        rfl
    exact congrArg a.output h

end LongTails.Proofs.ExploratoryAcceleration
