import LongTails.Proofs.PowerMarginVariation
import LongTails.Proofs.PowerMarginExecution

open MeasureTheory OracleTemplate Finset Real
open scoped unitInterval RealInnerProductSpace
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPolicy

open PowerMarginPrefix PowerMarginLink PowerMarginPayout PowerMarginExecution
  DuelingTestingExecution DuelingBinaryTesting

variable {d n : ℕ} {p : Params}

structure Tree (n d : ℕ) where
  ask : Fin n → Tape n → Ball d × Ball d
  online : ∀ i : Fin n, Past i (ask i)
  out : Tape n → Ball d

abbrev Proc (d : ℕ) := Algorithm (Ball d × Ball d) Bool (Ball d)

variable (A : Proc d)

noncomputable def state (s : A.Seed) (t : Tape n) : ℕ → A.State
  | 0 => A.initial s
  | k+1 => if h : k < n then A.update (state s t k) (t ⟨k,h⟩) else state s t k

lemma known (s : A.Seed) (k : ℕ) : Past k (fun t : Tape n => state A s t k) := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro t u he
    simp only [state,ih t u (he.mono (Nat.le_succ _))]
    split
    · rw [he _ (Nat.lt_succ_self k)]
    rfl

noncomputable def tree (n : ℕ) (s : A.Seed) : Tree n d where
  ask i t := (A.query (state A s t i)).2
  online i t u he := congrArg (fun y => (A.query y).2) (known A s i t u he)
  out t := A.output (state A s t n)

noncomputable def model (D : Tree n d) (p : Ball d × Ball d → I) : Trial n where
  p i t o := if o then (p (D.ask i t) : ℝ) else 1-(p (D.ask i t) : ℝ)
  nonneg i t o := by
    split
    · exact (p _).property.1
    exact sub_nonneg.mpr (p _).property.2
  sum _ _ := by simp
  known i t u he := by dsimp only; rw [D.online _ _ _ he]

noncomputable def gain (D : Tree n d) (p : Ball d × Ball d → I) (g : Ball d → ℝ) :=
  ∑ t, (model D p).mass n t * g (D.out t)

lemma backwards (p : Ball d × Ball d → I) (g : Ball d → ℝ) (s : A.Seed)
    (k : ℕ) (hk : k ≤ n) :
    let T := model (tree A n s) p
    let f := payoff A.update (fun y => (p (A.query y).2 : ℝ)) (fun y => g (A.output y))
    (∑ t, T.mass k t * f (n-k) (state A s t k)) = f n (A.initial s) := by
  intro T f
  induction k with
  | zero =>
    simp only [state,tsub_zero,←sum_mul,T.total _ hk,one_mul]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    let a := fun t : Tape n => fun o => f (n-(k+1)) (A.update (state A s t k) o)
    have ha : Past i a := by
      intro t u he
      exact congrArg (fun y o => f (n-(k+1)) (A.update y o)) (known A s k t u he)
    have hx (t : Tape n) : f (n-(k+1)) (state A s t (k+1)) = a t (t i) := by
      rw [state,dite_eq_left (show k < n by omega)]
    simp_rw [hx]
    rw [T.mean i a ha,← ih (by omega)]
    apply sum_congr rfl
    intro t _
    rw [show n-k = n-(k+1)+1 by omega]
    rfl

lemma integral (p : Ball d × Ball d → I) (g : Ball d → ℝ) {b : ℝ}
    (hg : ∀ y, |g y| ≤ b) (s : A.Seed) :
    (∫ ξ : ℕ → I, g (execute (oracle p) A (fun _ => n) s ξ) ∂(uniforms : Measure _)) =
      gain (tree A n s) p g := by
  rw [payment A p g hg n s]
  simpa only [gain,tsub_self,payoff,tree] using (backwards (n:=n) A p g s n le_rfl).symm

end LongTails.Proofs.PowerMarginPolicy
