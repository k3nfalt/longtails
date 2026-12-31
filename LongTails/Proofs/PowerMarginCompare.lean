import LongTails.Proofs.PowerMarginRound
import LongTails.Proofs.PowerMarginMixture

open MeasureTheory OracleTemplate Finset Real
open scoped unitInterval RealInnerProductSpace
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPolicy

open PowerMarginPrefix PowerMarginLink PowerMarginPayout PowerMarginExecution
  DuelingTestingExecution DuelingBinaryTesting

variable {d n : ℕ} {p : Params}

variable {f : Point p.d → ℝ} {r : ℝ} {T U : Tree n p.d}

def Span (p : Params) (f : Point p.d → ℝ) :=
  ∀ x y : Ball p.d, |f x.val-f y.val| ≤ p.ρ

lemma lip (hf : LipschitzOnWith p.G f (Ball p.d)) {x y : Ball p.d}
    (h : dist x.val y.val ≤ r) :
    |f x.val-f y.val| ≤ p.G*r := by
  rw [←Real.dist_eq]
  exact (hf.dist_le_mul _ x.property _ y.property).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

lemma close_chance (hp : parameterRange p) (hψ : Transfer p (power p))
    (hf : LipschitzOnWith p.G f (Ball p.d)) (hs : Span p f) (h : Close T U r)
    (i : Fin n) (t : Tape n) (o : Bool) :
    |(model T (chance hψ f)).p i t o - (model U (chance hψ f)).p i t o| ≤
      p.κ*(2*(p.G:ℝ)*r)^min p.β 1 := by
  have hh := power_continuity hp (hs (T.ask i t).1 (T.ask i t).2)
    (hs (U.ask i t).1 (U.ask i t).2) (h:=2*(p.G:ℝ)*r) (by
      rw [sub_sub_sub_comm]
      apply (abs_sub _ _).trans
      linarith only [lip hf (x:=(T.ask i t).1) (y:=(U.ask i t).1) (h.1 i t).1,
        lip hf (x:=(T.ask i t).2) (y:=(U.ask i t).2) (h.1 i t).2])
  cases o <;> simp only [model,chance,ite_true,Bool.false_eq_true,ite_false] <;>
    rw [abs_le] <;> constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2]

noncomputable def loss (f : Point d → ℝ) (u x : Ball d) := f x.val-f u.val

lemma compare (hp : parameterRange p) (hψ : Transfer p (power p))
    (hf : LipschitzOnWith p.G f (Ball p.d)) (hs : Span p f) (h : Close T U r)
    (hr : 2*(p.κ*(2*(p.G:ℝ)*r)^min p.β 1)*n*p.ρ + p.G*r ≤ p.ε) (u : Ball p.d) :
    gain T (chance hψ f) (loss f u) ≤ gain U (chance hψ f) (loss f u) + p.ε := by
  exact (Trial.value _ _ (close_chance hp hψ hf hs h) (fun t => hs (T.out t) u)
    (fun t => show |f (T.out t).val-f u.val-(f (U.out t).val-f u.val)| ≤ p.G*r by
      rw [sub_sub_sub_cancel_right]; exact lip hf (x:=T.out t) (y:=U.out t) (h.2 t))
    hp.2.2.2.2.1.1.le).trans (add_le_add le_rfl hr)

end LongTails.Proofs.PowerMarginPolicy
