import LongTails.Proofs.PowerMarginChart
import LongTails.Proofs.PowerMarginRegistry
import LongTails.Proofs.PowerMarginTerrain

open Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRequest

open PowerMarginPrefix PowerMarginArray PowerMarginHash PowerMarginReport
  PowerMarginLogBook PowerMarginRegistry PowerMarginExposure PowerMarginTerrain PowerMarginValley

variable {d n : ℕ} {τ : ℝ}

structure Request (n d : ℕ) where
  x : Fin n → Tape n → Bool → Entry d
  past : ∀ i : Fin n, Past i (x i)
  small : ∀ i t o, ‖(x i t o).1‖ ≤ 1

namespace Request

variable (Q : Request n d) (A : Space d →L[ℝ] Space d)

def loc (i : Fin n) (o : Bool) : Fin (2*n+1) :=
  ⟨2*i.val+1+o.toNat,by cases o <;> simp; omega⟩

def book (t : Tape n) (j : Fin (2*n+1)) :=
  if _h : j.val = 0 then (0 : Entry d)
  else Q.x ⟨(j.val-1)/2,by omega⟩ t (decide ((j.val-1)%2 = 1))

lemma get (i : Fin n) (t : Tape n) (o : Bool) :
    Q.book t (loc i o) = Q.x i t o := by
  unfold book loc
  cases o <;> simp [Nat.mul_add_div]

lemma short (t : Tape n) (j : Fin (2*n+1)) : ‖(Q.book t j).1‖ ≤ 1 := by
  unfold book
  split
  · simp
  exact Q.small _ _ _

lemma online {i : Fin n} {t u : Tape n} (he : Same i t u) {j : Fin (2*n+1)}
    (hj : j.val ≤ 2*i.val+2) : Q.book t j = Q.book u j := by
  unfold book
  split
  · rfl
  exact congrFun (Q.past _ t u (he.mono (by dsimp; omega))) _

def time (k : ℕ) := if k = 0 then 0 else 2*k+1

lemma moment (i : Fin n) (o : Bool) :
    (loc i o).val+1 ≤ time (i.val+1) := by
  cases o <;> simp [loc,time]; omega

noncomputable def panel (τ : ℝ) : Screen n (Space d) where
  P t k := cold A (history (keep A τ ∘ Q.book t) (time k))
  mono t _ _ h := longer _ (by unfold time; split_ifs <;> omega)
  first t := by simp [time,history,cold,PowerMarginExposure.record,encode,live]
  known i t u he := by
    apply congrArg (cold A)
    refine prefix_equal _ (fun j hj => ?_)
    simp only [Function.comp_apply]
    rw [Q.online he (by unfold time at hj; split at hj <;> omega)]

noncomputable def chart (ht : 0 < τ) : Chart n (2*n+1) d (1024*τ) where
  path t := path A τ (Q.book t) (Q.short t)
  P := Q.panel A τ
  loc := loc
  mask i t o := cutoff (offset A τ (Q.x i t o))
  hl := by positivity
  unit _ _ _ := unit_cap _
  start t := by simp [path,book,keep]
  stable t := stable A ht _ _
  online i t u he o j hj := by
    have hk : j.val ≤ 2*i.val+2 := by
      have hh := moment i o
      simp [time] at hh
      omega
    simp only [path,Q.online he hk]
    have hx : history (keep A τ ∘ Q.book t) (j.val+1) =
        history (keep A τ ∘ Q.book u) (j.val+1) := by
      refine prefix_equal _ fun w hw => ?_
      simp only [Function.comp_apply,Q.online he (show w.val ≤ 2*i.val+2 by omega)]
    exact ⟨trivial,trivial,congrArg (fun y => (cold A y).starProjection.toLinearMap) hx⟩
  through i t o x := smaller (longer _ (moment i o)) x

end Request

end LongTails.Proofs.PowerMarginRequest
