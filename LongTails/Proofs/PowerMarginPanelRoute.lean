import LongTails.Proofs.PowerMarginPanelWalk
import LongTails.Proofs.PowerMarginPolicy
import LongTails.Proofs.PowerMarginPanelBill

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

open PowerMarginPrefix PowerMarginPolicy

variable {n : ℕ} (D : Tree n d) (T : Trial n)

noncomputable def route : ℕ → Tape n → List (Point d)
  | 0 => fun _ => []
  | j+1 => fun t => if h : j < n then
    let i : Fin n := ⟨n-(j+1),by omega⟩
    ((D.ask i t).1 : Point d)::((D.ask i t).2 : Point d)::route j t
    else []

lemma route_size (j : ℕ) (hj : j ≤ n) (t : Tape n) : (route D j t).length = 2*j := by
  induction j with
  | zero => simp [route]
  | succ j ih =>
    simp only [route,dite_eq_left (show j < n by omega),List.length_cons,ih (by omega)]
    omega

lemma route_bill (S : Session k d α) (z : Fin k → α) (P : Memory k d)
    (j : ℕ) (hj : j < n) (t : Tape n) :
    let i : Fin n := ⟨n-(j+1),by omega⟩
    S.bill P (suffixProb T (j+1) t) (route D (j+1)) z =
      S.bill P (suffixProb T (j+1) t) (fun u =>
        ((D.ask i t).1 : Point d)::((D.ask i t).2 : Point d)::route D j u) z := by
  intro i
  apply sum_congr rfl
  intro u _
  by_cases h : suffixProb T (j+1) t u = 0
  · rw [h,zero_mul,zero_mul]
  have he := D.online i t u (visit_same T _ h)
  unfold i at he
  simp only [route,dite_eq_left hj,he,i]

lemma visit_next (g : Tape n → ℝ) (j : ℕ) (hj : j < n) (t : Tape n) :
    let i : Fin n := ⟨n-(j+1),by omega⟩
    (∑ u, suffixProb T (j+1) t u * g u) =
    mix (T.p i t true) (∑ u, suffixProb T j (put i t true) u * g u)
      (∑ u, suffixProb T j (put i t false) u * g u) := by
  intro i
  have h : T.p i t false = 1-T.p i t true := by linarith [T.sum i t]
  unfold i at h
  simp only [suffixProb,dite_eq_left hj,h,add_mul,mul_assoc,sum_add_distrib,←mul_sum,mix,i]

end Session

end LongTails.Proofs.PowerMarginPanel
