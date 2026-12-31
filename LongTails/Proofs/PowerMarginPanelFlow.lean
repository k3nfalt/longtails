import LongTails.Proofs.PowerMarginPanelRoute
import LongTails.Proofs.PowerMarginPanelPair

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

open PowerMarginPrefix PowerMarginPolicy

variable {n : ℕ} (S : Session k d α) (D : Tree n d)
    (T : (Fin k → α) → Trial n) (g : (Fin k → α) → Tape n → ℝ) (c : ℝ)

noncomputable def income (j : ℕ) (t : Tape n) (z : Fin k → α) :=
  c^j * ((∑ u, suffixProb (T z) j t u * g z u) - j*S.fee)

noncomputable def score (j : ℕ) (t : Tape n) (P : Memory k d) (z : Fin k → α) :=
  S.income T g c j t z - c^j * S.bill P (suffixProb (T z) j t) (route D j) z

lemma score_neg (hg : ∀ z u, g z u ≤ 0) (hc : 0 ≤ c) (j : ℕ) (t : Tape n) (P : Memory k d)
    (z : Fin k → α) : S.score D T g c j t P z ≤ 0 := by
  refine sub_nonpos.mpr (le_trans ?_ (mul_nonneg (by positivity)
    (S.bill_pos (visit_pos _ _ _) _ z)))
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr ((sum_nonpos (fun u _ => mul_nonpos_of_nonneg_of_nonpos
      (visit_pos _ _ _ _) (hg z u))).trans (mul_nonneg (by positivity) S.fee_pos)))

lemma score_split (j : ℕ) (hj : j < n) (t : Tape n) (P : Memory k d) (z : Fin k → α) :
    let i : Fin n := ⟨n-(j+1),by omega⟩
    S.income T g c (j+1) t z + c^(j+1)*S.fee -
      c^(j+1)*S.bill P (suffixProb (T z) (j+1) t) (route D j) z =
      c*mix ((T z).p i t true) (S.score D T g c j (put i t true) P z)
        (S.score D T g c j (put i t false) P z) := by
  intro i
  have hb := visit_next (T z) (fun u => S.cost z P (route D j u)) j hj t
  have ha := visit_next (T z) (g z) j hj t
  unfold score income bill
  rw [hb,ha,Nat.cast_add,Nat.cast_one,pow_succ]
  unfold mix i
  ring

end Session

end LongTails.Proofs.PowerMarginPanel
