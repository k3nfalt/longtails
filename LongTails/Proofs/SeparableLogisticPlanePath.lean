import LongTails.Proofs.SeparableLogisticPlane
import LongTails.Proofs.SeparableLogisticExecution
import LongTails.Proofs.SeparableLogisticStable

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRareGeometry
open LongTails.Proofs.SeparableLogisticPlane
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticStable
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPlanePath

noncomputable def move (γ a b m α η : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let P := Real.sigmoid (-(s.1*γ+s.2*a))
  let Q := Real.sigmoid (-(s.1*γ-s.2*b))
  let H := Real.sigmoid (-(s.1*γ))
  (s.1+η*γ*(m*P+m*Q+α*H),s.2+η*m*(a*P-b*Q))

noncomputable def orbit (γ a b m α η : ℝ) (j : ℕ) : ℝ × ℝ :=
  (move γ a b m α η)^[j] (0,0)

lemma orbit_succ (γ a b m α η : ℝ) (j : ℕ) :
    orbit γ a b m α η (j+1) = move γ a b m α η (orbit γ a b m α η j) :=
  Function.iterate_succ_apply' _ _ _

lemma step_plane {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n) (e : Fin 2 ↪ Fin p.n)
    (γ a b η : ℝ) (w : ℝ × ℝ) :
    let h := move γ a b ((k : ℝ)/p.n) ((r : ℝ)/p.n) η w
    step (rows index e γ a b) η (plane e w.1 w.2) = plane e h.1 h.2 := by
  dsimp only
  unfold step gradient rows
  rw [sum_rows index _ _ _ (fun x => Real.sigmoid (-⟪_,x⟫) • x)]
  simp only [inner_plane,mul_neg,← sub_eq_add_neg,mul_zero,add_zero,smul_neg,sub_neg_eq_add,
    ← Nat.cast_smul_eq_nsmul ℝ,plane_smul,plane_add,move]
  congr 1 <;> ring

lemma actual_path {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n) (e : Fin 2 ↪ Fin p.n)
    (γ a b η : ℝ) (j : ℕ) :
    let s := orbit γ a b ((k : ℝ)/p.n) ((r : ℝ)/p.n) η j
    (step (rows index e γ a b) η)^[j] 0 = plane e s.1 s.2 := by
  dsimp only
  induction j with
  | zero => ext i; simp [orbit,plane,PiLp.add_apply,PiLp.single_apply]
  | succ j ih => rw [Function.iterate_succ_apply',ih,orbit_succ]; exact step_plane index e γ a b η _

lemma plane_loss {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n) (e : Fin 2 ↪ Fin p.n)
    (γ a b x y : ℝ) : loss (rows index e γ a b) (plane e x y) =
      ((k : ℝ)/p.n)*term (x*γ+y*a)+((k : ℝ)/p.n)*term (x*γ-y*b)+((r : ℝ)/p.n)*term (x*γ) := by
  unfold rows loss
  rw [sum_rows index _ _ _ (fun v => Real.log (1+Real.exp (-⟪_,v⟫)))]
  simp only [inner_plane,mul_neg,← sub_eq_add_neg,mul_zero,add_zero,nsmul_eq_mul,term]
  ring

lemma axis_bounds {γ a b m α η : ℝ} (hγ : 0 ≤ γ) (hm : 0 ≤ m) (hα : 0 ≤ α)
    (ht : 2*m+α=1) (hη : 0 ≤ η) (t : ℕ) :
    0 ≤ (orbit γ a b m α η t).1 ∧ (orbit γ a b m α η t).1 ≤ t*(η*γ) := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    let s := orbit γ a b m α η t
    let q := fun z : ℝ => Real.sigmoid (-z)
    have addBound (x y z : ℝ) : m*q x+m*q y+α*q z ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-x)) hm,
        mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-y)) hm,
        mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-z)) hα,
        show q x = Real.sigmoid (-x) from rfl,show q y = Real.sigmoid (-y) from rfl,
        show q z = Real.sigmoid (-z) from rfl]
    have lower (x y z : ℝ) : 0 ≤ m*q x+m*q y+α*q z :=
      add_nonneg (add_nonneg (mul_nonneg hm (Real.sigmoid_nonneg _)) (mul_nonneg hm (Real.sigmoid_nonneg _)))
        (mul_nonneg hα (Real.sigmoid_nonneg _))
    rw [orbit_succ,Nat.cast_succ]
    change 0 ≤ s.1+η*γ*(m*q _+m*q _+α*q _) ∧ s.1+η*γ*(m*q _+m*q _+α*q _) ≤ _
    constructor
    · exact add_nonneg ih.1 (mul_nonneg (mul_nonneg hη hγ) (lower _ _ _))
    · have hh := mul_le_mul_of_nonneg_left (addBound (s.1*γ+s.2*a) (s.1*γ-s.2*b) (s.1*γ))
        (mul_nonneg hη hγ)
      have hprev : s.1 ≤ t*(η*γ) := ih.2
      linarith

end LongTails.Proofs.SeparableLogisticPlanePath
