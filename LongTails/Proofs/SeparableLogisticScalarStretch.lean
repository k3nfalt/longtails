import LongTails.Algorithms.SeparableLogisticContactStep
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace LogisticRenewal.Isotonic
noncomputable section
variable {ι : Type*} [Fintype ι] [Preorder ι]

def charge (a μ : ι→ℝ) := ∑ i,contact (μ i*a i)

lemma stretch_pay {p x : ℝ} (hp : 1≤p) (hx : 0≤x) : contact (x^p)≤contact x := by
  have xp:=Real.rpow_nonneg hx p
  unfold contact
  rcases le_total x 1 with h|h
  · have z:=Real.rpow_le_self_of_le_one hx h hp
    nlinarith only [mul_nonneg (sub_nonneg.mpr z) (show 0≤2-x-x^p by linarith only [z,h])]
  · have z:=Real.self_le_rpow_of_one_le h hp
    nlinarith only [mul_nonneg (sub_nonneg.mpr z) (show 0≤x+x^p-2 by linarith only [z,h])]

lemma stretch {C p : ℝ} (hp : 1≤p) (a : ι→ℝ) (pos : ∀ i,0≤a i)
    (bound : ∀ μ : ι→ℝ, (∀ i,0≤μ i)→Monotone μ→charge a μ≤C)
    (test : ι→ℝ) (lp : ∀ i,0≤test i) (ordered : Monotone test) :
    let μ:=fun i=>(test i)^(p⁻¹)
    charge (fun i=>(a i)^p) test≤charge a μ ∧ charge a μ≤C ∧
    charge (fun i=>(a i)^p) test+∑ i,((test i*(a i)^p-1)^2-(μ i*a i-1)^2)≤C := by
  intro μ
  have zero : 0<p:=by linarith
  have mup i : 0≤μ i:=Real.rpow_nonneg (lp i) _
  have mon : Monotone μ:=fun i j h=>Real.rpow_le_rpow (lp i) (ordered h) (inv_nonneg.mpr zero.le)
  have id (i : ι) : (μ i*a i)^p=test i*(a i)^p := by
    rw [Real.mul_rpow (mup i) (pos i),show (μ i)^p=test i by dsimp [μ];rw [←Real.rpow_mul (lp i),inv_mul_cancel₀ zero.ne',Real.rpow_one]]
  have per (i : ι) : contact (test i*a i^p)≤contact (μ i*a i):=by
    rw [←id];exact stretch_pay hp (mul_nonneg (mup _) (pos _))
  refine ⟨Finset.sum_le_sum (fun i _=>per i),bound μ mup mon,?_⟩
  apply le_trans _ (bound μ mup mon)
  unfold charge
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>by dsimp [contact];linarith)
end
end LogisticRenewal.Isotonic
