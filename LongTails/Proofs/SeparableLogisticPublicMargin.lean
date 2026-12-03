import LongTails.Proofs.SeparableLogisticPublicRows

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Proofs.SeparableLogisticPublicRows

namespace LongTails.Proofs.SeparableLogisticPublicMargin

set_option maxRecDepth 4096

lemma margin_eq {g θ : ℝ} (hg : 0 ≤ g) (hθ : 0 ≤ θ) (ht : θ ≤ 1) :
    margin (data g θ) = g := by
  let p := data g θ
  let V := {u : Space // ‖u‖ = 1}
  let s := fun u : V => ⨅ i, ⟪u.val,signed p i⟫
  have hunit (i : Fin 512) : ‖axis i‖ = 1 := by simp [axis]
  let u₀ : V := ⟨axis 0,hunit 0⟩
  have : Nonempty V := ⟨u₀⟩
  have hup (u : V) : s u ≤ g := by
    have hrow (i : Fin 512) : s u ≤ ⟪u.val,signed p i⟫ := ciInf_le (Set.finite_range _).bddBelow i
    have h₁ := hrow (Fin.castAdd 256 (0 : Fin 256))
    have h₂ := hrow (Fin.natAdd 256 (0 : Fin 256))
    change s u ≤ ⟪u.val,plane g (2*θ)⟫ at h₁
    change s u ≤ ⟪u.val,plane g (-2*(1-θ))⟫ at h₂
    simp only [plane,inner_add_right,
      real_inner_smul_right] at h₁ h₂
    have ha := real_inner_le_norm u.val (axis 0)
    rw [hunit,u.property,one_mul] at ha
    have hb := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht))
      (mul_le_mul_of_nonneg_left h₂ hθ)
    nlinarith only [hb,mul_le_mul_of_nonneg_left ha hg]
  have he (i : Fin (256+256)) : g ≤ ⟪u₀.val,signed p i⟫ := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      change g ≤ ⟪axis 0,Fin.append (fun _ : Fin 256 => plane g (2*θ)) (fun _ : Fin 256 => plane g (-2*(1-θ))) (Fin.castAdd 256 j)⟫
      simp [axis,plane,EuclideanSpace.inner_single_left]
    · intro j
      change g ≤ ⟪axis 0,Fin.append (fun _ : Fin 256 => plane g (2*θ)) (fun _ : Fin 256 => plane g (-2*(1-θ))) (Fin.natAdd 256 j)⟫
      rw [Fin.append_right]
      simp [axis,plane,EuclideanSpace.inner_single_left]
  apply le_antisymm (ciSup_le hup)
  have hbd : BddAbove (Set.range s) := ⟨g, by rintro _ ⟨u,rfl⟩; exact hup u⟩
  exact (le_ciInf he).trans (le_ciSup hbd u₀)

lemma valid_data {g θ : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4)
    (hθ : 1/3 < θ) (ht : θ < 2/3) : spec.valid (data g θ) := by
  have hm := margin_eq hg.le (by linarith : 0 ≤ θ) (by linarith : θ ≤ 1)
  have hi := le_ciSup (f := fun i => ‖(data g θ).x i‖) (Set.finite_range _).bddAbove
    (Fin.castAdd 256 (0 : Fin 256))
  change _ ≤ radius (data g θ) at hi
  have hh := real_inner_le_norm (axis 1) (plane g (2*θ))
  rw [axis_inner] at hh
  simp [axis,plane] at hh
  change 2*θ ≤ ‖plane g (2*θ)‖ at hh
  change ‖plane g (2*θ)‖ ≤ radius (data g θ) at hi
  change 512 ≤ 512 ∧ 0 < margin (data g θ) ∧ 10 * margin (data g θ) ≤ 7 * radius (data g θ) ∧
    1/(512:ℝ)^2 ≤ 1/512 ∧ (1:ℝ)/512 ≤ 1/512
  rw [hm]
  refine ⟨le_rfl,hg,?_,by norm_num,le_rfl⟩
  linarith

end LongTails.Proofs.SeparableLogisticPublicMargin
