import LongTails.Proofs.PowerMarginPanelFuture

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginErosion

variable {D : Decoder k d} {L r v : ℝ} {B : Grid k d}

lemma track (hL : 0 < L) (hk : (k:ℝ) ≤ exp L) (hr : 0 < r) (hv : 0 < v)
    (ht : 2*(2*r/v) ≤ (2^20*L^8)⁻¹)
    (hw : ∀ P x G, ((D.find P x B G).card:ℝ) ≤ L^8)
    (δ : ℝ) (y : Grid k d) (xs : List (Point d)) :
    Till D L δ r v B y xs (exp (xs.length * (exp (-9*L)+δ^2*2^22*L^8))) := by
  induction xs with
  | nil =>
    intro P f _ _
    simp [tally]
  | cons x xs ih =>
    intro P f hf hp
    let g (U : Finset (Fin k)) (Z : Grid k d) :=
      fork D L δ r xs x (store P x U) (B,y+v • Z)
    have hg (U) : Light (g U) := (fork_light xs).comp (by fun_prop)
    have he (U) : Past (store P x U) f := fun G H h =>
      hp _ _ (fun i w hw => h i w (retained P x U i hw))
    have hc (U : Finset (Fin k)) :=
      fork_total hL hr hv ht (hw _ x) hf (he U) (exp_pos _).le ih
    simp only [tally]
    change (∫ Z, f Z * ∑ U, penalty L U * g U Z ∂stdGaussian (Grid k d)) ≤ _
    rw [distribute hf _ hg]
    refine (sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (hc U)
      (by unfold penalty; positivity)).trans ?_
    rw [←Finset.sum_mul]
    have hn : 0 ≤ ∫ Z, f Z ∂stdGaussian (Grid k d) := integral_nonneg (fun z => hf.pos z)
    refine (mul_le_mul_of_nonneg_right (penalties hk) (by positivity)).trans ?_
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,exp_add (_ * _) (exp (-9*L) + _),exp_add (exp (-9*L))]
    exact le_of_eq (by ring)

lemma tally_mean (hL : 0 < L) (hk : (k:ℝ) ≤ exp L) (hr : 0 < r) (hv : 0 < v)
    (ht : 2*(2*r/v) ≤ (2^20*L^8)⁻¹)
    (hw : ∀ P x G, ((D.find P x B G).card:ℝ) ≤ L^8)
    (δ : ℝ) (y : Grid k d) (xs : List (Point d)) (P : Memory k d) :
    (∫ Z, tally D L δ r xs P (B,y+v • Z) ∂stdGaussian (Grid k d)) ≤
      exp (xs.length * (exp (-9*L)+δ^2*2^22*L^8)) := by
  have h := track hL hk hr hv ht hw δ y xs P (fun _ => 1)
    ⟨measurable_const,fun _ => zero_le_one,1,fun _ => le_rfl⟩ (fun _ _ _ => rfl)
  simpa using h

end LongTails.Proofs.PowerMarginPanel
