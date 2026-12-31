import LongTails.Proofs.PowerMarginOrbitReveal

open Finset Real

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
  {X : Set (ι → α)} {B : ℝ} {f g : (ι → α) → ℝ}

noncomputable def rare (L : ℝ) (b : Bool) := if b then exp (-L) else 1-exp (-L)

lemma Fund.alert (l : ι → α → Bool) {L : ℝ} (hL : 1 ≤ L)
    (hf : ∀ Y ⊆ X, (∀ a ∈ Y, ∀ b ∈ Y, ∀ i, l i (a i) = l i (b i)) → Fund B Y f)
    (he : ∀ x ∈ X, g x ≤ f x - 2*L*(univ.filter (fun i => l i (x i))).card -
      4*Fintype.card ι*exp (-L)) :
    Fund B X g := by
  have ht : exp (-L) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp L])
  have hr (b : Bool) : 0 < rare L b := by cases b <;> simp [rare] <;> linarith [exp_pos (-L)]
  have ha : -2*exp (-L) ≤ log (1-exp (-L)) := by
    have hi : 0 < 1-exp (-L) := by linarith
    have h := log_le_sub_one_of_pos (inv_pos.mpr hi)
    rw [log_inv] at h
    have hs : (1-exp (-L))⁻¹ ≤ 1+2*exp (-L) := by
      rw [inv_le_iff_one_le_mul₀ hi]
      nlinarith [exp_pos (-L)]
    linarith
  refine Fund.reveal univ l (rare L) hr (by simp [rare]) (fun Y hy h =>
    hf Y hy (fun a ha b hb i => h a ha b hb i (mem_univ _))) ?_
  intro x hx
  have h (i) : (if l i (x i) then -2*L else 0) - 4*exp (-L) ≤
      2*log (rare L (l i (x i))) := by
    cases l i (x i) <;> simp only [rare,ite_true,Bool.false_eq_true,ite_false,log_exp] <;>
      linarith [exp_pos (-L)]
  have hb := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_sub_distrib,←sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hb
  linarith only [hb,he x hx]

end LongTails.Proofs.PowerMarginOrbit
