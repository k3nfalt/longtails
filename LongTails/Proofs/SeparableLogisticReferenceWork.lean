import LongTails.Proofs.SeparableLogisticIntervalEnergy

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticReferenceWork

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma block (x : ι → E) {B : ℝ} (hB : 0<B) (hx : ∀ i,‖x i‖≤1) (s l : ℕ) :
    ‖point x B (s+l)‖^2 ≤ ‖point x B s‖^2 + (total x B (s+l)-total x B s)^2+
      2*(Fintype.card ι:ℝ)*l/B := by
  induction l with
  | zero => simp
  | succ l ih =>
    have he := update x 0 (point x B (s+l)) (A:=0) hB hx (by simp)
    change ‖point x B ((s+l)+1)-0‖^2 ≤ ‖point x B (s+l)-0‖^2+
      (mass x B (s+l))^2+2*(0*mass x B (s+l)+(Fintype.card ι:ℝ)*Real.exp (-0))/B at he
    simp only [sub_zero,zero_mul,neg_zero,Real.exp_zero,mul_one,zero_add] at he
    have ha : 0≤mass x B (s+l) := Finset.sum_nonneg fun i _ => Real.sigmoid_nonneg _
    have hn := mul_nonneg (sub_nonneg.mpr (total_mono x B (show s≤s+l by omega))) ha
    rw [show s+(l+1)=(s+l)+1 by omega,total_succ,Nat.cast_succ]
    change ‖point x B (s+l+1)‖^2 ≤ ‖point x B s‖^2+
      (total x B (s+l)+mass x B (s+l)-total x B s)^2+_
    linear_combination ih + he + 2*hn

lemma interval (x : ι → E) {B : ℝ} (hB : 0<B) (hx : ∀ i,‖x i‖≤1) {s t T : ℕ}
    (hst : s≤t) (htT : t≤T) :
    let d := point x B t-point x B s
    2*⟪point x B s,d⟫+‖d‖^2 ≤ (total x B t-total x B s)^2+2*(Fintype.card ι:ℝ)*T/B := by
  let d := point x B t-point x B s
  have he := block x hB hx s (t-s)
  rw [show s+(t-s)=t by omega] at he
  have he' : ‖point x B t‖^2=‖point x B s‖^2+2*⟪point x B s,d⟫+‖d‖^2 := by
    rw [show point x B t=point x B s+d from by dsimp [d]; abel] at ⊢
    exact norm_add_sq_real _ _
  have hc : 2*(Fintype.card ι:ℝ)*((t-s:ℕ):ℝ)/B≤2*(Fintype.card ι:ℝ)*T/B := by
    gcongr
    omega
  change 2*⟪point x B s,d⟫+‖d‖^2 ≤ _
  linarith only [he,he',hc]

end LongTails.Proofs.SeparableLogisticReferenceWork
