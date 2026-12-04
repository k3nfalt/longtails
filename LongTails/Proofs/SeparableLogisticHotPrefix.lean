import LongTails.Proofs.SeparableLogisticRepeatedData
import LongTails.Proofs.SeparableLogisticFiring

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticRepeatedData
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticHotPrefix

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

noncomputable def nominal (x : ι → E) (B : ℝ) (A : Finset ι) (t : ℕ) :=
  point x B 1+(t:ℝ) • ∑ i∈A,x i

lemma actual (x : ι → E) (A : Finset ι) {B V : ℝ} (hB : 0≤B) (hv : 0≤V)
    (hx : ∀ i,‖x i‖≤1) (J : ℕ)
    (hhot : ∀ t<J,∀ i∈A,⟪nominal x B A t,x i⟫ ≤ -(2*V))
    (hcold : ∀ t<J,∀ i∉A,2*V ≤ ⟪nominal x B A t,x i⟫)
    (hroom : (Fintype.card ι:ℝ)*J*Real.exp (-(B*V))≤V) (t : ℕ) (ht : t≤J) :
    ‖point x B (t+1)-nominal x B A t‖ ≤ (Fintype.card ι:ℝ)*t*Real.exp (-(B*V)) := by
  let e := Real.exp (-(B*V))
  induction t with
  | zero => simp [nominal]
  | succ t ih =>
    have ht' : t<J := by omega
    have hp := ih ht'.le
    have hscale : (Fintype.card ι:ℝ)*t*Real.exp (-(B*V)) ≤ (Fintype.card ι:ℝ)*J*Real.exp (-(B*V)) := by gcongr
    have hmax : ‖point x B (t+1)-nominal x B A t‖≤V := hp.trans (hscale.trans hroom)
    have hinner (i) : |⟪point x B (t+1),x i⟫-⟪nominal x B A t,x i⟫|≤V := by
      rw [← inner_sub_left]
      have h := abs_real_inner_le_norm (point x B (t+1)-nominal x B A t) (x i)
      exact h.trans ((mul_le_mul hmax (hx i) (norm_nonneg _) hv).trans_eq (mul_one _))
    let b := fun i => if i∈A then (1:ℝ) else 0
    let f := fun i => weight x B (t+1) i-b i
    have hwt (i) : |f i|≤e := by
      by_cases hi : i∈A
      · have hsc : ⟪point x B (t+1),x i⟫ ≤ -V := by linarith only [(abs_le.mp (hinner i)).2,hhot t ht' i hi]
        simp only [f,b,hi,ite_true,weight]
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.sigmoid_le_one _)),neg_sub,← Real.sigmoid_neg,neg_neg]
        change Real.sigmoid (B*⟪point x B (t+1),x i⟫) ≤ Real.exp (-(B*V))
        have hh := SeparableLogisticFiring.sigmoid_neg_le_exp (-(B*⟪point x B (t+1),x i⟫))
        simp only [neg_neg] at hh
        exact hh.trans (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hsc hB]))
      · have hsc : V ≤ ⟪point x B (t+1),x i⟫ := by linarith only [(abs_le.mp (hinner i)).1,hcold t ht' i hi]
        simp only [f,b,hi,ite_false,sub_zero,weight,abs_of_nonneg (Real.sigmoid_nonneg _)]
        exact (SeparableLogisticFiring.sigmoid_neg_le_exp _).trans
          (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsc hB)))
    have hA : ∑ i,b i • x i = ∑ i∈A,x i := by simp [b,ite_smul,Finset.sum_ite_mem]
    have hnorm : ‖∑ i,f i • x i‖≤(Fintype.card ι:ℝ)*e := by
      apply (norm_sum_le _ _).trans
      have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show ‖f i • x i‖≤e by
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul (hwt i) (hx i) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _))
      simpa using h
    have hstep : point x B (t+1+1)-nominal x B A (t+1)=
        point x B (t+1)-nominal x B A t+∑ i,f i • x i := by
      change point x B (t+1)+(∑ i,weight x B (t+1) i • x i)-_ = _
      simp only [nominal,Nat.cast_add,Nat.cast_one,add_smul,one_smul,f,sub_smul,Finset.sum_sub_distrib,hA]
      abel
    rw [hstep,Nat.cast_succ]
    apply (norm_add_le _ _).trans
    change ‖point x B (t+1)-nominal x B A t‖+‖∑ i,f i • x i‖≤(Fintype.card ι:ℝ)*(t+1)*e
    change ‖point x B (t+1)-nominal x B A t‖≤(Fintype.card ι:ℝ)*t*e at hp
    linarith only [hp,hnorm]

end LongTails.Proofs.SeparableLogisticHotPrefix
