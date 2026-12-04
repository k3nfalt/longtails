import LongTails.Proofs.SeparableLogisticRepeatedData
import LongTails.Proofs.SeparableLogisticFiring

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticRepeatedData
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticHotPrefix

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

noncomputable def nominal (x : ι → E) (B : ℝ) (A : Finset ι) (t : ℕ) :=
  point x B 1+(t:ℝ) • ∑ i∈A,x i

lemma dose (x : ι→E) (hx : ∀ i,‖x i‖≤1) (A : Finset ι) (Y : E)
    {B v e : ℝ} (bp : 0≤B) (hroom : e≤v) (t : ℕ) (close : ‖point x B t-Y‖≤e)
    (active : ∀i∈A,⟪Y,x i⟫≤ -(2*v)) (cold : ∀i∉A,2*v≤⟪Y,x i⟫) :
    ‖point x B (t+1)-(Y+∑i∈A,x i)‖≤e+(Fintype.card ι:ℝ)*Real.exp (-(B*v)) := by
  let b:=fun i=>if i∈A then (1:ℝ) else 0
  have err i : |⟪point x B t,x i⟫-⟪Y,x i⟫|≤v:=by
    rw [←inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (((mul_le_mul close (hx i) (norm_nonneg _) ((norm_nonneg _).trans close)).trans_eq (mul_one _)).trans hroom)
  have dw (i) : |weight x B t i-b i|≤Real.exp (-(B*v)):=by
    by_cases h : i∈A
    · simp only [b,h,ite_true,weight];rw [abs_of_nonpos (sub_nonpos.mpr (Real.sigmoid_le_one _)),neg_sub,←Real.sigmoid_neg,neg_neg]
      have hh:=SeparableLogisticFiring.sigmoid_neg_le_exp (-(B*⟪point x B t,x i⟫))
      simp only [neg_neg] at hh
      exact hh.trans (Real.exp_le_exp.mpr (by
        have a : ⟪point x B t,x i⟫ ≤ -v:=by linarith only [(abs_le.mp (err i)).2,active i h]
        nlinarith only [mul_le_mul_of_nonneg_left a bp]))
    · simp only [b,h,ite_false,sub_zero,weight,abs_of_nonneg (Real.sigmoid_nonneg _)]
      exact (SeparableLogisticFiring.sigmoid_neg_le_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (by linarith only [(abs_le.mp (err i)).1,cold i h]) bp)))
  have q : ∑i,b i • x i = ∑i∈A,x i:=by simp [b,ite_smul,Finset.sum_ite_mem]
  have move : point x B (t+1)-(Y+∑i∈A,x i)=(point x B t-Y)+∑i,(weight x B t i-b i) • x i:=by
    change point x B t+(∑i,weight x B t i • x i)-_=_
    simp only [sub_smul,Finset.sum_sub_distrib,q];abel
  rw [move];apply (norm_add_le _ _).trans;apply add_le_add close
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑i : ι,Real.exp (-(B*v)) := by
      apply Finset.sum_le_sum;intro i _
      rw [norm_smul,Real.norm_eq_abs]
      simpa using mul_le_mul (dw i) (hx i) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by simp

lemma actual (x : ι → E) (A : Finset ι) {B V : ℝ} (hB : 0≤B) (_hv : 0≤V)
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
    have step := dose x hx A (nominal x B A t) hB (hscale.trans hroom) (t+1) hp
      (hhot t ht') (hcold t ht')
    have next : nominal x B A (t+1) = nominal x B A t + ∑ i∈A,x i := by
      simp only [nominal,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
      abel
    rw [next,Nat.cast_succ]
    change ‖point x B (t+1+1)-(nominal x B A t+∑ i∈A,x i)‖ ≤ (Fintype.card ι:ℝ)*(t+1)*e
    change ‖point x B (t+1+1)-(nominal x B A t+∑ i∈A,x i)‖ ≤ (Fintype.card ι:ℝ)*t*e + (Fintype.card ι:ℝ)*e at step
    linarith only [step]

end LongTails.Proofs.SeparableLogisticHotPrefix
