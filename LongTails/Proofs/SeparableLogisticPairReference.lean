import LongTails.Proofs.SeparableLogisticGramTrace

open LongTails.Proofs.SeparableLogisticGramTrace
open LongTails.Proofs.SeparableLogisticGramInverse

namespace LongTails.Proofs.SeparableLogisticPairReference

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def forward (K : ι → ι → ℝ) (B : ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  let q := fun j => Real.sigmoid (-(B*w j))
  w i+q i-off K q i

lemma mass_step {K : ι → ι → ℝ} {s a B d D E : ℝ} (h : Kernel K s a B d D E) (w : ι → ℝ) :
    ∑ i, forward K B w i = (∑ i,w i)+s*∑ i,Real.sigmoid (-(B*w i)) := by
  simp only [forward,Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_off h]
  ring

lemma on_edge {K : ι → ι → ℝ} {B d D E : ℝ} {j : ι} {v w : ι → ℝ} (e : Edge K B d D E j v w) :
    forward K B w=v := by
  funext i
  have hh := e.1 i
  unfold forward
  linarith

lemma on_walk {K : ι → ι → ℝ} {s a B d D E : ℝ} (h : Kernel K s a B d D E)
    {v w : ι → ℝ} {l : List ι} (walk : Walk K B d D E l v w) :
    (forward K B)^[l.length] w=v ∧
      (∀ t < l.length,∃ i, d/2 ≤ Real.sigmoid (-(B*((forward K B)^[t] w) i))) ∧
      (∀ t ≤ l.length, (∑ i,((forward K B)^[t] w) i) ≤ ∑ i,v i) := by
  induction walk with
  | nil =>
    exact ⟨rfl,by simp,by simp⟩
  | @cons l i v z w e ew ih =>
    obtain ⟨hz,hfail,hsum⟩ := ih
    have he := on_edge e
    have hmono := mass_step h z
    rw [he] at hmono
    have hq : 0 ≤ ∑ j,Real.sigmoid (-(B*z j)) := Finset.sum_nonneg (fun j _ => Real.sigmoid_nonneg _)
    have hle : (∑ j,z j) ≤ ∑ j,v j := by linarith [mul_nonneg h.gap.le hq]
    have hend : (forward K B)^[(i::l).length] w=v := by
      rw [List.length_cons,Function.iterate_succ_apply',hz,he]
    refine ⟨hend,?_,?_⟩
    · intro t ht
      by_cases hlast : t=l.length
      · subst t; rw [hz]; exact ⟨i,e.2.1⟩
      · exact hfail t (by simp only [List.length_cons] at ht; omega)
    · intro t ht
      by_cases hlast : t=(i::l).length
      · rw [hlast,hend]
      · exact (hsum t (by simp only [List.length_cons] at ht hlast; omega)).trans hle

lemma reference_margin {K : ι → ι → ℝ} {s a B d D E : ℝ} (h : Kernel K s a B d D E)
    (w : ι → ℝ) (Y : ℕ → ℝ) (A : ι → ℝ) (c : ℝ) (hA : ∀ j, -(c*s) ≤ A j)
    (update : ∀ t,Y (t+1)=Y t+ ∑ j, A j*Real.sigmoid (-(B*((forward K B)^[t] w) j))) (t : ℕ) :
    Y 0+c*(∑ i,w i) ≤ Y t+c*∑ i,((forward K B)^[t] w) i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [update,Function.iterate_succ_apply',mass_step h]
    let q := fun j => Real.sigmoid (-(B*((forward K B)^[t] w) j))
    have hm : (-(c*s))*(∑ j,q j) ≤ ∑ j,A j*q j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA j) (Real.sigmoid_nonneg _)
    dsimp only [q] at hm
    linarith

end LongTails.Proofs.SeparableLogisticPairReference
