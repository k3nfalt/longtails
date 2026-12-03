import LongTails.Proofs.SeparableLogisticCriticalGeometry
import LongTails.Proofs.SeparableLogisticCriticalCount
import LongTails.Proofs.SeparableLogisticFiring

open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticCriticalPath

variable {n : ℕ} [NeZero n]

noncomputable def avg (A : Finset (Fin n)) (q : Fin n → ℝ) := (∑ i ∈ A,q i)/(n : ℝ)

omit [NeZero n] in
lemma avg_nonneg (A : Finset (Fin n)) (q : Fin n → ℝ) (hq : ∀ i,0 ≤ q i) :
    0 ≤ avg A q := div_nonneg (Finset.sum_nonneg (fun i _ => hq i)) (Nat.cast_nonneg _)

lemma avg_le {A : Finset (Fin n)} {q : Fin n → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ A,q i ≤ a) : avg A q ≤ a := by
  unfold avg
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos n : (0:ℝ)<n)]
  have hc : (A.card : ℝ) ≤ n := by exact_mod_cast (show A.card ≤ n by simpa using Finset.card_le_univ A)
  calc
    _ ≤ ∑ _i ∈ A,a := Finset.sum_le_sum h
    _ = A.card*a := by simp
    _ ≤ _ := by simpa only [mul_comm a] using mul_le_mul_of_nonneg_right hc ha

omit [NeZero n] in
lemma split_avg (A : Finset (Fin n)) (q : Fin n → ℝ) :
    avg A q+avg Aᶜ q=avg Finset.univ q := by
  simp only [avg,← add_div,Finset.sum_add_sum_compl]

omit [NeZero n] in
lemma weighted_lower (A : Finset (Fin n)) (q v : Fin n → ℝ) (a : ℝ)
    (hq : ∀ i,0 ≤ q i) (hv : ∀ i ∈ A,a ≤ v i) :
    a*avg A q ≤ avg A (fun i => q i*v i) := by
  unfold avg
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  simpa only [mul_comm a] using mul_le_mul_of_nonneg_left (hv i hi) (hq i)

lemma large_mass {A : Finset (Fin n)} {q : Fin n → ℝ} (hq : ∀ i,0 ≤ q i)
    {i : Fin n} (hi : i ∈ A) (hh : 1/2 ≤ q i) : 1/(2*(n : ℝ)) ≤ avg A q := by
  unfold avg
  rw [le_div_iff₀ (by exact_mod_cast NeZero.pos n : (0:ℝ)<n)]
  have hn : (n : ℝ)≠0 := by exact_mod_cast NeZero.ne n
  rw [show 1/(2*(n : ℝ))*n=1/2 by field_simp]
  exact hh.trans (Finset.single_le_sum (fun j _ => hq j) hi)

noncomputable def probability (h : ℝ) (z : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :=
  Real.sigmoid (-(h*z t i))

noncomputable def accum (A : Finset (Fin n)) (h : ℝ) (z : ℕ → Fin n → ℝ) (t : ℕ) :=
  ∑ j ∈ Finset.range t,avg A (probability h z j)

omit [NeZero n] in
lemma accum_succ (A : Finset (Fin n)) (h : ℝ) (z : ℕ → Fin n → ℝ) (t : ℕ) :
    accum A h z (t+1)=accum A h z t+avg A (probability h z t) := Finset.sum_range_succ _ _

omit [NeZero n] in
lemma scores_lower (G : Fin n → Fin n → ℝ) (z : ℕ → Fin n → ℝ) (A : Finset (Fin n))
    (β h : ℝ) (hg : ∀ j i,-β ≤ G j i) (hw : ∀ j ∈ A,∀ i ∈ A,1/3 ≤ G j i)
    (hstep : ∀ t i,z (t+1) i=z t i+avg Finset.univ (fun j => probability h z t j*G j i))
    (t : ℕ) (i : Fin n) :
    z 0 i-β*(accum A h z t+accum Aᶜ h z t) ≤ z t i ∧
      (i ∈ A → z 0 i+accum A h z t/3-β*accum Aᶜ h z t ≤ z t i) := by
  induction t with
  | zero => simp [accum]
  | succ t ih =>
    rw [hstep,accum_succ,accum_succ]
    let q := probability h z t
    have hp (j) : 0 ≤ q j := Real.sigmoid_nonneg _
    have h₁ := weighted_lower A q (fun j => G j i) (-β) hp (fun j _ => hg j i)
    have h₂ := weighted_lower Aᶜ q (fun j => G j i) (-β) hp (fun j _ => hg j i)
    rw [← split_avg A]
    constructor
    · change _ ≤ z t i+ (avg A (fun j => q j*G j i)+avg Aᶜ (fun j => q j*G j i))
      change z 0 i-β*((accum A h z t+avg A q)+(accum Aᶜ h z t+avg Aᶜ q)) ≤ _
      nlinarith only [ih.1,h₁,h₂]
    · intro hi
      have h₃ := weighted_lower A q (fun j => G j i) (1/3) hp (fun j hj => hw j hj i hi)
      change z 0 i+(accum A h z t+avg A q)/3-β*(accum Aᶜ h z t+avg Aᶜ q) ≤
        z t i+(avg A (fun j => q j*G j i)+avg Aᶜ (fun j => q j*G j i))
      linarith only [ih.2 hi,h₃,h₂]

end LongTails.Proofs.SeparableLogisticCriticalPath
