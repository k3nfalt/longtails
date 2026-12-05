import LongTails.Proofs.SeparableLogisticEnergyGrid
import LongTails.Proofs.SeparableLogisticPrefixCharge

namespace LongTails.Proofs.SeparableLogisticCellPrefix

open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticEnergyGrid
open LongTails.Proofs.SeparableLogisticPrefixCharge

noncomputable def before (a : ℕ → ℝ) (k : ℕ → ℕ) (z : ℝ) (t : ℕ) : ℝ :=
  (accum a t-accum a (left k t))/z

noncomputable def jump (k : ℕ → ℕ) (t : ℕ) : ℝ := if k t=k (t+1) then 0 else 1

lemma before_nonneg (a : ℕ → ℝ) (ha : ∀ t,0≤a t) (k : ℕ → ℕ) {z : ℝ} (hz : 0≤z)
    (t : ℕ) : 0≤before a k z t := div_nonneg (sub_nonneg.mpr (accum_mono ha (left_le k t))) hz

lemma same_left {k : ℕ → ℕ} {s t : ℕ} (h : k s=k t) : left k s=left k t := by
  apply le_antisymm
  · exact Nat.find_min' _ ((left_eq k t).trans h.symm)
  · exact Nat.find_min' _ ((left_eq k s).trans h)

lemma before_le {a : ℕ → ℝ} (ha : ∀ t,0≤a t) {k : ℕ → ℕ} {s t : ℕ} {z : ℝ}
    (hz : 0≤z) (hst : s≤t) (h : k s=k t) : before a k z s ≤ before a k z t := by
  unfold before; rw [same_left h]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (accum_mono ha hst) _) hz

lemma shifted (a : ℕ → ℝ) (ha : ∀ t,0≤a t) (k : ℕ → ℕ) {z : ℝ} (hz : 0≤z) (s t : ℕ) :
    before (fun i => a (s+i)) (fun i => k (s+i)) z t ≤ before a k z (s+t) := by
  let i := left (fun i => k (s+i)) t
  have hk : k (s+i)=k (s+t) := left_eq (fun j => k (s+j)) t
  have hle : left k (s+t) ≤ s+i := Nat.find_min' _ hk
  have hsum (j : ℕ) : accum (fun i => a (s+i)) j=accum a (s+j)-accum a s := by
    simp only [accum,Finset.sum_range_add,add_sub_cancel_left]
  unfold before; rw [hsum,hsum]
  apply div_le_div_of_nonneg_right _ hz
  linarith only [accum_mono ha hle]

lemma weighted (a w : ℕ → ℝ) (hw : ∀ t,0≤w t) (hwa : ∀ t,w t≤a t) (k : ℕ → ℕ)
    (hk : Monotone k) {z : ℝ} (hz : 0<z) (q : ℝ) (T : ℕ) :
    2*q*accum w T ≤ 2*accum (fun t => w t*(before a k z t+w t/z)) T+
      q^2*z*(1+accum (jump k) T) := by
  let f := fun s : ℝ => 2*q*s-s^2/z
  let u := fun t => accum w t-accum w (left k t)
  have hf (x : ℝ) : f x ≤ q^2*z := by
    dsimp [f]; rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hz]
    nlinarith only [sq_nonneg (x-q*z)]
  suffices H : ∀ t,2*q*accum w t ≤ 2*accum (fun j => w j*(before a k z j+w j/z)) t+
      q^2*z*accum (jump k) t+f (u t) by
    nlinarith only [H T,hf (u T)]
  intro t; induction t with
  | zero =>
    have h : left k 0=0 := Nat.eq_zero_of_le_zero (left_le _ _)
    simp [u,h,accum,f]
  | succ t ih =>
    have hp : 2*q*w t ≤ 2*w t*(u t/z+w t/z)+f (u t+w t)-f (u t) := by
      unfold f
      field_simp
      nlinarith only [sq_nonneg (w t)]
    have hpart : u t/z ≤ before a k z t := div_le_div_of_nonneg_right
      (accum_interval_mono hwa (left_le k t)) hz.le
    have hwt := mul_le_mul_of_nonneg_left hpart (hw t)
    rw [accum_succ,accum_succ,accum_succ]
    by_cases h : k t=k (t+1)
    · have hu : u (t+1)=u t+w t := by
        dsimp only [u]; rw [starts hk t,ite_eq_left h,accum_succ]; ring
      rw [jump,ite_eq_left h,add_zero,hu]
      nlinarith only [ih,hp,hwt]
    · have hu : u (t+1)=0 := by dsimp only [u]; rw [starts hk t,ite_eq_right h,sub_self]
      rw [jump,ite_eq_right h,hu,show f 0=0 by simp [f],add_zero]
      nlinarith only [ih,hp,hwt,hf (u t+w t)]

end LongTails.Proofs.SeparableLogisticCellPrefix
