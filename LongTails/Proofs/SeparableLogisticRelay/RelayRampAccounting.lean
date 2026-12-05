import LongTails.Proofs.SeparableLogisticRelay.RelayLaunchDose
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmStripStep
namespace LogisticUniformCollision.Balanced
open Replay Real Set LogisticUniformRelay
lemma integral (B:ℝ) (f:Frame) (w:State) (k:f.k=4) (n:ℕ):
    let p:=orbit B f w;let q:=fun i a=>weights B f (p i) a
    y f (p n) B-y f w B=(B*f.δ)*((∑i∈Finset.range n,q i 1)-4*∑i∈Finset.range n,q i 2) ∧
    (p n).h-w.h=f.s*∑i∈Finset.range n,q i 2:=by
  intro p q
  induction n with
  | zero=>simp [p,orbit]
  | succ n ih=>
    obtain ⟨_,en,h⟩:=Reset.raw_step B f w n
    rw [k] at en
    change (p (n+1)).E=(p n).E+f.δ*(q n 1-4*q n 2) at en
    change (p (n+1)).h=(p n).h+f.s*q n 2 at h
    dsimp only [y] at ih ⊢
    simp only [Finset.sum_range_succ];constructor <;> nlinarith only [ih.1,ih.2,h,congrArg (fun t:ℝ=>B*t) en]
lemma log_energy {β:ℝ} (_b:0≤β) (sm:β≤1/100) (x y:ℝ) (imp:y-x∈Icc (-β) (2*β)):
    Real.exp x/2≤Real.exp y ∧ Real.exp y≤2*Real.exp x:=by
  have eq:Real.exp y=Real.exp x*Real.exp (y-x):=by rw [←Real.exp_add];ring_nf
  have lb:1/2≤Real.exp (y-x):=by linarith only [Real.add_one_le_exp (y-x),imp.1,sm]
  have hi:Real.exp (y-x)≤2:=by
    by_cases no:y-x≤0
    · linarith only [Real.exp_le_one_iff.mpr no]
    · have v:=exp_upper (le_of_not_ge no) (by linarith only [imp.2,sm])
      linarith only [v,imp.2,sm]
  rw [eq];exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left lb (Real.exp_pos x).le],by nlinarith only [mul_le_mul_of_nonneg_left hi (Real.exp_pos x).le]⟩
lemma cold_sum {B:ℝ} {r:ℕ→ℝ} (b:0<B) (n:ℕ) (q:∀ i < n,0≤r i ∧ B*r i≤1):
    (∑i∈Finset.range n,r i)∈Icc (0:ℝ) (n/B):=by
  refine ⟨Finset.sum_nonneg (fun i hi=>(q i (Finset.mem_range.mp hi)).1),?_⟩
  have up:∑i∈Finset.range n,r i≤∑_i∈Finset.range n,1/B:=Finset.sum_le_sum (fun i hi=>
    (le_div_iff₀ b).mpr (by simpa only [mul_comm] using (q i (Finset.mem_range.mp hi)).2))
  simpa [div_eq_mul_inv] using up
end LogisticUniformCollision.Balanced
