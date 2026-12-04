import LongTails.Proofs.SeparableLogisticGridEpoch
import LongTails.Proofs.SeparableLogisticGridPacking

namespace LongTails.Proofs.SeparableLogisticGridTransfer

open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticEnergyGrid
open LongTails.Proofs.SeparableLogisticCellPrefix
open LongTails.Proofs.SeparableLogisticCellWeights
open LongTails.Proofs.SeparableLogisticGridPacking
open LongTails.Proofs.SeparableLogisticGridEpoch

noncomputable def cost (a : ℕ → ℝ) (b : ℝ) (k : ℕ → ℕ) (t : ℕ) := min (a t) b+b*headWeight k t

lemma accum_shift (a : ℕ → ℝ) (s l : ℕ) : accum a (s+l)-accum a s=accum (fun i => a (s+i)) l := by
  simp only [accum,Finset.sum_range_add,add_sub_cancel_left]

lemma load_nonneg (a E : ℕ → ℝ) (ha : ∀ t,0≤a t) {b : ℝ} (hb : 0≤b) (d t : ℕ) :
    0≤load a E b d t := Finset.sum_nonneg fun _ _ => before_nonneg a ha _ (by positivity) _

lemma local_epoch (a E : ℕ → ℝ) {b K : ℝ} (ha : ∀ t,0≤a t) (hb : 0<b) (hK : 0≤K)
    (hm : Monotone E) (hn : ∀ t,0≤E t) (hs : ∀ t,E (t+1)=E t+(3*(a t)^2+K*a t))
    {d : ℕ} (hd : 64≤d) (hcut : 2^d*K≤b) (s l : ℕ) :
    let k := cell E (b/2^(d-1))
    let b' := b/(2^d)^2
    accum (fun i => Real.exp (-(16384/(d:ℝ)^2)*load a E b d (s+i))*cost a b' k (s+i)) l ≤
      (b+accum (fun i => min (a (s+i)) b) l)/2 := by
  let k := cell E (b/2^(d-1))
  let a' := fun i => a (s+i)
  let E' := fun i => E (s+i)
  let P := fun i => load a E b d (s+i)
  apply epoch hd a' E' P (fun i => headWeight k (s+i)) (fun i => ha (s+i)) hK hb
    (fun i j h => hm (Nat.add_le_add_left h s)) (fun i => hn (s+i)) (fun i => by
      simpa only [E',a',Nat.add_succ] using hs (s+i)) l hcut (fun i => load_nonneg a E ha hb.le _ (s+i))
  · intro t _
    apply Finset.sum_le_sum; intro j _
    exact shifted a ha (cell E (b/2^j)) (by positivity) s t
  · exact fun i => head_nonneg k (s+i)
  · exact heads k (monotone E hm _) s l

lemma transfer (a E f : ℕ → ℝ) (k : ℕ → ℕ) (hk : Monotone k) (hf : ∀ t,0≤f t)
    (hmono : ∀ t,k t=k (t+1) → f (t+1)≤f t) {b K : ℝ} (ha : ∀ t,0≤a t) (hb : 0<b) (hK : 0≤K)
    (hm : Monotone E) (hn : ∀ t,0≤E t) (hs : ∀ t,E (t+1)=E t+(3*(a t)^2+K*a t))
    {d : ℕ} (hd : 64≤d) (hcut : 2^d*K≤b) (T : ℕ) :
    let k' := cell E (b/2^(d-1))
    let f' := fun t => f t*Real.exp (-(16384/(d:ℝ)^2)*load a E b d t)
    accum (fun t => f' t*cost a (b/(2^d)^2) k' t) T ≤ accum (fun t => f t*cost a b k t) T/2 := by
  let k' := cell E (b/2^(d-1))
  let v := fun t => Real.exp (-(16384/(d:ℝ)^2)*load a E b d t)*cost a (b/(2^d)^2) k' t
  let m := fun t => min (a t) b
  have H := abel_bound k hk (fun t => v t-m t/2) f hf hmono (θ:=b/2) (T:=T) (by
    intro t _
    let s := left k t
    let l := (t+1)-s
    have hlen : s+l=t+1 := by have := left_le k t; dsimp [l,s] at *; omega
    rw [← hlen,accum_shift]
    have h := local_epoch a E ha hb hK hm hn hs hd hcut s l
    change accum (fun i => v (s+i)) l ≤ (b+accum (fun i => m (s+i)) l)/2 at h
    simp only [accum,Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul] at h ⊢
    linarith only [h])
  have hdiff : accum (fun t => f t*(v t-m t/2)) T =
      accum (fun t => f t*v t) T-accum (fun t => f t*m t) T/2 := by
    simp only [accum,mul_sub,Finset.sum_sub_distrib,div_eq_mul_inv,← mul_assoc,Finset.sum_mul]
  rw [hdiff] at H
  have hcost : accum (fun t => f t*cost a b k t) T =
      accum (fun t => f t*m t) T+b*accum (fun t => f t*headWeight k t) T := by
    simp only [accum,cost,m,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm (f _) b]
  dsimp only
  simp only [mul_assoc]
  change accum (fun t => f t*v t) T ≤ _
  rw [hcost]; linarith only [H]

end LongTails.Proofs.SeparableLogisticGridTransfer
