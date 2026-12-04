import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousPolicy
import LongTails.Proofs.SeparableLogisticScalarPlan
noncomputable section
namespace LogisticRenewal.Simultaneous
open LongTails.Proofs SeparableLogisticScalarChunks SeparableLogisticScalarLottery SeparableLogisticScalarEnergy SeparableLogisticScalarCoverage
lemma energy_one {a:ℕ→ℝ} {N s e:ℕ} {b:ℝ} (Q:Partition a N b) (p:Coins N) (en:e≤N)
    (an:∀i<N,0≤a i) (left:s=0 ∨ p (label Q (s-1))=false) (right:0<e ∧ p (label Q (e-1))=false)
    (i:ℕ) (im:i∈Finset.Ico s e) : factor Q p i*a i≤mass a s e := by
  classical
  obtain ⟨si,ie⟩:=Finset.mem_Ico.mp im
  have iz:=an i (ie.trans_le en)
  have ⟨jl,hm⟩:=inside Q (ie.trans_le en)
  obtain ⟨li,ir⟩:=Finset.mem_Ico.mp hm
  unfold factor
  split
  next h=>
    obtain ⟨coin,ready⟩:=h
    have l:s≤Q.stop (cell Q i):=by
      rcases left with l|l
      · omega
      · by_contra! bad
        have cross:=same Q jl (s:=s-1) (i:=i) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩) hm
        rw [cross,coin] at l;contradiction
    have r:Q.stop (cell Q i+1)≤e:=by
      by_contra! bad
      have cross:=same Q jl (s:=e-1) (i:=i) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩) hm
      have h':=right.2
      rw [cross,coin] at h';contradiction
    have sub:=Finset.Ico_subset_Ico l r
    have bd:=Finset.sum_le_sum_of_subset_of_nonneg (f:=a) sub (fun i hi _=>an i ((Finset.mem_Ico.mp hi).2.trans_le en))
    have lim:=ready.2.2 i hm
    exact (show 4*a i≤1024*b by linarith only [lim]).trans (ready.1.trans bd)
  next _=>
    rw [one_mul];exact Finset.single_le_sum (fun i hi=>an _ ((Finset.mem_Ico.mp hi).2.trans_le en)) im
def coins {J N:ℕ} (s:Mask J N) (k:Fin J):Coins N:=fun l=>decide (s (k,l)=0)
def coeff {N J:ℕ} (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (s:Mask J N) (i:ℕ):ℝ:=
  if hi:i<N then let k:=bucket a cap ⟨i,hi⟩; factor (Q k) (coins s k) i else 1
lemma coeff_ge {N J:ℕ} (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (s:Mask J N) (i:ℕ) :1≤coeff a cap Q s i:=by
  unfold coeff;split
  · dsimp only;unfold factor;split <;> norm_num
  · rfl
lemma group {N J l r:ℕ} (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (s:Mask J N)
    (en:r≤N) (left:l=0 ∨ safe Q (l-1) s) (right:0<r ∧ safe Q (r-1) s):
    (∑i∈Finset.Ico l r,coeff a cap Q s i*(a i)^2)≤(mass a l r)^2:=by
  classical
  have each i (h:i∈Finset.Ico l r):coeff a cap Q s i*a i≤mass a l r:=by
    have hn: i<N:=(Finset.mem_Ico.mp h).2.trans_le en
    let k:=bucket a cap ⟨i,hn⟩
    rw [coeff,dite_eq_left hn]
    apply energy_one (Q k) (coins s k) en (fun j hj=>zero_le_one.trans (cap _ hj).1) _ _ i h
    · rcases left with h|h
      · exact Or.inl h
      · exact Or.inr (by simpa only [coins,decide_eq_false_iff_not] using h k)
    · exact ⟨right.1,by simpa only [coins,decide_eq_false_iff_not] using right.2 k⟩
  have cell (i) (h:i∈Finset.Ico l r):coeff a cap Q s i*(a i)^2≤a i*mass a l r :=
    (show coeff a cap Q s i*(a i)^2=a i*(coeff a cap Q s i*a i) by ring).le.trans
      (mul_le_mul_of_nonneg_left (each i h) (zero_le_one.trans (cap _ ((Finset.mem_Ico.mp h).2.trans_le en)).1))
  have total:=Finset.sum_le_sum cell
  rw [←Finset.sum_mul] at total
  exact total.trans_eq (by unfold mass;ring)
end LogisticRenewal.Simultaneous
end
