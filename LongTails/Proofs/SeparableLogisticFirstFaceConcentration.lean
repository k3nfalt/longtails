import LongTails.Proofs.SeparableLogisticWeakPairs

namespace LongTails.Proofs.SeparableLogisticFirstFaceConcentration

lemma concentration {n S W : ℝ} (large : 10^6≤n) (init : n/2≤S) (wp : 0≤W)
    (energy : W^2≤n^2/4+(n+1)*(S-n/2))
    (angle : 2*n*(S^2-W^2)≤9*S^2) :
    S-n/2≤n/100 ∧ 19*S/20≤W ∧ S-W≤6/5 := by
  let d:=S-n/2
  have np : 0<n := by linarith only [large]
  have sp : 0<S := by linarith only [np,init]
  have de : d^2-d≤S^2-W^2 := by dsimp only [d];nlinarith only [energy]
  have small : d≤n/100 := by
    by_contra! big
    have dp : 2≤d := by linarith only [large,big]
    have sn : S≤51*d := by dsimp only [d] at big ⊢;linarith only [big]
    have ss:=mul_self_le_mul_self sp.le sn
    have ed : d^2/2 ≤ d^2-d := by nlinarith only [mul_nonneg (by linarith : 0≤d-2) (by linarith : 0≤d)]
    have e:=mul_le_mul_of_nonneg_left (ed.trans de) (show 0≤2*n by positivity)
    have pos:=mul_pos (show 0<n-23409 by linarith only [large]) (sq_pos_of_pos (by linarith only [dp] : 0<d))
    nlinarith only [angle,e,ss,pos]
  have nw : 19*S/20≤W := by
    by_contra! away
    have loss : 39*S^2/400<S^2-W^2 := by nlinarith only [mul_self_lt_mul_self wp away]
    have q:=mul_lt_mul_of_pos_left loss (show 0<2*n by positivity)
    have pos:=mul_pos (show 0<78*n-3600 by linarith only [large]) (sq_pos_of_pos sp)
    nlinarith only [q,angle,pos]
  refine ⟨small,nw,?_⟩
  by_contra! expensive
  have prod:=mul_nonneg (show 0≤S-W-6/5 by linarith only [expensive])
    (show 0≤S+W by linarith only [sp,wp])
  have low : (117/50:ℝ)*S≤S^2-W^2 := by nlinarith only [prod,nw]
  have cost:=mul_le_mul_of_nonneg_left low (show 0≤2*n by positivity)
  have hi : S≤51*n/100 := by dsimp only [d] at small;linarith only [small]
  have cap:=mul_le_mul_of_nonneg_right hi sp.le
  nlinarith only [cost,cap,angle,mul_pos np sp]

lemma exposed {n : ℕ} (w h : Fin n → ℝ) {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (weights : ∀ l,1/2≤w l) (dots : ∀ l,h l≤1) (hi : h i≤1/100) (hj : h j≤1/100)
    (loss : ∑ l,w l*(1-h l)≤6/5) : 1/2≤h k := by
  have nonneg (l : Fin n) : 0≤w l*(1-h l) :=
    mul_nonneg (by linarith only [weights l]) (sub_nonneg.mpr (dots l))
  have sub:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun l=>w l*(1-h l))
    (Finset.subset_univ ({i,j,k}:Finset (Fin n))) (fun l _ _=>nonneg l)
  simp only [Finset.sum_insert (show i∉({j,k}:Finset (Fin n)) by simp [ij,ik]),
    Finset.sum_insert (show j∉({k}:Finset (Fin n)) by simp [jk]),Finset.sum_singleton] at sub
  have bounds (l : Fin n) := mul_le_mul_of_nonneg_right (weights l) (sub_nonneg.mpr (dots l))
  linarith only [sub,loss,bounds i,bounds j,bounds k,hi,hj]

end LongTails.Proofs.SeparableLogisticFirstFaceConcentration
