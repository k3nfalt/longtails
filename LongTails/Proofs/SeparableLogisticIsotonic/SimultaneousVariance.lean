import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousMean
noncomputable section
namespace LogisticRenewal.Simultaneous
variable {ι β:Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
lemma centered {b:β} (w:ι→ℝ) (cap:ℝ) (wn:∀i,0≤w i) (wb:∀i,w i≤cap):
   (∑s:ι→β,(cardR β*gain b w s-∑i,w i)^2)≤cardR (ι→β)*cardR β*(cap*∑i,w i):=by
  classical
  let d:=cardR β
  let cnt:=cardR (ι→β)
  let p (s:ι→β) (i:ι):ℝ:=if s i=b then w i else 0
  have dn:0≤d:=Nat.cast_nonneg _
  have nn:0≤cnt:=Nat.cast_nonneg _
  have row (i j:ι): d^2*(∑s:ι→β,p s i*p s j)≤cnt*(w i*w j)+(if i=j then cnt*d*(cap*w i) else 0):=by
    by_cases eq:i=j
    · subst j;rw [ite_eq_left rfl]
      have raw (s:ι→β):p s i*p s i=(if s i=b then w i*w i else 0):=by by_cases hi:s i=b <;> simp [p,hi]
      simp_rw [raw]
      have one:=single i b (w i*w i)
      change d*(∑s:ι→β,if s i=b then w i*w i else 0)=cnt*(w i*w i) at one
      rw [pow_two,mul_assoc,one]
      have bound:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (wb i) (wn i)) (mul_nonneg nn dn)
      nlinarith only [bound,mul_nonneg nn (mul_nonneg (wn i) (wn i))]
    · rw [ite_eq_right eq,add_zero]
      have raw (s:ι→β):p s i*p s j=(if s i=b ∧ s j=b then w i*w j else 0):=by by_cases ii:s i=b <;> by_cases jj:s j=b <;> simp [p,ii,jj]
      simp_rw [raw];exact (pair i j (Ne.symm eq) b (w i*w j)).le
  let tot:=∑i,w i
  have sqSum (s:ι→β): (gain b w s)^2=∑i,∑j,p s i*p s j:=by
    dsimp only [gain,p];rw [pow_two,Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum]
  have h:(∑i,∑j,d^2*(∑s:ι→β,p s i*p s j))≤∑i,∑j,(cnt*(w i*w j)+(if i=j then cnt*d*(cap*w i) else 0)):=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>row i j))
  have h2:(d^2*∑s:ι→β,(gain b w s)^2)≤cnt*tot^2+cnt*d*(cap*tot):=by
    simp_rw [sqSum]
    calc
      _ = ∑i,∑j,d^2*(∑s:ι→β,p s i*p s j):=by
        simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
      _ ≤ _:=h
      _ = _:=by
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
        dsimp only [tot];rw [pow_two,Finset.sum_mul,Finset.mul_sum]
        simp_rw [Finset.mul_sum]
  have sd:=mean b w
  change d * ∑s:ι→β,gain b w s=cnt*tot at sd
  change (∑s:ι→β,(d*gain b w s-tot)^2)≤_
  have ide (s:ι→β):(d*gain b w s-tot)^2=d^2*(gain b w s)^2-2*tot*d*gain b w s+tot^2:=by ring
  simp_rw [ide];rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change d^2*(∑s:ι→β,(gain b w s)^2)-2*tot*d*(∑s:ι→β,gain b w s)+cnt*tot^2≤cnt*d*(cap*tot)
  nlinarith only [h2,congrArg (fun x:ℝ=>2*tot*x) sd]
end LogisticRenewal.Simultaneous
end
