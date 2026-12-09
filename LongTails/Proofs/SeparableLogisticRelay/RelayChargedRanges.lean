import LongTails.Proofs.SeparableLogisticRelay.RelayInitialAmplitude
import LongTails.Proofs.SeparableLogisticRelay.CollisionCounts
namespace LogisticUniformCollision.Param
open Replay
lemma range_charge (k h:ℕ) (A:ℝ):
    ∑j∈Finset.range k,(if h≤j then A else 0) = ((k-h:ℕ):ℝ)*A:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [Finset.sum_range_succ,ih]
    by_cases x:h≤k
    · rw [ite_eq_left x,show k+1-h=(k-h)+1 by omega,Nat.cast_add,Nat.cast_one];ring
    · rw [ite_eq_right x,show k+1-h=0 by omega,show k-h=0 by omega];simp
lemma interleaved_charge {B:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (p:ℕ→ℝ)
    (h:∀j≤rounds B,p j≤ (1/10^20)+(if shell (rounds B)≤j then 23 else 0)+
      (if rounds B-⌈100*(Real.log B+11)⌉₊≤j then Real.log B+3 else 0)) :
    3*(Real.log B+3)+11*∑j∈Finset.range (rounds B+1),p j≤B/10^6:=by
  let J:=rounds B;let K:=⌈100*(Real.log B+11)⌉₊
  have eq:=Finset.sum_le_sum (s:=Finset.range (J+1)) (fun j hj=>h j (by have t:=Finset.mem_range.mp hj;omega))
  change ∑j∈Finset.range (J+1),p j≤∑j∈Finset.range (J+1),((1/10^20:ℝ)+(if shell J≤j then 23 else 0)+(if J-K≤j then Real.log B+3 else 0)) at eq
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,range_charge,range_charge] at eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at eq
  obtain ⟨_,VN,_,_,rs,sh,_,_,_⟩:=counts large
  have Jb:(J:ℝ)<2*B+1:=Nat.ceil_lt_add_one (by positivity : (0:ℝ)≤2*B)
  have r:(J+1-shell J:ℕ)=J-shell J+1:=by change shell J≤J at sh;omega
  have Kb:(K:ℝ)<100*(Real.log B+11)+1:=Nat.ceil_lt_add_one (by linarith only [lg])
  have kk:J+1-(J-K)≤K+1:=by omega
  have kr:((J+1-(J-K):ℕ):ℝ)≤(K:ℝ)+1:=by exact_mod_cast kk
  have g:=mul_le_mul_of_nonneg_right kr (show 0≤Real.log B+3 by linarith only [lg])
  have kmul:=mul_le_mul_of_nonneg_right Kb.le (show 0≤Real.log B+3 by linarith only [lg])
  let rr:=((J+1-shell J:ℕ):ℝ)
  have rcap:rr≤300*10^(-12:ℤ)*(9*B)+2:=by
    change ((J+1-shell J:ℕ):ℝ)≤_;rw [r,Nat.cast_add,Nat.cast_one]
    change ((J-shell J:ℕ):ℝ)≤251*μ*V J at rs
    change V J≤9*B at VN
    norm_num [μ] at rs ⊢;linarith only [rs,VN,large]
  have main:=LogisticUniformRelay.total_charge (B:=B) (l:=Real.log B+12) (r:=rr) (h:=11*((J:ℝ)+1)) large
    (by linarith only [lg]) le_rfl (by dsimp only [rr];positivity) rcap (by linarith only [Jb,large])
  change 3*(Real.log B+3)+11*∑j∈Finset.range (J+1),p j≤_
  change ∑j∈Finset.range (J+1),p j≤((J+1:ℕ):ℝ)*(1/10^20)+rr*23+((J+1-(J-K):ℕ):ℝ)*(Real.log B+3) at eq
  rw [Nat.cast_add,Nat.cast_one] at eq
  nlinarith only [eq,main,kmul,g,lg]
end LogisticUniformCollision.Param
