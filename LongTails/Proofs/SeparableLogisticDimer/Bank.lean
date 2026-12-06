import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ScoreSchedule
open LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section
variable {I:Type*}[Fintype I][DecidableEq I] {G:I→I→ℝ}{s f a p:ℝ} {n₀:ℕ}

lemma bank (net:Network G f s)(pp:0≤p)(pu:p≤1)(ap:0≤a)(au:a≤p)
    (A B:ℕ→I)(edge:∀i,G (A i) (B i)≤ -p)(nextEdge:∀i,G (B i) (A (i+1))≤ -a)
    (sym:∀i j,G i j=G j i)(pos:I→ℕ)(la:∀i≤n₀,pos (A i)=i)(lb:∀i≤n₀,pos (B i)=i)
    (d t i:ℕ)(endK:i+d≤n₀)(v:I→ℝ)(vn:∀j,0≤v j):
    ∃l:List I,(t+d).choose d≤l.length ∧ (∀j∈l,i≤pos j) ∧
      pivots G ((p^2)^t*(p*a)^d*v (A i)) l v:=by
  generalize count:d+t=h
  induction h using Nat.strong_induction_on generalizing d t i v with
  | h h ih =>
    have ql:p^2≤1:=pow_le_one₀ pp pu
    have al:p*a≤1:=(mul_le_of_le_one_left ap pu).trans (au.trans pu)
    have raw:(p^2)^t*(p*a)^d*v (A i)≤v (A i):=by
      have z:=mul_le_mul (pow_le_one₀ (sq_nonneg _) ql (n:=t)) (pow_le_one₀ (mul_nonneg pp ap) al) (pow_nonneg (mul_nonneg pp ap) d) zero_le_one
      simpa using mul_le_mul_of_nonneg_right z (vn _)
    have hi:=la i (by omega)
    cases d with
    | zero=>exact ⟨[A i],by simp,by simpa using hi.ge,by simpa [pivots] using raw⟩
    | succ d=>
      cases t with
      | zero=>exact ⟨[A i],by simp,by simpa using hi.ge,by simpa [pivots] using raw⟩
      | succ t=>
        let u:=next G (A i) v
        let w:=next G (B i) u
        have un:=nextPos net (A i) vn
        have wn:=nextPos net (B i) un
        have mate:p*v (A i)≤u (B i):=transfer vn (edge i)
        have reserve:p^2*v (A i)≤w (A i):=by
          rw [pow_two,mul_assoc]
          exact (mul_le_mul_of_nonneg_left mate pp).trans (transfer un (by rw [sym (B i) (A i)];exact edge i))
        have child:(p*a)*v (A i)≤w (A (i+1)):=by
          have z: a*(p*v (A i))≤w (A (i+1)):=(mul_le_mul_of_nonneg_left mate ap).trans (transfer un (nextEdge i))
          linarith only [z]
        obtain ⟨l,ll,ls,good⟩:=ih (d+(t+1)) (by omega) d (t+1) (i+1) (by omega) w wn rfl
        have skip:A i∉l:=fun hl=>by have z:=ls _ hl;omega
        let z:=endState G l w
        have zw:=finalPos net l wn
        have zv:=reserve.trans (survives net l wn (A i) skip)
        obtain ⟨r,rr,rs,g2⟩:=ih (d+1+t) (by omega) (d+1) t i endK z zw rfl
        let price:=(p^2)^(t+1)*(p*a)^(d+1)*v (A i)
        have left:price≤(p^2)^(t+1)*(p*a)^d*w (A (i+1)):=by
          calc _=((p^2)^(t+1)*(p*a)^d)*((p*a)*v (A i)):=by dsimp only [price];rw [pow_succ (p*a)];ring
               _≤_:=mul_le_mul_of_nonneg_left child (by positivity)
        have right:price≤(p^2)^t*(p*a)^(d+1)*z (A i):=by
          calc _=((p^2)^t*(p*a)^(d+1))*(p^2*v (A i)):=by dsimp only [price];rw [pow_succ (p^2)];ring
               _≤_:=mul_le_mul_of_nonneg_left zv (by positivity)
        have mr:price≤u (B i):=by
          have one:(p^2)^t*(p*a)^(d+1)≤1:=(mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _) (pow_le_one₀ (mul_nonneg pp ap) al)).trans (pow_le_one₀ (sq_nonneg _) ql)
          have z1:p^2≤p:=by nlinarith only [mul_le_of_le_one_right pp pu]
          have mm:=mul_le_mul one z1 (sq_nonneg _) zero_le_one
          have rhs:=mul_le_mul_of_nonneg_right mm (vn (A i))
          dsimp only [price];rw [pow_succ (p^2)];nlinarith only [rhs,mate]
        refine ⟨A i::B i::(l++r),?_,?_,⟨raw,mr,(pivots_append ..).mpr ⟨pivots_mono _ left _ _ good,pivots_mono _ right _ _ g2⟩⟩⟩
        · rw [show t+1+(d+1)=(t+(d+1))+1 by omega,Nat.choose_succ_succ]
          simp only [List.length_cons,List.length_append]
          rw [show t+1+d=t+(d+1) by omega] at ll;change (t+(d+1)).choose d+(t+(d+1)).choose (d+1)≤_ ;omega
        · intro j mem;rcases List.mem_cons.mp mem with eq|rest
          · exact eq ▸ hi.ge
          rcases List.mem_cons.mp rest with eq|rest
          · exact eq ▸ (lb i (by omega)).ge
          rcases List.mem_append.mp rest with inL|inR
          · exact (Nat.le_succ i).trans (ls _ inL)
          · exact rs _ inR
end
end LongTails.Proofs.SeparableLogisticDimer
