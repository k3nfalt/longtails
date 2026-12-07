import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ScoreSchedule

open LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticSparseCycle.Schedule
variable {I:Type*} [Fintype I] [DecidableEq I] {G:I→I→ℝ} {f s a:ℝ}

lemma chain (net:Network G f s) (ap:0 ≤ a)(au:a ≤ 1)
    (A:ℕ→I)(pos:I→ℕ)(N:ℕ)(idx:∀j ≤ N,pos (A j)=j)
    (edge:∀j<N,G (A j) (A (j+1)) ≤ -a ∧ G (A (j+1)) (A j) ≤ -a)
    (d t i:ℕ)(fits:i+d ≤ N)(v:I→ℝ)(vn:∀j,0 ≤ v j):
    ∃l:List I,(t+d).choose d ≤ (A i::l).length ∧ (∀j∈l,i ≤ pos j) ∧
      pivots G ((a^2)^t*a^d*v (A i)) (A i::l) v:=by
  generalize eq:d+t=k
  induction k using Nat.strong_induction_on generalizing d t i v with
  | h k ih =>
    have a2:a^2 ≤ 1:=pow_le_one₀ ap au
    have raw:(a^2)^t*a^d*v (A i) ≤ v (A i):=by
      have b:=mul_le_mul (pow_le_one₀ (sq_nonneg a) a2 (n:=t)) (pow_le_one₀ ap au (n:=d)) (pow_nonneg ap _) zero_le_one
      simpa using mul_le_mul_of_nonneg_right b (vn (A i))
    cases d with
    | zero=>exact ⟨[],by simp,by simp,by simpa [pivots] using raw⟩
    | succ d =>
      cases t with
      | zero=>exact ⟨[],by simp,by simp,by simpa [pivots] using raw⟩
      | succ t =>
        let u:=next G (A i) v
        have up:=nextPos net (A i) vn
        have edges:=edge i (by omega)
        have child:a*v (A i) ≤ u (A (i+1)):=transfer vn edges.1
        obtain ⟨l,ll,ls,lvalid⟩:=ih (d+(t+1)) (by omega) d (t+1) (i+1) (by omega) u up rfl
        let w:=next G (A (i+1)) u
        have wp:=nextPos net (A (i+1)) up
        have restored:a^2*v (A i) ≤ w (A i):=by
          rw [pow_two,mul_assoc]
          exact (mul_le_mul_of_nonneg_left child ap).trans (transfer up edges.2)
        have skip:A i∉l:=fun mem=>by have h:=ls _ mem;rw [idx i (by omega)] at h;omega
        let z:=endState G l w
        have zp:=finalPos net l wp
        have reserve:=(restored.trans (survives net l wp (A i) skip))
        obtain ⟨r,rl,rs,rvalid⟩:=ih (d+1+t) (by omega) (d+1) t i fits z zp rfl
        let price:=(a^2)^(t+1)*a^(d+1)*v (A i)
        have left:price ≤ (a^2)^(t+1)*a^d*u (A (i+1)):=by
          calc _=((a^2)^(t+1)*a^d)*(a*v (A i)):=by dsimp only [price];rw [pow_succ a];ring
               _≤_:=mul_le_mul_of_nonneg_left child (by positivity)
        have right:price ≤ (a^2)^t*a^(d+1)*z (A i):=by
          calc _=((a^2)^t*a^(d+1))*(a^2*v (A i)):=by dsimp only [price];rw [pow_succ (a^2)];ring
               _≤_:=mul_le_mul_of_nonneg_left reserve (by positivity)
        refine ⟨(A (i+1)::l)++(A i::r),?_,?_,⟨raw,(pivots_append ..).mpr ⟨pivots_mono _ left _ _ lvalid,pivots_mono _ right _ _ rvalid⟩⟩⟩
        · rw [show t+1+(d+1)=(t+(d+1))+1 by omega,Nat.choose_succ_succ]
          rw [show t+1+d=t+(d+1) by omega] at ll
          change (t+(d+1)).choose d+(t+(d+1)).choose (d+1) ≤ _
          simp only [List.length_cons,List.length_append] at ll rl ⊢;omega
        · intro j mem
          rcases List.mem_append.mp mem with left|right
          · rcases List.mem_cons.mp left with h|h
            · rw [h,idx (i+1) (by omega)];omega
            · exact (Nat.le_succ i).trans (ls j h)
          · rcases List.mem_cons.mp right with h|h
            · rw [h,idx i (by omega)]
            · exact rs j h
end LongTails.Proofs.SeparableLogisticSparseCycle.Schedule

open LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticSparseCycle.Ring
variable {r:ℕ} [NeZero r]
noncomputable def G (f b:ℝ)(i j:Fin r) := (if i=j then 1+f else 0)-f-(if i+1=j then b else 0)-(if j+1=i then b else 0)

lemma ringNet (rr:2 ≤ r) {b f:ℝ}(fp:0 ≤ f)(bp:0 ≤ b)(cap:(r:ℝ)*f+2*b ≤ 1):
    Network (G (r:=r) f b) f (1-((r:ℝ)-1)*f-2*b) ∧
      ∀j:Fin r,G f b j (j+1) ≤ -b :=by
  have one:(1:Fin r)≠0:=by intro z;have eq:=congrArg Fin.val z;change 1%r=0 at eq;rw [Nat.mod_eq_of_lt rr] at eq;omega
  have next (i:Fin r):i+1≠i:=fun h=>one (add_eq_left.mp h)
  have diag(i:Fin r):G f b i i=1:=by simp [G,next]
  have neg (i j:Fin r)(ne:j≠i):G f b i j ≤ -f:=by
    dsimp only [G];rw [ite_eq_right (Ne.symm ne)];split_ifs <;> linarith only [bp]
  have r0:(1:ℝ) ≤ r:=by exact_mod_cast (by omega:1 ≤ r)
  have cap':f+2*b ≤ 1:=by nlinarith only [cap,mul_le_mul_of_nonneg_right r0 fp]
  constructor
  · constructor
    · intro i j;by_cases e:i=j
      · subst j;rfl
      · dsimp only [G];rw [ite_eq_right e,ite_eq_right (Ne.symm e)];ring
    · exact diag
    · intro i
      have minus(j:Fin r):(j+1=i) ↔ j=i-1:=by exact eq_sub_iff_add_eq.symm
      simp only [G,Finset.sum_sub_distrib,minus,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    · exact neg
    · intro i j;by_cases eq:j=i
      · subst j;rw [diag];norm_num
      · rw [abs_of_nonpos ((neg i j eq).trans (neg_nonpos.mpr fp))]
        dsimp only [G];rw [ite_eq_right (Ne.symm eq)];split_ifs <;> linarith only [cap',bp]
    · nlinarith only [cap,fp]
    · exact fp
  · intro j;dsimp only [G];rw [ite_eq_right (Ne.symm (next j)),ite_eq_left rfl];split_ifs <;> linarith only [bp,fp]

lemma visits (rr:2 ≤ r) {b f:ℝ}(fp:0 ≤ f)(bp:0 ≤ b)(cap:(r:ℝ)*f+2*b ≤ 1)
    (k:ℕ)(kr:k ≤ r-1)(t:ℕ)(v:Fin r→ℝ)(vn:∀j,0 ≤ v j):
    ∃ l:List (Fin r),(t+k).choose k ≤ l.length ∧
      pivots (G f b) ((b^2)^t*b^k*v 0) l v:=by
  obtain ⟨net,links⟩:=ringNet rr fp bp cap
  let A:ℕ→Fin r:=fun j=>Fin.ofNat r j
  have rank (j:ℕ)(j0:j ≤ r-1): (A j).val=j:=by simp [A,Fin.ofNat,Nat.mod_eq_of_lt (show j<r by omega)]
  have edges(j:ℕ)(_:j<r-1): G f b (A j) (A (j+1)) ≤ -b ∧ G f b (A (j+1)) (A j) ≤ -b:=by
    have nh:A (j+1)=A j+1:=by apply Fin.ext;change (j+1)%r=(j%r+(1%r))%r;exact Nat.add_mod ..
    rw [nh];exact ⟨links _,(net.symmetric _ _).le.trans (links _)⟩
  have bu:b ≤ 1:=by linarith only [cap,bp,mul_nonneg (Nat.cast_nonneg r) fp]
  obtain ⟨l,len,_,good⟩:=LongTails.Proofs.SeparableLogisticSparseCycle.Schedule.chain net bp bu A Fin.val (r-1) rank edges k t 0 (by omega) v vn
  exact ⟨A 0::l,len,by simpa [A,Fin.ofNat] using good⟩
end LongTails.Proofs.SeparableLogisticSparseCycle.Ring
