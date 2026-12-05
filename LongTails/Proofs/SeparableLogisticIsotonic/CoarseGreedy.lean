import LongTails.Proofs.SeparableLogisticIsotonic.CoarseClipping
namespace LogisticRenewal.Motif
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal

def total (a : ℕ→ℝ) (s k : ℕ):=∑i∈Finset.range k,a (s+i)

lemma threshold {a : ℕ→ℝ} {K : ℝ} (one : ∀i,1≤a i) (kp : 0<K) (s : ℕ) :
    ∃k:ℕ,0<k ∧ k≤⌈K⌉₊ ∧ K≤total a s k ∧ total a s (k-1)<K:=by
  classical
  have h : ∃k:ℕ,K≤total a s k:=by
    refine ⟨⌈K⌉₊,(Nat.le_ceil K).trans ?_⟩
    have p:=Finset.sum_le_sum (s:=Finset.range ⌈K⌉₊) (fun i _=>one (s+i))
    simpa [total] using p
  let k:=Nat.find h
  have lo:K≤total a s k:=Nat.find_spec h
  have pos:0<k:=by
    by_contra! z;have k0:k=0:=by omega
    simp [k0,total] at lo;linarith
  refine ⟨k,pos,Nat.find_min' h ?_,lo,not_le.mp (Nat.find_min h (m:=k-1) (by omega))⟩
  have p:=Finset.sum_le_sum (s:=Finset.range ⌈K⌉₊) (fun i _=>one (s+i))
  exact (Nat.le_ceil K).trans (by simpa [total] using p)

lemma shrink {A c K : ℝ} {T : ℕ} (Ap : 1≤A) (kp : 0<K) (good : admissible A c T) :
    ∃J:ℕ,T<⌈K⌉₊*(J+1) ∧ admissible (1+A/K) c J :=by
  classical
  obtain ⟨a, size, price⟩:=good
  let b i:=if i<T then a i else 1
  have one i : 1≤b i:=by dsimp only [b];split <;> first | exact (size _ ‹_›).1 | exact le_rfl
  have cap i : b i≤A:=by dsimp only [b];split <;> first | exact (size _ ‹_›).2 | exact Ap
  choose k pos lim high before using threshold one kp
  let u : ℕ→ℕ := Nat.rec (motive:=fun _=>ℕ) 0 (fun _ t=>t+k t)
  have next j : u (j+1)=u j+k (u j):=rfl
  have start : u 0=0:=rfl
  have inc:StrictMono u:=strictMono_nat_of_lt_succ (fun j=>by rw [next];exact Nat.lt_add_of_pos_right (pos _))
  have short j : u j≤⌈K⌉₊*j:=by
    induction j with
    | zero=>simp [start]
    | succ j ih=>rw [next,Nat.mul_succ];exact Nat.add_le_add ih (lim _)
  let J:=owner u T
  have tail:=owner_slot u start inc T
  have left : u J≤T:=tail.1
  have right : T<u (J+1):=tail.2
  let w j:=total b (u j) (k (u j))/K
  refine ⟨J,right.trans_le (short (J+1)),w,?_,?_⟩
  · intro j _
    have kk:=pos (u j)
    have eq : k (u j)-1+1=k (u j):=by omega
    have h:=before (u j)
    have bd:=cap (u j+(k (u j)-1))
    have sum : total b (u j) (k (u j)) = total b (u j) (k (u j)-1)+b (u j+(k (u j)-1)):=by
      conv_lhs=>rw [←eq]
      exact Finset.sum_range_succ ..
    exact ⟨(one_le_div kp).mpr (high (u j)),(div_le_iff₀ kp).mpr (by rw [add_mul,one_mul,div_mul_cancel₀ _ kp.ne'];linarith)⟩
  · intro l lJ v vp vm
    let t i:=v (owner u i)/K
    have tm : Monotone t:=by
      intro i j ij
      exact div_le_div_of_nonneg_right (vm (monotone_nat_of_le_succ (fun x=>(owner_succ u x).1) ij)) kp.le
    have wend : u l≤T:= (inc.monotone lJ).trans left
    have pay:=price (u l) wend t (fun i=>div_pos (vp _) kp) tm
    have dec (m:ℕ):
        ∑j∈Finset.range m,∑i∈Finset.range (k (u j)),contact (b (u j+i)*t (u j+i))=
        ∑i∈Finset.range (u m),contact (b i*t i):=by
      induction m with
      | zero=>simp [start]
      | succ m ih=>rw [Finset.sum_range_succ,ih,next,Finset.sum_range_add]
    have eq : (∑i∈Finset.range (u l),contact (b i*t i))=∑i∈Finset.range (u l),contact (a i*t i):=by
      apply Finset.sum_congr rfl;intro i hi;simp only [b,ite_eq_left ((Finset.mem_range.mp hi).trans_le wend)]
    rw [←eq,←dec] at pay
    apply le_trans _ pay;apply Finset.sum_le_sum;intro j _
    let r i:=b (u j+i)*t (u j+i)
    have non i : 0≤r i:=mul_nonneg (zero_le_one.trans (one _)) (div_pos (vp _) kp).le
    have rsum : (∑i∈Finset.range (k (u j)),r i)=w j*v j:=by
      have each i (il : i<k (u j)):r i=b (u j+i)*(v j/K):=by
        dsimp only [r,t];rw [owner_at u start inc (Nat.le_add_right ..) (by rw [next];omega)]
      unfold w total
      rw [Finset.sum_congr rfl (fun i hi=>each i (Finset.mem_range.mp hi)),←Finset.sum_mul];ring
    have sq : ∑i∈Finset.range (k (u j)),(r i)^2≤(∑i∈Finset.range (k (u j)),r i)^2:=by
      have each i (hi:i∈Finset.range (k (u j))):r i*r i≤(∑z∈Finset.range (k (u j)),r z)*r i :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun x _=>non x) hi) (non i)
      simpa only [pow_two,Finset.mul_sum] using Finset.sum_le_sum each
    have identity (x:ℝ): contact x=2*x-x^2:=by unfold contact;ring
    change contact (w j*v j)≤∑i∈Finset.range (k (u j)),contact (r i)
    simp_rw [identity,Finset.sum_sub_distrib,←Finset.mul_sum,rsum];rw [rsum] at sq;linarith only [sq]
end
end LogisticRenewal.Motif
