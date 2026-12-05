import LongTails.Proofs.SeparableLogisticIsotonic.ThermalUnroll
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic

def ends (k : ℕ→ℕ) (j : ℕ):=∑i∈Finset.range j,k i
lemma next (k : ℕ→ℕ) (j : ℕ) : ends k (j+1)=ends k j+k j:=Finset.sum_range_succ ..
lemma empty (k : ℕ→ℕ) : ends k 0=0:=by simp [ends]
lemma increasing (k : ℕ→ℕ) (kp : ∀j,0<k j) : StrictMono (ends k):=by
  apply strictMono_nat_of_lt_succ;intro j;rw [next];exact Nat.lt_add_of_pos_right (kp j)

lemma join (f : ℕ→ℝ) (k : ℕ→ℕ) (l : ℕ) :
    ∑j∈Finset.range l,∑i∈Finset.range (k j),f (ends k j+i) =
      ∑i∈Finset.range (ends k l),f i:=by
  induction l with
  | zero => simp [empty]
  | succ l ih => rw [Finset.sum_range_succ,ih,next,Finset.sum_range_add]

lemma word (k : ℕ→ℕ) (kp : ∀j,0<k j) (w : ℕ→ℝ) (J : ℕ) {C : ℝ} (cn : 0≤C)
    (cert : ∀l≤J,∀v : ℕ→ℝ,(∀j,0<v j) → Monotone v →
      ∑j∈Finset.range l,k j*contact (w j*v j) ≤ C) :
    ∀T≤ends k J,∀v : ℕ→ℝ,(∀i,0<v i) → Monotone v →
       ∑i∈Finset.range T,contact (w (owner (ends k) i)*v i)≤C :=by
  intro T tm v vp vm
  cases T with
  | zero => simpa using cn
  | succ t =>
    let u:=ends k
    let l:=owner u t
    let r:=fun j=>if j=l then (t+1)-u l else k j
    have mono : StrictMono u:=increasing k kp
    have slot:=owner_slot u (empty k) mono t
    change u l≤t ∧ t<u (l+1) at slot
    change t+1≤u J at tm
    have lJ : l<J:=lt_of_not_ge (fun ge=>by have q : u J≤u l:=mono.monotone ge;omega)
    have pos j : 0<r j:=by dsimp only [r];split <;> first | omega | exact kp _
    have eq j (jl : j<l) : r j=k j:=ite_eq_right jl.ne
    have endp : r l≤k l:=by
      simp only [r,ite_eq_left rfl];rw [show u (l+1)=u l+k l from next k l] at slot;omega
    have below j : r j≤k j:=by by_cases eq':j=l;subst j;exact endp;simp [r,eq']
    let f i:=contact (w (owner u i)*v i)
    have state j i (ir : i<r j) : owner u (u j+i)=j:=by
      apply owner_at u (empty k) mono (by omega)
      rw [show u (j+1)=u j+k j from next k j];have a:=below j;omega
    have all:=unroll k w J cert l lJ r pos eq endp (fun j i=>v (u j+i))
      (fun _ _ _=>vp _) (fun j j' jj i ii i' _=>vm (by
        have p:=mono.monotone (show j+1≤j' by omega);have rj:=below j
        rw [show u (j+1)=u j+k j from next k j] at p;omega))
    have cash j : (∑i∈Finset.range (r j),contact (w j*v (u j+i)))=∑i∈Finset.range (r j),f (u j+i):=by
      apply Finset.sum_congr rfl;intro i hi;dsimp only [f];rw [state j i (Finset.mem_range.mp hi)]
    simp_rw [cash] at all
    rw [Finset.sum_range_succ] at all
    have full : (∑j∈Finset.range l,∑i∈Finset.range (r j),f (u j+i)) =
        ∑i∈Finset.range (u l),f i :=by
      rw [←join f k l];apply Finset.sum_congr rfl;intro j hj;rw [eq j (Finset.mem_range.mp hj)]
    rw [full,←Finset.sum_range_add] at all
    have stop : u l+r l=t+1:=by simp only [r,ite_eq_left rfl];omega
    rwa [stop] at all
end
end LogisticRenewal.Thermal
