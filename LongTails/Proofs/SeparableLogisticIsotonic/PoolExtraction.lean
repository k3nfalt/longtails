import LongTails.Proofs.SeparableLogisticIsotonic.PoolClamping
namespace LogisticRenewal.Motif
noncomputable section

def roll (x:ℕ→ℝ) (s n:ℕ) := ∑i∈Finset.range n,x (s+i)
def height (p e:ℕ→ℝ) (s n:ℕ) := roll e s n/roll p s n

lemma roll_add (p:ℕ→ℝ) (s k l:ℕ):roll p s (k+l)=roll p s k+roll p (s+k) l:=by
  simp only [roll,Finset.sum_range_add,Nat.add_assoc]
lemma roll_pos (p:ℕ→ℝ) (pp:∀i,0<p i) (s:ℕ) {n:ℕ} (np:0<n) : 0<roll p s n:=
  Finset.sum_pos (fun i _=>pp (s+i)) ⟨0,Finset.mem_range.mpr np⟩

lemma first_pool (p e:ℕ→ℝ) (pp:∀i,0<p i) (ep:∀i,0<e i) (s:ℕ) {n:ℕ} (np:0<n) :
    ∃k,0<k ∧ k≤n ∧ 0<height p e s k ∧
     (∀l≤n,roll e s l≤height p e s k*roll p s l) ∧
      ∀l≤n-k,roll e (s+k) l≤height p e s k*roll p (s+k) l:=by
  classical
  let f (i:Fin n):=height p e s (i.val+1)
  have ne : (Finset.univ:Finset (Fin n)).Nonempty:= ⟨⟨0,np⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,top⟩:=Finset.exists_max_image Finset.univ f ne
  let k:=i.val+1
  have kp:0<k:=Nat.zero_lt_succ _
  have kn:k≤n:=i.isLt
  have all l (ln:l≤n):roll e s l≤height p e s k*roll p s l:=by
    cases l with
    | zero=>simp [roll]
    | succ j=>
      have bound:=top (⟨j,by omega⟩:Fin n) (Finset.mem_univ _)
      exact (div_le_iff₀ (roll_pos p pp s (Nat.zero_lt_succ _))).mp bound
  refine ⟨k,kp,kn,div_pos (roll_pos e ep s kp) (roll_pos p pp s kp),all,?_⟩
  intro l ln
  have t:=all (k+l) (by omega)
  rw [roll_add e s k l,roll_add p s k l,mul_add] at t
  have eq : height p e s k*roll p s k=roll e s k:=div_mul_cancel₀ _ (roll_pos p pp s kp).ne'
  rw [eq] at t;linarith only [t]

lemma children_price (p e:ℕ→ℝ) (pp:∀i,0<p i) (ep:∀i,0<e i)
    (s k R:ℕ) (kp:0<k)
    (tail : ∀l≤R,roll e (s+k) l≤height p e s k*roll p (s+k) l)
    {C:ℝ} (cert:∀l≤k+R,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→
       ∑i∈Finset.range l,value (p (s+i)) (e (s+i)) (v i)≤C):
    ∀l≤R,∀v:ℕ→ℝ,Monotone v→
      (roll p s k)^2/(roll e s k) + (∑i∈Finset.range l,value (p (s+k+i)) (e (s+k+i)) (v i))≤C:=by
  let U:=roll p s k/roll e s k
  have sp:=roll_pos p pp s kp
  have vp:=roll_pos e ep s kp
  have up : 0<U:=div_pos sp vp
  have zero j (jr:j≤R) : 0≤∑i∈Finset.range j,(p (s+(k+i))-U*e (s+(k+i))):=by
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.add_assoc]
    change 0≤roll p (s+k) j-U*roll e (s+k) j
    have b:=tail j jr
    have step:=mul_le_mul_of_nonneg_left b up.le
    have id : U*height p e s k=1:=by dsimp [U,height];field_simp [sp.ne',vp.ne']
    rwa [←mul_assoc,id,one_mul,←sub_nonneg] at step
  have ax : ∑i∈Finset.range k,value (p (s+i)) (e (s+i)) U=(roll p s k)^2/roll e s k:=by
    simp only [value,Finset.sum_sub_distrib];simp_rw [mul_right_comm (2:ℝ) _ U,mul_comm (e _) (U^2)]
    rw [←Finset.mul_sum,←Finset.mul_sum]
    change 2*U*roll p s k - U^2*roll e s k = _
    dsimp [U];field_simp [vp.ne'];ring
  intro l lr v vm
  have bnd:=residual_capacity (fun i=>p (s+i)) (fun i=>e (s+i)) k R up (fun _=>(ep _).le) zero cert l lr v vm
  simpa only [←Nat.add_assoc,ax] using bnd
end
end LogisticRenewal.Motif
