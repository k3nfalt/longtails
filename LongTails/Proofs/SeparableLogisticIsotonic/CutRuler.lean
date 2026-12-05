import LongTails.Proofs.SeparableLogisticIsotonic.Ruler

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutRuler

open LogisticRenewal.Isotonic Ruler
open LogisticRenewal.Thermal (maximum envelope)

def word (b:ℝ) : ℕ→Block
  | 0 => ⟨0,fun _=>1⟩
  | j+1 => let u:=word b j; append (append u (single (b^j))) u

lemma finish_at {u:Block} {R x:ℝ} (wn:∀i<u.len,1≤u.a i) (hi:mass u≤R*x)
    (v:ℕ→ℝ) (vn:∀i,0≤v i) (vm:Monotone v) :
    fee (append u (single x)) (u.len+1) v≤(1+R)^2 := by
  rw [join]
  have h:=Finset.sum_le_sum (s:=Finset.range u.len) (g:=fun i=>u.a i*(2*v u.len)) (fun i hi=>by
    have m:=mul_le_mul_of_nonneg_left (vm (Finset.mem_range.mp hi).le) (zero_le_one.trans (wn i (Finset.mem_range.mp hi)))
    change contact (u.a i*v i)≤_; unfold contact; nlinarith only [m,sq_nonneg (u.a i*v i)])
  rw [←Finset.sum_mul] at h
  change fee u u.len v≤mass u*(2*v u.len) at h
  have h':=(mul_le_mul_of_nonneg_right hi (show 0≤2*v u.len by linarith only [vn u.len]))
  simp only [fee,single,Finset.sum_range_one,Nat.add_zero] at *
  unfold contact at *
  nlinarith only [h,h',sq_nonneg (x*v u.len-(1+R))]

lemma stats {b:ℝ} (bp:2<b) (j:ℕ) :
    let u:=word b j
    let R:=1/(b-2)
    let D:=(1+R)^2
    u.len+1=2^j ∧ mass u≤R*b^j ∧
    (∀i<u.len,1≤u.a i ∧ u.a i≤b^j) ∧ Good u ((j:ℝ)*D) ((j:ℝ)*D) := by
  let R:=1/(b-2)
  let D:=(1+R)^2
  have b1:1≤b:=by linarith
  have dp:0≤D:=sq_nonneg _
  have rp:0<R:=one_div_pos.mpr (by linarith)
  induction j with
  | zero =>
    simp only [word,pow_zero,Nat.cast_zero,zero_mul]
    refine ⟨rfl,by simp [mass]; exact bp.le,by simp,?_,?_,?_⟩
    · simp
    · intro v vn vm;simp [fee]
    · intro t ht v vn vm;change t≤0 at ht;simp [Nat.eq_zero_of_le_zero ht,fee]
  | succ j ih =>
    let u:=word b j
    let m:=b^j
    let B:=append u (single m)
    obtain ⟨len,mm,bounds,g⟩:=ih
    have one:1≤m:=one_le_pow₀ b1
    have tot:mass (single m)=m:=by simp [mass,single]
    have mp:m≤b^(j+1):=pow_le_pow_right₀ b1 (by omega)
    have idx (i:ℕ) (hx:i<B.len) : 1≤B.a i ∧ B.a i≤m:=by
      change i<u.len+1 at hx
      by_cases hi:i<u.len
      · simpa [B,append,hi] using bounds i hi
      · simpa [B,append,hi,single] using (show 1≤m ∧ m≤m from ⟨one,le_rfl⟩)
    have bg:Good B D (max ((j:ℝ)*D) D):=by
      constructor
      · intro i h;exact (idx i h).1
      · intro v vn vm;exact finish_at g.one mm v vn vm
      · intro t ht v vn vm
        change t≤u.len+1 at ht
        by_cases h:t≤u.len
        · rw [show fee B t v=fee u t v from pieces v h];exact (g.partialFee t h v vn vm).trans (le_max_left ..)
        · rw [show t=u.len+1 by omega];exact (finish_at g.one mm v vn vm).trans (le_max_right ..)
    have comb:=combine bg g
    change (append B u).len+1=2^(j+1) ∧ mass (append B u)≤R*b^(j+1) ∧ _ ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · change u.len+1+u.len+1=_
      change u.len+1=2^j at len
      rw [pow_succ];omega
    · rw [weight,show mass B=mass u+m by rw [show B=append u (single m) from rfl,weight,tot],pow_succ]
      have id:R*(b-2)=1:=by dsimp [R];field_simp [sub_ne_zero.mpr bp.ne']
      change mass u≤R*m at mm
      nlinarith only [mm,(congrArg (fun x:ℝ=>x*m) id)]
    · intro i h
      change 1≤(append B u).a i ∧ (append B u).a i≤b^(j+1)
      by_cases hl:i<B.len
      · simpa [append,hl] using ⟨(idx i hl).1,(idx i hl).2.trans mp⟩
      · change i<B.len+u.len at h
        have ix:i-B.len<u.len:=by omega
        simpa [append,hl] using ⟨(bounds (i-B.len) ix).1,(bounds (i-B.len) ix).2.trans mp⟩
    · change Good (append B u) (((j+1:ℕ):ℝ)*D) (((j+1:ℕ):ℝ)*D)
      have a:0≤(j:ℝ)*D:=mul_nonneg (Nat.cast_nonneg _) dp
      refine ⟨comb.one,?_,?_⟩
      · intro v vn vm;simpa only [Nat.cast_succ,add_mul,one_mul,add_comm D] using comb.full v vn vm
      · intro t ht v vn vm; apply (comb.partialFee t ht v vn vm).trans
        rw [Nat.cast_succ,add_mul,one_mul];apply max_le (max_le (by linarith only [dp]) (by linarith only [a]));linarith

lemma supply {A C b:ℝ} {j:ℕ} (bp:2<b) (cap:b^j≤A) (room:(j:ℝ)*(1+1/(b-2))^2≤C) :
    2^j-1≤envelope A C := by
  obtain ⟨len,_,bound,gu⟩:=stats bp j
  have bw:0<b^j:=pow_pos (by linarith) _
  have l:(word b j).len=2^j-1:=by omega
  rw [←l];apply maximum (bw.trans_le cap)
  exact ⟨(word b j).a,fun i hi=>⟨(bound i hi).1,(bound i hi).2.trans cap⟩,
    fun t ht v vn vm=>(gu.partialFee t ht v (fun i=>(vn i).le) vm).trans room⟩

end LongTails.Proofs.SeparableLogisticIsotonic.CutRuler
