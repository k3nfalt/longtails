import LongTails.Proofs.SeparableLogisticIsotonic.Balance

namespace LongTails.Proofs.SeparableLogisticIsotonic.Ruler

open LogisticRenewal.Isotonic LogisticRenewal.Thermal

structure Block where
  len : ℕ
  a : ℕ→ℝ

def mass (u:Block) := ∑i∈Finset.range u.len,u.a i
def fee (u:Block) (t:ℕ) (v:ℕ→ℝ) := ∑i∈Finset.range t,contact (u.a i*v i)

structure Good (u:Block) (F P:ℝ) : Prop where
  one : ∀i<u.len,1≤u.a i
  full : ∀v:ℕ→ℝ,(∀i,0≤v i)→Monotone v→fee u u.len v≤F
  partialFee : ∀t≤u.len,∀v:ℕ→ℝ,(∀i,0≤v i)→Monotone v→fee u t v≤P

def single (x:ℝ) : Block := ⟨1,fun _=>x⟩

def append (u w:Block) : Block := ⟨u.len+w.len,fun i=>if i<u.len then u.a i else w.a (i-u.len)⟩

lemma pieces {u w:Block} {t:ℕ} (v:ℕ→ℝ) (lt:t≤u.len) :
    fee (append u w) t v=fee u t v := by
  apply Finset.sum_congr rfl;intro i hi
  simp only [append,ite_eq_left ((Finset.mem_range.mp hi).trans_le lt)]

lemma join (u w:Block) (v:ℕ→ℝ) (j:ℕ) :
    fee (append u w) (u.len+j) v=fee u u.len v+fee w j (fun i=>v (u.len+i)) := by
  unfold fee;rw [Finset.sum_range_add]
  congr 1
  · exact pieces (w:=w) v le_rfl
  · apply Finset.sum_congr rfl;intro i _
    simp [append]

lemma weight (u w:Block) : mass (append u w)=mass u+mass w := by
  unfold mass;change (∑i∈Finset.range (u.len+w.len),_) = _
  rw [Finset.sum_range_add];congr 1
  · apply Finset.sum_congr rfl;intro i hi;simp [append,Finset.mem_range.mp hi]
  · simp [append]

lemma combine {u w:Block} {F P G S:ℝ} (hu:Good u F P) (hw:Good w G S) :
    Good (append u w) (F+G) (max P (F+S)) := by
  constructor
  · intro i hi
    change i<u.len+w.len at hi
    by_cases l:i<u.len
    · simpa [append,l] using hu.one i l
    · simpa [append,l] using hw.one (i-u.len) (by omega)
  · intro v vn vm
    change fee _ (u.len+w.len) v≤_
    rw [join]
    exact add_le_add (hu.full v vn vm) (hw.full _ (fun i=>vn _) (vm.comp (monotone_const.add monotone_id)))
  · intro t ht v vn vm
    by_cases l:t≤u.len
    · rw [pieces v l];exact (hu.partialFee t l v vn vm).trans (le_max_left ..)
    · have len:t=u.len+(t-u.len):=by omega
      change t≤u.len+w.len at ht
      conv_lhs=>rw [len,join]
      exact (add_le_add (hu.full v vn vm) (hw.partialFee _ (by omega) _ (fun i=>vn _)
        (vm.comp (monotone_const.add monotone_id)))).trans (le_max_right ..)

def copies (u:Block) : ℕ→Block
  | 0=>⟨0,fun _=>1⟩
  | k+1=>append (copies u k) u

lemma repeat_stats (u:Block) (k:ℕ) : (copies u k).len=k*u.len ∧ mass (copies u k)=(k:ℝ)*mass u := by
  induction k with
  | zero=>simp [copies,mass]
  | succ k ih=>
    constructor
    · change (copies u k).len+u.len=(k+1)*u.len;rw [ih.1,add_mul,one_mul]
    · rw [copies,weight,ih.2,Nat.cast_succ];ring

lemma repeat_good {u:Block} {P:ℝ} (gu:Good u 4 P) (pp:0≤P) (k:ℕ) :
    Good (copies u k) (4*k) (4*k+P) := by
  induction k with
  | zero=>
    constructor
    · simp [copies]
    · simp [copies,fee]
    · intro t ht _ _ _;change t≤0 at ht;simpa [Nat.eq_zero_of_le_zero ht,fee] using pp
  | succ k ih=>
    have g:=combine ih gu
    rw [max_self] at g
    refine ⟨g.one,?_,?_⟩
    · intro v vn vm;have h:=g.full v vn vm;simp only [copies,Nat.cast_succ];linarith
    · intro t lt v vn vm;have h:=g.partialFee t lt v vn vm;simp only [copies,Nat.cast_succ];linarith

lemma finish {u:Block} {F P:ℝ} (gu:Good u F P) (large:1≤mass u) (p4:4≤P) :
    Good (append u (single (mass u))) 4 P := by
  let w:=single (mass u)
  have full (v:ℕ→ℝ) (vn:∀i,0≤v i) (vm:Monotone v) : fee (append u w) (u.len+1) v≤4:=by
    rw [join]
    have bound:=Finset.sum_le_sum (s:=Finset.range u.len) (g:=fun i=>u.a i*(2*v u.len)) (fun i hi=>by
      have x:=mul_le_mul_of_nonneg_left (vm (Finset.mem_range.mp hi).le) (zero_le_one.trans (gu.one i (Finset.mem_range.mp hi)))
      change contact (u.a i*v i)≤_
      unfold contact;nlinarith only [x,sq_nonneg (u.a i*v i)])
    rw [←Finset.sum_mul] at bound
    change fee u u.len v≤mass u*(2*v u.len) at bound
    simp only [w,fee,single,Finset.sum_range_one,Nat.add_zero] at *
    unfold contact at bound ⊢
    nlinarith only [bound,sq_nonneg (mass u*v u.len-2)]
  constructor
  · intro i lt
    change i<u.len+1 at lt
    by_cases h:i<u.len
    · simpa [append,h] using gu.one i h
    · simpa [append,h,single] using large
  · exact full
  · intro t lt v vn vm
    change t≤u.len+1 at lt
    by_cases h:t≤u.len
    · rw [pieces v h];exact gu.partialFee t h v vn vm
    · rw [show t=u.len+1 by omega];exact (full v vn vm).trans p4

def ruler : ℕ→Block
  | 0=>single 1
  | d+1=>let u:=copies (ruler d) 1024;append u (single (mass u))

lemma stats (d:ℕ) :
    1024^d≤(ruler d).len ∧ mass (ruler d)=(2048:ℝ)^d ∧ Good (ruler d) 4 (4096*(d:ℝ)+4) := by
  induction d with
  | zero=>
    refine ⟨by decide,by norm_num [ruler,mass,single],?_,?_,?_⟩
    · simp [ruler,single]
    · intro v _ _;simp [ruler,single,fee,contact];nlinarith only [sq_nonneg (1-v 0)]
    · intro t ht v _ _;change t≤1 at ht;interval_cases t <;>simp [ruler,single,fee,contact];nlinarith only [sq_nonneg (1-v 0)]
  | succ d ih=>
    obtain ⟨ll,mm⟩:=repeat_stats (ruler d) 1024
    have top:1≤(2048:ℝ)^d:=one_le_pow₀ (by norm_num)
    have big:1≤mass (copies (ruler d) 1024):=by rw [mm,ih.2.1];norm_num;linarith
    have g:=finish (repeat_good ih.2.2 (by positivity) 1024) big (by push_cast;linarith only [Nat.cast_nonneg d (α:=ℝ)])
    constructor
    · change 1024^(d+1)≤(copies (ruler d) 1024).len+1
      rw [pow_succ,ll];omega
    constructor
    · rw [ruler,weight];simp only [mass,single,Finset.sum_range_one]
      change mass (copies (ruler d) 1024)+mass (copies (ruler d) 1024)=_
      rw [mm,ih.2.1,pow_succ];push_cast;ring
    · rw [ruler,show 4096*(↑(d+1):ℝ)+4=4*(1024:ℝ)+(4096*d+4) by push_cast;ring];exact g

lemma length {A C:ℝ} (d:ℕ) (capacity:(2048:ℝ)^d≤A) (price:4096*(d:ℝ)+4≤C) :
    1024^d≤envelope A C := by
  obtain ⟨len,mm,gu⟩:=stats d
  apply len.trans (maximum (lt_of_lt_of_le (by positivity) capacity) _ _)
  refine ⟨(ruler d).a,fun i hi=>⟨gu.one i hi,?_⟩,fun t ht v vn vm=>(gu.partialFee t ht v (fun i=>(vn i).le) vm).trans price⟩
  exact (Finset.single_le_sum (s:=Finset.range (ruler d).len)
    (fun j hj=>zero_le_one.trans (gu.one j (Finset.mem_range.mp hj))) (Finset.mem_range.mpr hi)).trans (mm.le.trans capacity)

end LongTails.Proofs.SeparableLogisticIsotonic.Ruler
