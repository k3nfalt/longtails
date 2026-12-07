import LongTails.Proofs.SeparableLogisticExactCalendar.Allowance

open LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticReflectingPairs.PriorityStock
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable section
def suffix (level:I→ℕ) (k:ℕ):Finset I:=Finset.univ.filter (fun i=>k≤level i)
def push (A:I→I→ℝ) (x:I→ℝ) (i:I) (j:I):ℝ:=
  x j + x i*A i j - (if j=i then x i else 0)

omit [Fintype I] in
lemma pushNonneg {A:I→I→ℝ} (nn:∀i j,0≤A i j) {x:I→ℝ} (xn:∀j,0≤x j) (i j:I):
    0≤push A x i j:=by
  dsimp only [push];split
  · rename_i e;subst j;linarith only [mul_nonneg (xn i) (nn i i)]
  · linarith only [xn j,mul_nonneg (xn i) (nn i j)]

omit [Fintype I] in
lemma bill (A:I→I→ℝ) (x h:I→ℝ) (i:I) (S:Finset I):
    ∑j∈S,push A x i j*h j=(∑j∈S,x j*h j)+x i*(∑j∈S,A i j*h j)-
      if i∈S then x i*h i else 0:=by
  simp only [push,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.mul_sum,ite_mul,zero_mul]
  simp
omit [Fintype I] in
lemma stockBill (A:I→I→ℝ) (x:I→ℝ) (i:I) (S:Finset I):
    ∑j∈S,push A x i j=(∑j∈S,x j)+x i*(∑j∈S,A i j)-(if i∈S then x i else 0):=by
  simpa using bill A x (fun _=>1) i S

lemma caps {A:I→I→ℝ} {level:I→ℕ} {d:ℕ} {u δ s:ℝ} (uu:u≤1/2) (un:0≤u)
    (nn:∀i j,0≤A i j) (rows:∀i,(∑j,A i j)≤1)
    (cross:∀i k,level i≤k → k<d → (∑j∈suffix level (k+1),A i j)≤(if level i=k then u else 0))
    {x:I→ℝ} (xn:∀j,0≤x j) (dp:0≤δ)
    (bound:∀k≤d,(∑j∈suffix level k,x j)≤2*(Fintype.card I:ℝ)*δ+u^k*s)
    (i:I) (deep:∀j,level i<level j → x j<δ):
    ∀k≤d,(∑j∈suffix level k,push A x i j)≤2*(Fintype.card I:ℝ)*δ+u^k*s:=by
  intro k kd
  let S:=suffix level k
  have mem (j:I):j∈S ↔ k≤level j:=by simp [S,suffix]
  rw [stockBill]
  by_cases present:k≤level i
  · rw [ite_eq_left ((mem i).mpr present)]
    have h: (∑j∈S,A i j)≤1 :=
      (Finset.sum_le_univ_sum_of_nonneg (s:=S) (fun j=>nn i j)).trans (rows i)
    linarith only [bound k kd,mul_le_mul_of_nonneg_left h (xn i)]
  · rw [ite_eq_right (fun h=>present ((mem i).mp h)),sub_zero]
    cases k with
    | zero=>omega
    | succ k =>
      have ik:level i≤k:=by omega
      have spill:=cross i k ik (by omega)
      by_cases e:level i=k
      · rw [ite_eq_left e] at spill
        have xi: x i≤2*(Fintype.card I:ℝ)*δ+u^k*s:=by
          apply le_trans _ (bound k (by omega))
          exact Finset.single_le_sum (fun j _=>xn j) (show i∈suffix level k by simp [suffix,e])
        have cold:(∑j∈S,x j)≤(Fintype.card I:ℝ)*δ:=by
          calc
            _ ≤ ∑_j∈S, δ := Finset.sum_le_sum (fun j hj=>(deep j (by have:= (mem j).mp hj;omega)).le)
            _ = S.card*δ :=by simp
            _ ≤ _ :=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) dp
        rw [pow_succ]
        nlinarith only [cold,mul_le_mul_of_nonneg_left spill (xn i),mul_le_mul_of_nonneg_right xi un,
          mul_le_mul_of_nonneg_right uu (mul_nonneg (show 0≤2*(Fintype.card I:ℝ) by positivity) dp)]
      · rw [ite_eq_right e] at spill
        linarith only [bound (k+1) kd,mul_le_mul_of_nonneg_left spill (xn i)]

omit [DecidableEq I] in
lemma deepest (level:I→ℕ) {x h:I→ℝ} {δ:ℝ} (hn:∀j,0≤h j) (hu:∀j,h j≤2)
    (dp:0≤δ) (fund:2*(Fintype.card I:ℝ)*δ<∑j,x j*h j):
    ∃i, δ≤x i ∧ ∀j,level i<level j → x j<δ:=by
  classical
  let S:=Finset.univ.filter (fun i=>δ≤x i)
  have mem(j):j∈S ↔ δ≤x j:=by simp [S]
  have alive:S.Nonempty:=by
    by_contra no
    have b(j:I):x j≤δ:=le_of_not_ge (fun hj=>no ⟨j,(mem j).mpr hj⟩)
    have spent:(∑j,x j*h j)≤∑_j:I,δ*2:=Finset.sum_le_sum (fun j _=>mul_le_mul (b j) (hu j) (hn j) dp)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at spent
    linarith
  obtain ⟨i,hi,large⟩:=Finset.exists_max_image S level alive
  exact ⟨i,(mem i).mp hi,fun j lt=>lt_of_not_ge (fun hot=>(large j ((mem j).mpr hot)).not_gt lt)⟩

lemma potential {A:I→I→ℝ} {level:I→ℕ} {h x:I→ℝ} {u δ s:ℝ} {d:ℕ}
    (nn:∀i j,0≤A i j) (xn:∀j,0≤x j) (hn:∀j,0≤h j) (hu:∀j,h j≤2)
    (good:∀i,level i<d → h i≤∑j,A i j*h j)
    (bound:(∑j∈suffix level d,x j)≤2*(Fintype.card I:ℝ)*δ+u^d*s)
    (cap:0≤2*(Fintype.card I:ℝ)*δ+u^d*s) (i:I):
    (∑j,x j*h j)≤(∑j,push A x i j*h j)+2*(2*(Fintype.card I:ℝ)*δ+u^d*s):=by
  rw [bill];simp only [Finset.mem_univ,ite_true]
  by_cases small:level i<d
  · nlinarith only [cap,mul_le_mul_of_nonneg_left (good i small) (xn i)]
  · have xi:x i≤2*(Fintype.card I:ℝ)*δ+u^d*s:=
      (Finset.single_le_sum (fun j _=>xn j) (show i∈suffix level d by simp [suffix,le_of_not_gt small])).trans bound
    have gains:0≤∑j,A i j*h j:=Finset.sum_nonneg (fun j _=>mul_nonneg (nn i j) (hn j))
    linarith only [mul_nonneg (xn i) gains,mul_le_mul_of_nonneg_left (hu i) (xn i),xi]

omit [Fintype I] in
lemma pushBelow {A G:I→I→ℝ} (zero:∀i,A i i=0) (diag:∀i,G i i=1)
    (nn:∀i j,0≤A i j) (off:∀i j,j≠i → A i j≤ -G i j)
    {x y:I→ℝ} (xn:∀j,0≤x j) (dom:∀j,x j≤y j) (i j:I):
    push A x i j≤drop G i (y i) y j:=by
  by_cases e:j=i
  · subst j;simp [push,drop,diag,zero]
  · simp only [push,ite_eq_right e,sub_zero,drop]
    have h:=mul_le_mul (dom i) (off i j e) (nn i j) ((xn i).trans (dom i))
    linarith only [dom j,h]

lemma schedule {A G:I→I→ℝ} {level:I→ℕ} {h:I→ℝ} {u δ s:ℝ} {d:ℕ}
    (nn:∀i j,0≤A i j) (rows:∀i,(∑j,A i j)≤1)
    (zero:∀i,A i i=0) (diag:∀i,G i i=1) (off:∀i j,j≠i → A i j≤ -G i j)
    (cross:∀i k,level i≤k → k<d → (∑j∈suffix level (k+1),A i j)≤(if level i=k then u else 0))
    (hn:∀j,0≤h j) (hu:∀j,h j≤2) (good:∀i,level i<d → h i≤∑j,A i j*h j)
    (un:0≤u) (uu:u≤1/2) (dp:0<δ) (cp:0<2*(Fintype.card I:ℝ)*δ+u^d*s)
    (T:ℕ) (x y:I→ℝ) (xn:∀j,0≤x j) (dom:∀j,x j≤y j)
    (bound:∀k≤d,(∑j∈suffix level k,x j)≤2*(Fintype.card I:ℝ)*δ+u^k*s)
    (fund:2*(Fintype.card I:ℝ)*δ+2*T*(2*(Fintype.card I:ℝ)*δ+u^d*s)≤∑j,x j*h j):
    ∃l:List I,l.length=T ∧ pivots G δ l y:=by
  induction T generalizing x y with
  | zero=>exact ⟨[],rfl, trivial⟩
  | succ T ih =>
    push_cast at fund
    have money:2*(Fintype.card I:ℝ)*δ<∑j,x j*h j:=by
      nlinarith only [fund,cp,mul_nonneg (Nat.cast_nonneg T) cp.le]
    obtain ⟨i,live,deep⟩:=deepest level hn hu dp.le money
    have change:=potential nn xn hn hu good (bound d le_rfl) cp.le i
    have budget:2*(Fintype.card I:ℝ)*δ+2*T*(2*(Fintype.card I:ℝ)*δ+u^d*s)≤∑j,push A x i j*h j:=by
      nlinarith only [fund,change]
    obtain ⟨l,len,paid⟩:=ih (push A x i) (drop G i (y i) y) (pushNonneg nn xn i)
      (pushBelow zero diag nn off xn dom i) (caps uu un nn rows cross xn dp.le bound i deep) budget
    exact ⟨i::l,by simp [len],live.trans (dom i),paid⟩

lemma seeded {A G:I→I→ℝ} {level:I→ℕ} {h:I→ℝ} {u δ s:ℝ} {d:ℕ}
    (nn:∀i j,0≤A i j) (rows:∀i,(∑j,A i j)≤1)
    (zero:∀i,A i i=0) (diag:∀i,G i i=1) (off:∀i j,j≠i → A i j≤ -G i j)
    (cross:∀i k,level i≤k → k<d → (∑j∈suffix level (k+1),A i j)≤(if level i=k then u else 0))
    (lo:∀j,0≤h j) (hu:∀j,h j≤2) (good:∀i,level i<d → h i≤∑j,A i j*h j)
    (un:0≤u) (uu:u≤1/2) (dp:0<δ) (sp:0≤s) (key:I) (lk:level key=0)
    (T:ℕ) (fund:2*(Fintype.card I:ℝ)*δ+2*T*(2*(Fintype.card I:ℝ)*δ+u^d*s)≤s*h key):
    ∃l:List I,l.length=T ∧ pivots G δ l (fun j=>if j=key then s else 0):=by
  have : Nonempty I := ⟨key⟩
  have card:0<(Fintype.card I:ℝ):=by exact_mod_cast Fintype.card_pos
  have p:0<2*(Fintype.card I:ℝ)*δ:=by positivity
  let x:I→ℝ:=fun j=>if j=key then s else 0
  have xn(j:I):0≤x j:=by dsimp [x];split<;>simp_all
  have pot: ∑j,x j*h j=s*h key:=by simp [x,ite_mul]
  apply schedule nn rows zero diag off cross lo hu good un uu dp
    (add_pos_of_pos_of_nonneg p (mul_nonneg (pow_nonneg un _) sp)) T x x xn (fun _=>le_rfl)
  · intro k hk
    by_cases kz:k=0
    · subst k;simp [suffix,x];linarith only [p]
    · have avoid:key∉suffix level k:=by simp [suffix,lk,kz]
      rw [show (∑j∈suffix level k,x j)=0 by simp [x,avoid]]
      exact add_nonneg p.le (mul_nonneg (pow_nonneg un _) sp)
  · simpa only [pot] using fund

end
end LongTails.Proofs.SeparableLogisticReflectingPairs.PriorityStock
