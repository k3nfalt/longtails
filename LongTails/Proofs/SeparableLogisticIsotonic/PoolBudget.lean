import LongTails.Proofs.SeparableLogisticIsotonic.PoolExtraction
import LongTails.Proofs.SeparableLogisticIsotonic.CoarseInterior
import LongTails.Proofs.SeparableLogisticIsotonic.WeightedSpliceProgram
namespace LogisticRenewal.Motif
noncomputable section

def tests (p e : ℕ→ℝ) (s n:ℕ) (C:ℝ) :=
  ∀l<n,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range l,value (p (s+i)) (e (s+i)) (v i)≤C

lemma test_const (p e : ℕ→ℝ) (s l:ℕ) (U:ℝ) :
    ∑i∈Finset.range l,value (p (s+i)) (e (s+i)) U=2*U*roll p s l-U^2*roll e s l:=by
  simp only [value,Finset.sum_sub_distrib]
  simp_rw [mul_right_comm (2:ℝ) _ U,mul_comm (e _) (U^2)]
  rw [←Finset.mul_sum,←Finset.mul_sum];rfl

lemma strict_split (p e:ℕ→ℝ) (pp:∀i,0<p i) (ep:∀i,0<e i)
    (s k R:ℕ) (kp:0<k) (cap:ℝ) (src:tests p e s (k+R+1) cap)
    (tail:∀l≤R,roll e (s+k) l≤height p e s k*roll p (s+k) l) :
    tests p e (s+k) (R+1) (cap-(roll p s k)^2/roll e s k) ∧
      0≤cap-(roll p s k)^2/roll e s k:=by
  have base:=children_price p e pp ep s k R kp tail (fun l hl=> src _ (by omega))
  constructor
  · intro l hl v vp vm
    linarith only [base l (by omega) v vm]
  · have endp:=base 0 (Nat.zero_le _) (fun _=>0) monotone_const
    simpa using sub_nonneg.mpr (show (roll p s k)^2/roll e s k≤cap by simpa using endp)

lemma old_room (p e:ℕ→ℝ) (s R:ℕ) {h C:ℝ} (hp:0<h)
    (bound:tests p e s (R+1) C) (angle:roll e s R≤h*roll p s R) :
    roll p s R/h≤C:=by
  have pay:=bound R (Nat.lt_succ_self _) (fun _=>1/h) (fun _=>one_div_pos.mpr hp) monotone_const
  rw [test_const] at pay
  have enough : roll p s R/h≤2*(1/h)*roll p s R-(1/h)^2*roll e s R:=by
    field_simp [hp.ne'];nlinarith only [angle]
  exact enough.trans pay

lemma old_radix (p e:ℕ→ℝ) (s R:ℕ) {h C D a r:ℝ} (hp:0<h) (cp:0≤C)
    (rp:0<r) (large:r*(2*Real.sqrt C)≤D) (thin:D*h<a)
    (bound:tests p e s (R+1) C) (angle:roll e s R≤h*roll p s R)
    (en:∀i,0≤e i) (e4:∀i,(p i)^2≤4*e i):
    ∀i<R,r*p (s+i)≤a:=by
  have paid:=(div_le_iff₀ hp).mp (old_room p e s R hp bound angle)
  have E:=angle.trans (mul_le_mul_of_nonneg_left paid hp.le)
  have root:=Real.sq_sqrt cp
  intro i ir
  have ei:e (s+i)≤roll e s R:=Finset.single_le_sum (f:=fun j=>e (s+j)) (fun _ _=>en _) (Finset.mem_range.mpr ir)
  have hsq:(p (s+i))^2≤(2*Real.sqrt C*h)^2:=by
    calc _≤4*e (s+i):=e4 _
         _≤4*(h*(C*h)):=by linarith only [ei,E]
         _=_:=by rw [mul_pow,mul_pow,root];ring
  have pp : p (s+i)≤2*Real.sqrt C*h:=le_of_sq_le_sq hsq (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left pp rp.le,mul_le_mul_of_nonneg_right large hp.le,thin]

lemma old_small (p e:ℕ→ℝ) (s R:ℕ) {h C D a:ℝ} (hp:0<h) (cp:0≤C)
    (large:2*Real.sqrt C≤D/2) (thin:D*h<a)
    (bound:tests p e s (R+1) C) (angle:roll e s R≤h*roll p s R)
    (en:∀i,0≤e i) (e4:∀i,(p i)^2≤4*e i):
    ∀i<R,p (s+i)≤a/2:=by
  intro i hi
  have bound:=old_radix p e s R hp cp (r:=2) (by norm_num) (by linarith only [large]) thin bound angle en e4 i hi
  linarith only [bound]

lemma final_room (p e:ℕ→ℝ) (s R:ℕ) {h C D :ℝ} (hp:0<h)
    (D4:4≤D) (b:tests p e s (R+1) C) (old:roll e s R≤h*roll p s R)
    (en:∀i,0<e i) (e4:∀i,(p i)^2≤4*e i)
    (split : p (s+R)≤D*h ∨ roll e s (R+1)≤h*roll p s (R+1)) :
    roll p s (R+1)/h≤C+D:=by
  rcases split with t|t
  · have old':=old_room p e s R hp b old
    change ((∑i∈Finset.range (R+1),p (s+i))/h)≤_
    rw [Finset.sum_range_succ,add_div]
    exact add_le_add old' ((div_le_iff₀ hp).mpr t)
  · have pay:=b R (Nat.lt_succ_self _) (fun _=>1/h) (fun _=>one_div_pos.mpr hp) monotone_const
    have single:=one_charge (en (s+R)) (e4 _) (1/h)
    have joint:=add_le_add pay single
    rw [←Finset.sum_range_succ,test_const] at joint
    have enough : roll p s (R+1)/h≤2*(1/h)*roll p s (R+1)-(1/h)^2*roll e s (R+1):=by
      field_simp [hp.ne'];nlinarith only [t]
    linarith only [enough,joint,D4]

def word (p d:ℕ→ℝ) (s n :ℕ): List (ℝ×ℝ) := List.ofFn (fun i:Fin n=>(p (s+i),d (s+i)))

lemma word_add (p d:ℕ→ℝ) (s k l:ℕ) :word p d s (k+l)=word p d s k++word p d (s+k) l:=by
  simp only [word,List.ofFn_add];congr 1
  all_goals apply congrArg _; funext i; simp [Nat.add_assoc]

end
end LogisticRenewal.Motif
