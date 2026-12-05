import LongTails.Proofs.SeparableLogisticIsotonic.Balance

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixPrice
open LogisticRenewal.Isotonic
def mass (a:ℕ→ℝ) (n:ℕ):ℝ:=∑i∈Finset.range n,a i
def area (a:ℕ→ℝ) (n:ℕ):ℝ:=∑i∈Finset.range n,(a i)^2
def test (a v:ℕ→ℝ) (n:ℕ):ℝ:=∑i∈Finset.range n,contact (a i*v i)
def booked (a:ℕ→ℝ) (n:ℕ) (H C:ℝ):Prop:=
  ∀m≤n,∀v:ℕ→ℝ,Monotone v→(∀i,1/H≤v i)→test a v m≤C

lemma mn {a:ℕ→ℝ} {n:ℕ} (unit:∀i<n,1≤a i) {i j:ℕ} (ij:i≤j) (jn:j≤n) : mass a i≤mass a j := by
  unfold mass;apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ij)
  intro k hk _;exact zero_le_one.trans (unit k ((Finset.mem_range.mp hk).trans_le jn))

lemma len {a:ℕ→ℝ} {n:ℕ} (unit:∀i<n,1≤a i) : (n:ℝ)≤mass a n := by
  simpa [mass] using Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>unit i (Finset.mem_range.mp hi))

lemma tailMass (a:ℕ→ℝ) (i j:ℕ) :
    mass (fun t=>a (i+t)) j=mass a (i+j)-mass a i := by
  unfold mass;rw [Finset.sum_range_add];ring

lemma raise {a:ℕ→ℝ} {n i:ℕ} {H C h:ℝ} (all:booked a n H C) (cut:i≤n) (hp:0<h) (cap:h≤H) :
    booked (fun t=>a (i+t)) (n-i) h (C-test a (fun _=>1/h) i) := by
  intro m mi v vm lower
  let w (t:ℕ):=if t < i then 1/h else v (t-i)
  have wm: Monotone w := by
    intro b d bd; dsimp only [w];split_ifs with p q q
    · exact le_rfl
    · exact lower _
    · omega
    · exact vm (Nat.sub_le_sub_right bd i)
  have wl t:1/H≤w t := by
    have le:=one_div_le_one_div_of_le hp cap
    dsimp [w];split_ifs;exact le;exact le.trans (lower _)
  have result:=all (i+m) (by omega) w wm wl
  unfold test at result ⊢
  rw [Finset.sum_range_add] at result
  have left : (∑k∈Finset.range i,contact (a k*w k))=∑k∈Finset.range i,contact (a k*(1/h)) :=
    Finset.sum_congr rfl fun k hk=>by simp [w,Finset.mem_range.mp hk]
  have right : (∑k∈Finset.range m,contact (a (i+k)*w (i+k)))=
      ∑k∈Finset.range m,contact (a (i+k)*v k) := by simp [w]
  rw [left,right] at result;linarith only [result]

lemma constant (a:ℕ→ℝ) (n:ℕ) {h:ℝ} (hp:0<h) :
    test a (fun _=>1/h) n*h^2=2*mass a n*h-area a n := by
  unfold test mass area
  rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro k _
  unfold contact;field_simp;ring

lemma median {a:ℕ→ℝ} {n:ℕ} (mp:0<mass a n) : ∃k<n,mass a k<mass a n/2 ∧ mass a n/2≤mass a (k+1) := by
  classical
  let p:=fun j:ℕ=>mass a n/2≤mass a j
  have yes:p n:=by dsimp [p];linarith
  let i:=Nat.find (show ∃j,p j from ⟨n,yes⟩)
  have hi:p i:=Nat.find_spec _
  have cap:i≤n:=Nat.find_min' _ yes
  have nz:i≠0:=by
    intro bad
    change mass a n/2≤mass a i at hi
    rw [bad,show mass a 0=0 by simp [mass]] at hi
    linarith
  obtain ⟨k,ek⟩:=Nat.exists_eq_succ_of_ne_zero nz
  change mass a n/2≤mass a i at hi
  rw [ek] at hi
  refine ⟨k,by omega,?_,hi⟩
  exact lt_of_not_ge (Nat.find_min (show ∃j,p j from ⟨n,yes⟩) (show k < i by omega))

lemma flatFee {a:ℕ→ℝ} {k:ℕ} {P δ:ℝ} (eq: P=mass a k) (pos:0<P)
    (unit:∀i<k,1≤a i) (flat:∀i<k,a i≤(1-δ)*P) :
    1+δ ≤ test a (fun _=>1/P) k := by
  have en : area a k≤(1-δ)*P*P := by
    have bound:=Finset.sum_le_sum (s:=Finset.range k) (fun i hi=>
      mul_le_mul_of_nonneg_right (flat i (Finset.mem_range.mp hi)) (zero_le_one.trans (unit i (Finset.mem_range.mp hi))))
    rw [←Finset.mul_sum] at bound
    simpa only [area,eq,mass,pow_two] using bound
  have got:=constant a k pos
  rw [←eq] at got
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos pos)).mp
  nlinarith only [en,got]

lemma pivotFee {a:ℕ→ℝ} {k:ℕ} {P Q δ:ℝ} (eq:P=mass a k) (pos:0<Q) (unit:∀i<k,1≤a i)
    (cap:P≤Q) (lower:Q-P≤2*δ*Q) :
    1-4*δ^2 ≤ test a (fun _=>1/Q) k := by
  have en : area a k≤P^2 := by
    dsimp [area];rw [eq];unfold mass;apply Finset.sum_sq_le_sq_sum_of_nonneg
    intro i hi;exact zero_le_one.trans (unit i (Finset.mem_range.mp hi))
  have got:=constant a k pos
  rw [←eq] at got
  have small:=mul_self_le_mul_self (sub_nonneg.mpr cap) lower
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos pos)).mp
  nlinarith only [got,en,small]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixPrice
