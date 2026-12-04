import LongTails.Proofs.SeparableLogisticIsotonic.CoarseSelection
namespace LogisticRenewal.Motif
noncomputable section
open LogisticRenewal.Isotonic

lemma improve {a b u : ℝ} (ap : 0≤a) (bp : 0<b) (ab : a≤b) :
    contact (a*u) ≤ contact (a*max (1/b) u) := by
  rcases le_total (1/b) u with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h]
  have ux:=mul_le_mul_of_nonneg_left h ap
  have bx : a*(1/b)≤1:=by rw [←div_eq_mul_one_div];exact (div_le_one bp).mpr ab
  dsimp [contact]
  nlinarith only [mul_nonneg (show 0≤a*(1/b)-a*u by linarith) (show 0≤2-a*(1/b)-a*u by linarith)]

lemma piece (a : ℕ→ℝ) (s l : ℕ) (u v : ℕ→ℝ) {c b : ℝ} (bp : 0<b)
    (size : ∀i<l,0≤a (s+i) ∧ a (s+i)≤b)
    (um : Monotone u) (up : ∀i,0<u i) (uc : ∀i<s,u i≤1/b)
    (vm : Monotone v) (_vp : ∀i,0<v i)
    (good : ∀w : ℕ→ℝ,(∀i,0<w i) → Monotone w →
      ∑i∈Finset.range (s+l), contact (a i*w i) ≤c) :
    (∑i∈Finset.range s,contact (a i*u i))+(∑j∈Finset.range l,contact (a (s+j)*v j))≤c :=by
  let w i:=if i<s then u i else max (1/b) (v (i-s))
  have wm : Monotone w:=by
    intro i j ij
    by_cases is' : i<s
    · by_cases js : j<s
      · simpa only [w,ite_eq_left is',ite_eq_left js] using um ij
      · simpa only [w,ite_eq_left is',ite_eq_right js] using (uc i is').trans (le_max_left (1/b) (v (j-s)))
    · have js : ¬j<s:=by omega
      simpa only [w,ite_eq_right is',ite_eq_right js] using max_le_max_left (1/b) (vm (show i-s≤j-s by omega))
  have wp i : 0<w i:=by dsimp only [w];split <;> first | exact up _ | exact (one_div_pos.mpr bp).trans_le (le_max_left ..)
  have pay:=good w wp wm
  rw [Finset.sum_range_add] at pay
  have lhs : (∑i∈Finset.range s,contact (a i*w i))=∑i∈Finset.range s,contact (a i*u i):=by
    apply Finset.sum_congr rfl;intro i hi;rw [show w i=u i from ite_eq_left (Finset.mem_range.mp hi)]
  rw [lhs] at pay
  refine le_trans (add_le_add_right ?_ _) pay
  apply Finset.sum_le_sum;intro j hj
  have jl:=Finset.mem_range.mp hj
  have eq : w (s+j)=max (1/b) (v j):=by simp [w]
  rw [eq];exact improve (size _ jl).1 bp (size _ jl).2

lemma ladder (p e : ℝ) (q v : ℕ→ℝ) (k : ℕ) (vp : Monotone v)
    (first : ∀i,0≤q i) (en : 0≤e) (pn : 0≤p) (sum : ∑i∈Finset.range (k+1), q i=1)
    {f : ℝ} (fn : 0<f) (last : f≤q k) :
    (∑i∈Finset.range (k+1),(2*p*q i*v i-e*(q i*v i)^2))≤
      (2*p*(f^2*v k)-e*(f^2*v k)^2)/f^2 :=by
  have prog : (∑i∈Finset.range (k+1),q i*v i)≤v k:=by
    conv_rhs=>rw [←one_mul (v k),←sum,Finset.sum_mul]
    apply Finset.sum_le_sum;intro i hi
    exact mul_le_mul_of_nonneg_left (vp (by have:=Finset.mem_range.mp hi;omega)) (first _)
  have variance : (f*v k)^2 ≤ ∑i∈Finset.range (k+1),(q i*v i)^2 :=by
    apply le_trans _ (Finset.single_le_sum (f:=fun i=>(q i*v i)^2) (fun _ _=>sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    rw [mul_pow,mul_pow];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ fn.le last 2) (sq_nonneg _)
  simp_rw [mul_assoc (2*p)]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have a:=mul_le_mul_of_nonneg_left prog (show 0≤2*p by positivity)
  have d:=mul_le_mul_of_nonneg_left variance en
  have eq : (2*p*(f^2*v k)-e*(f^2*v k)^2)/f^2=2*p*v k-e*(f*v k)^2:=by field_simp [fn.ne']
  rw [eq];linarith only [a,d]
end
end LogisticRenewal.Motif
