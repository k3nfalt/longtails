import LongTails.Proofs.BitBudgetProfiles
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow

open scoped BigOperators

namespace LongTails.Proofs.BitBudgetLeaves

open LongTails.Proofs.BitBudgetJets LongTails.Proofs.BitBudgetJets.J2
open LongTails.Proofs.BitBudgetProfiles
open LongTails.Proofs.AbcChainProfiles (pos pos_nonneg pos_of_nonneg pos_of_nonpos rr)
open LongTails.Proofs.EllSmoothProfiles

variable {ι : Type*}

def dot (S : Finset ι) (a b : ι → ℝ) : ℝ := ∑ i ∈ S, a i * b i

def nsq (S : Finset ι) (a : ι → ℝ) : ℝ := ∑ i ∈ S, a i ^ 2

lemma nsq_nonneg (S : Finset ι) (a : ι → ℝ) : 0 ≤ nsq S a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dot_self (S : Finset ι) (a : ι → ℝ) : dot S a a = nsq S a := by
  simp only [dot, nsq, sq]

lemma dot_comm (S : Finset ι) (a b : ι → ℝ) : dot S a b = dot S b a := by
  simp only [dot, mul_comm]

lemma dot_sq_le (S : Finset ι) (a b : ι → ℝ) : dot S a b ^ 2 ≤ nsq S a * nsq S b :=
  Finset.sum_mul_sq_le_sq_mul_sq S a b

lemma dot_line (S : Finset ι) (a p δ : ι → ℝ) (t : ℝ) :
    dot S a (p + t • δ) = dot S a p + t * dot S a δ := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma nsq_line (S : Finset ι) (p δ : ι → ℝ) (t : ℝ) :
    nsq S (p + t • δ) = nsq S p + 2 * t * dot S p δ + t ^ 2 * nsq S δ := by
  simp only [nsq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma abs_dot_le (S : Finset ι) (a b : ι → ℝ) :
    |dot S a b| ≤ Real.sqrt (nsq S a) * Real.sqrt (nsq S b) := by
  rw [← Real.sqrt_mul (nsq_nonneg S a)]
  exact Real.abs_le_sqrt (dot_sq_le S a b)

def linJ (S : Finset ι) (u p δ : ι → ℝ) : J2 := ⟨dot S u p, dot S u δ, 0⟩

def nJ (S : Finset ι) (p δ : ι → ℝ) : J2 := ⟨nsq S p, 2 * dot S p δ, 2 * nsq S δ⟩

lemma linJ_valid (S : Finset ι) (u p δ : ι → ℝ) : Valid (fun t : ℝ => linJ S u (p + t • δ) δ) := by
  refine ⟨fun t => ?_, fun t => hasDerivAt_const t _⟩
  have h : (fun r : ℝ => (linJ S u (p + r • δ) δ).v) = fun r => dot S u p + r * dot S u δ :=
    funext fun r => dot_line S u p δ r
  rw [h]
  have h1 : HasDerivAt (fun r : ℝ => dot S u p + r * dot S u δ) (1 * dot S u δ) t :=
    ((hasDerivAt_id' t).mul_const (dot S u δ)).const_add (dot S u p)
  exact h1.congr_deriv (one_mul _)

lemma nJ_valid (S : Finset ι) (p δ : ι → ℝ) : Valid (fun t : ℝ => nJ S (p + t • δ) δ) := by
  have hd (r : ℝ) : dot S (p + r • δ) δ = dot S p δ + r * nsq S δ := by
    rw [dot_comm, dot_line, dot_self, dot_comm]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h : (fun r : ℝ => (nJ S (p + r • δ) δ).v) =
        fun r => nsq S p + 2 * r * dot S p δ + r ^ 2 * nsq S δ :=
      funext fun r => nsq_line S p δ r
    rw [h]
    have h1 : HasDerivAt (fun r : ℝ => nsq S p + 2 * r * dot S p δ + r ^ 2 * nsq S δ)
        (2 * 1 * dot S p δ + (2 : ℕ) * t ^ (2 - 1) * 1 * nsq S δ) t :=
      ((((hasDerivAt_id' t).const_mul 2).mul_const (dot S p δ)).const_add (nsq S p)).add
        (((hasDerivAt_id' t).pow 2).mul_const (nsq S δ))
    refine h1.congr_deriv ?_
    change _ = 2 * dot S (p + t • δ) δ
    rw [hd]
    norm_num
    ring
  · have h : (fun r : ℝ => (nJ S (p + r • δ) δ).d) = fun r => 2 * (dot S p δ + r * nsq S δ) :=
      funext fun r => by change 2 * dot S (p + r • δ) δ = _; rw [hd]
    rw [h]
    have h1 : HasDerivAt (fun r : ℝ => 2 * (dot S p δ + r * nsq S δ)) (2 * (1 * nsq S δ)) t :=
      (((hasDerivAt_id' t).mul_const (nsq S δ)).const_add (dot S p δ)).const_mul 2
    refine h1.congr_deriv ?_
    change _ = 2 * nsq S δ
    ring

lemma nJ_valid_sub (S : Finset ι) (c p δ : ι → ℝ) :
    Valid (fun t : ℝ => nJ S (p + t • δ - c) δ) := by
  have h := nJ_valid S (p - c) δ
  have e : (fun t : ℝ => nJ S (p + t • δ - c) δ) = fun t : ℝ => nJ S (p - c + t • δ) δ :=
    funext fun t => by rw [add_sub_right_comm]
  rw [e]
  exact h

noncomputable def rJ (S : Finset ι) (p δ : ι → ℝ) : J2 :=
  ((const 1).add (nJ S p δ)).comp isq isq' isq''

noncomputable def qJ (S : Finset ι) (u p δ : ι → ℝ) : J2 := (linJ S u p δ).mul (rJ S p δ)

noncomputable def rv (S : Finset ι) (p : ι → ℝ) : ℝ := isq (1 + nsq S p)

noncomputable def qv (S : Finset ι) (u p : ι → ℝ) : ℝ := dot S u p * rv S p

lemma one_add_nsq_pos (S : Finset ι) (p : ι → ℝ) : 0 < 1 + nsq S p := by
  have := nsq_nonneg S p
  linarith

lemma rv_pos (S : Finset ι) (p : ι → ℝ) : 0 < rv S p := isq_pos (one_add_nsq_pos S p)

lemma rv_le_one (S : Finset ι) (p : ι → ℝ) : rv S p ≤ 1 :=
  isq_le_one (by have := nsq_nonneg S p; linarith)

lemma rv_sq (S : Finset ι) (p : ι → ℝ) : rv S p ^ 2 * (1 + nsq S p) = 1 :=
  isq_sq (one_add_nsq_pos S p)

lemma rJ_valid (S : Finset ι) (p δ : ι → ℝ) : Valid (fun t : ℝ => rJ S (p + t • δ) δ) :=
  Valid.comp ((valid_const 1).add (nJ_valid S p δ))
    (fun t => isq_hasDerivAt (one_add_nsq_pos S (p + t • δ)))
    (fun t => isq'_hasDerivAt (one_add_nsq_pos S (p + t • δ)))

lemma qJ_valid (S : Finset ι) (u p δ : ι → ℝ) : Valid (fun t : ℝ => qJ S u (p + t • δ) δ) :=
  (linJ_valid S u p δ).mul (rJ_valid S p δ)

lemma qJ_v (S : Finset ι) (u p δ : ι → ℝ) : (qJ S u p δ).v = qv S u p := by
  simp only [qJ, rJ, linJ, nJ, J2.mul, J2.comp, J2.add, J2.const, qv, rv]

lemma isq'_eq {x : ℝ} (hx : 0 < x) : isq' x = -(isq x ^ 3) / 2 := by
  have h := isq_sq hx
  unfold isq'
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (2 * isq x) * h

lemma isq''_eq {x : ℝ} (hx : 0 < x) : isq'' x = 3 * isq x ^ 5 / 4 := by
  have h := isq_sq hx
  unfold isq''
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-12 * isq x * (isq x ^ 2 * x + 1)) * h

lemma qJ_d (S : Finset ι) (u p δ : ι → ℝ) :
    (qJ S u p δ).d = dot S u δ * rv S p - dot S u p * rv S p ^ 3 * dot S p δ := by
  simp only [qJ, rJ, linJ, nJ, J2.mul, J2.comp, J2.add, J2.const, rv,
    isq'_eq (one_add_nsq_pos S p)]
  ring

lemma qJ_s (S : Finset ι) (u p δ : ι → ℝ) :
    (qJ S u p δ).s = 2 * (dot S u δ * (-(rv S p ^ 3) * dot S p δ)) +
      dot S u p * (3 * rv S p ^ 5 * dot S p δ ^ 2 - rv S p ^ 3 * nsq S δ) := by
  simp only [qJ, rJ, linJ, nJ, J2.mul, J2.comp, J2.add, J2.const, rv,
    isq'_eq (one_add_nsq_pos S p), isq''_eq (one_add_nsq_pos S p)]
  ring

lemma q_jet_bounds {Sv Sd P n a r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hn : 0 ≤ n) (ha : 0 ≤ a)
    (hnr : n * r ≤ 1) (hSv : |Sv| ≤ n) (hSd : |Sd| ≤ a) (hP : |P| ≤ n * a) :
    |Sd * r - Sv * r ^ 3 * P| ≤ 2 * a ∧
      |2 * (Sd * (-(r ^ 3) * P)) + Sv * (3 * r ^ 5 * P ^ 2 - r ^ 3 * a ^ 2)| ≤ 6 * a ^ 2 := by
  have hk0 : 0 ≤ n * r := mul_nonneg hn hr.le
  have hk2 : (n * r) ^ 2 ≤ 1 := pow_le_one₀ hk0 hnr
  have hk3 : (n * r) ^ 3 ≤ 1 := pow_le_one₀ hk0 hnr
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  have hra : r * a ≤ a := by nlinarith
  have hSP : |Sv| * |P| ≤ n * (n * a) := mul_le_mul hSv hP (abs_nonneg _) hn
  have hP2 : |P| ^ 2 ≤ (n * a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hP 2
  constructor
  · have h1 : |Sd * r| ≤ a := by
      rw [abs_mul, abs_of_pos hr]
      calc |Sd| * r ≤ a * r := mul_le_mul_of_nonneg_right hSd hr.le
        _ = r * a := mul_comm _ _
        _ ≤ a := hra
    have h2 : |Sv * r ^ 3 * P| ≤ a := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r ^ 3)]
      calc |Sv| * r ^ 3 * |P| = |Sv| * |P| * r ^ 3 := by ring
        _ ≤ n * (n * a) * r ^ 3 := mul_le_mul_of_nonneg_right hSP (by positivity)
        _ = (n * r) ^ 2 * (r * a) := by ring
        _ ≤ 1 * (r * a) := mul_le_mul_of_nonneg_right hk2 (by positivity)
        _ ≤ a := by linarith
    have := abs_sub (Sd * r) (Sv * r ^ 3 * P)
    linarith
  · have h1 : |2 * (Sd * (-(r ^ 3) * P))| ≤ 2 * a ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < r ^ 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have e1 : |Sd| * (r ^ 3 * |P|) ≤ a * (r ^ 3 * (n * a)) :=
        mul_le_mul hSd (mul_le_mul_of_nonneg_left hP (by positivity)) (by positivity) ha
      have e2 : a * (r ^ 3 * (n * a)) = (n * r) * r ^ 2 * a ^ 2 := by ring
      have e3 : (n * r) * r ^ 2 ≤ 1 := by nlinarith
      have e4 : (n * r) * r ^ 2 * a ^ 2 ≤ 1 * a ^ 2 :=
        mul_le_mul_of_nonneg_right e3 (sq_nonneg _)
      linarith
    have h2 : |Sv * (3 * r ^ 5 * P ^ 2)| ≤ 3 * a ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * r ^ 5), abs_pow]
      have e1 : |Sv| * (3 * r ^ 5 * |P| ^ 2) ≤ n * (3 * r ^ 5 * (n * a) ^ 2) :=
        mul_le_mul hSv (mul_le_mul_of_nonneg_left hP2 (by positivity)) (by positivity) hn
      have e2 : n * (3 * r ^ 5 * (n * a) ^ 2) = 3 * ((n * r) ^ 3 * r ^ 2) * a ^ 2 := by ring
      have e3 : (n * r) ^ 3 * r ^ 2 ≤ 1 := by nlinarith [pow_nonneg hk0 3]
      have e4 : 3 * ((n * r) ^ 3 * r ^ 2) * a ^ 2 ≤ 3 * 1 * a ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have h3 : |Sv * (r ^ 3 * a ^ 2)| ≤ a ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 3 * a ^ 2)]
      have e1 : |Sv| * (r ^ 3 * a ^ 2) ≤ n * (r ^ 3 * a ^ 2) :=
        mul_le_mul_of_nonneg_right hSv (by positivity)
      have e2 : n * (r ^ 3 * a ^ 2) = (n * r) * r ^ 2 * a ^ 2 := by ring
      have e3 : (n * r) * r ^ 2 ≤ 1 := by nlinarith
      have e4 : (n * r) * r ^ 2 * a ^ 2 ≤ 1 * a ^ 2 :=
        mul_le_mul_of_nonneg_right e3 (sq_nonneg _)
      linarith
    have e : 2 * (Sd * (-(r ^ 3) * P)) + Sv * (3 * r ^ 5 * P ^ 2 - r ^ 3 * a ^ 2) =
        2 * (Sd * (-(r ^ 3) * P)) + Sv * (3 * r ^ 5 * P ^ 2) - Sv * (r ^ 3 * a ^ 2) := by ring
    rw [e]
    have t1 := abs_sub (2 * (Sd * (-(r ^ 3) * P)) + Sv * (3 * r ^ 5 * P ^ 2)) (Sv * (r ^ 3 * a ^ 2))
    have t2 := abs_add_le (2 * (Sd * (-(r ^ 3) * P))) (Sv * (3 * r ^ 5 * P ^ 2))
    linarith

lemma sqrt_nsq_mul_rv_le (S : Finset ι) (p : ι → ℝ) : Real.sqrt (nsq S p) * rv S p ≤ 1 := by
  have h0 : 0 ≤ Real.sqrt (nsq S p) * rv S p := mul_nonneg (Real.sqrt_nonneg _) (rv_pos S p).le
  have h1 : (Real.sqrt (nsq S p) * rv S p) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (nsq_nonneg S p)]
    have := rv_sq S p
    have := sq_nonneg (rv S p)
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1

lemma abs_qv_le (S : Finset ι) (u p : ι → ℝ) (hu : nsq S u ≤ 1) : |qv S u p| ≤ 1 := by
  have h1 := abs_dot_le S u p
  have h2 : Real.sqrt (nsq S u) ≤ 1 := Real.sqrt_le_one.mpr hu
  have h3 : |dot S u p| ≤ Real.sqrt (nsq S p) := by
    calc |dot S u p| ≤ Real.sqrt (nsq S u) * Real.sqrt (nsq S p) := h1
      _ ≤ 1 * Real.sqrt (nsq S p) := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  unfold qv
  rw [abs_mul, abs_of_pos (rv_pos S p)]
  exact (mul_le_mul_of_nonneg_right h3 (rv_pos S p).le).trans (sqrt_nsq_mul_rv_le S p)

lemma qJ_bounds (S : Finset ι) (u p δ : ι → ℝ) (hu : nsq S u ≤ 1) :
    |(qJ S u p δ).d| ≤ 2 * Real.sqrt (nsq S δ) ∧ |(qJ S u p δ).s| ≤ 6 * nsq S δ := by
  have h2 : Real.sqrt (nsq S u) ≤ 1 := Real.sqrt_le_one.mpr hu
  have hSv : |dot S u p| ≤ Real.sqrt (nsq S p) := by
    calc |dot S u p| ≤ Real.sqrt (nsq S u) * Real.sqrt (nsq S p) := abs_dot_le S u p
      _ ≤ 1 * Real.sqrt (nsq S p) := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  have hSd : |dot S u δ| ≤ Real.sqrt (nsq S δ) := by
    calc |dot S u δ| ≤ Real.sqrt (nsq S u) * Real.sqrt (nsq S δ) := abs_dot_le S u δ
      _ ≤ 1 * Real.sqrt (nsq S δ) := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  have hb := q_jet_bounds (rv_pos S p) (rv_le_one S p) (Real.sqrt_nonneg (nsq S p))
    (Real.sqrt_nonneg (nsq S δ)) (sqrt_nsq_mul_rv_le S p) hSv hSd (abs_dot_le S p δ)
  rw [Real.sq_sqrt (nsq_nonneg S δ)] at hb
  rw [qJ_d, qJ_s]
  exact hb

noncomputable def hJ (X : Finset ι) (c p δ : ι → ℝ) : J2 :=
  ((((const 1).add (nJ X (p - c) δ)).comp Real.sqrt (fun x => isq x / 2)
    (fun x => isq' x / 2)).sub (const 1)).smul 4

noncomputable def hv (X : Finset ι) (c p : ι → ℝ) : ℝ := 4 * (Real.sqrt (1 + nsq X (p - c)) - 1)

lemma hJ_v (X : Finset ι) (c p δ : ι → ℝ) : (hJ X c p δ).v = hv X c p := by
  simp only [hJ, nJ, J2.smul, J2.sub, J2.comp, J2.add, J2.const, hv]

lemma hJ_valid (X : Finset ι) (c p δ : ι → ℝ) : Valid (fun t : ℝ => hJ X c (p + t • δ) δ) :=
  Valid.smul 4 (Valid.sub (Valid.comp ((valid_const 1).add (nJ_valid_sub X c p δ))
    (fun t => sqrt_hasDerivAt' (one_add_nsq_pos X (p + t • δ - c)))
    (fun t => half_isq_hasDerivAt (one_add_nsq_pos X (p + t • δ - c)))) (valid_const 1))

lemma hJ_d (X : Finset ι) (c p δ : ι → ℝ) :
    (hJ X c p δ).d = 4 * rv X (p - c) * dot X (p - c) δ := by
  simp only [hJ, nJ, J2.smul, J2.sub, J2.comp, J2.add, J2.const, rv]
  ring

lemma hJ_s (X : Finset ι) (c p δ : ι → ℝ) :
    (hJ X c p δ).s = -4 * rv X (p - c) ^ 3 * dot X (p - c) δ ^ 2 +
      4 * rv X (p - c) * nsq X δ := by
  simp only [hJ, nJ, J2.smul, J2.sub, J2.comp, J2.add, J2.const, rv,
    isq'_eq (one_add_nsq_pos X (p - c))]
  ring

lemma hv_nonneg (X : Finset ι) (c p : ι → ℝ) : 0 ≤ hv X c p := by
  unfold hv
  have : 1 ≤ Real.sqrt (1 + nsq X (p - c)) :=
    Real.one_le_sqrt.mpr (by have := nsq_nonneg X (p - c); linarith)
  linarith

lemma hJ_bounds (X : Finset ι) (c p δ : ι → ℝ) :
    |(hJ X c p δ).d| ≤ 4 * Real.sqrt (nsq X δ) ∧ |(hJ X c p δ).s| ≤ 4 * nsq X δ := by
  have hr := rv_pos X (p - c)
  have hr1 := rv_le_one X (p - c)
  have hsq := rv_sq X (p - c)
  have hW := nsq_nonneg X (p - c)
  have hA := nsq_nonneg X δ
  have hP := dot_sq_le X (p - c) δ
  have hr2 : rv X (p - c) ^ 2 * nsq X (p - c) ≤ 1 := by nlinarith [sq_nonneg (rv X (p - c))]
  have hrP : rv X (p - c) ^ 2 * dot X (p - c) δ ^ 2 ≤ nsq X δ := by
    calc rv X (p - c) ^ 2 * dot X (p - c) δ ^ 2
        ≤ rv X (p - c) ^ 2 * (nsq X (p - c) * nsq X δ) :=
          mul_le_mul_of_nonneg_left hP (sq_nonneg _)
      _ = rv X (p - c) ^ 2 * nsq X (p - c) * nsq X δ := by ring
      _ ≤ 1 * nsq X δ := mul_le_mul_of_nonneg_right hr2 hA
      _ = nsq X δ := one_mul _
  constructor
  · rw [hJ_d]
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA]
    nlinarith
  · rw [hJ_s, abs_le]
    have h3 : rv X (p - c) ^ 3 * dot X (p - c) δ ^ 2 ≤ nsq X δ := by
      calc rv X (p - c) ^ 3 * dot X (p - c) δ ^ 2
          = rv X (p - c) * (rv X (p - c) ^ 2 * dot X (p - c) δ ^ 2) := by ring
        _ ≤ 1 * nsq X δ := mul_le_mul hr1 hrP (by positivity) (by norm_num)
        _ = nsq X δ := one_mul _
    have h4 : 0 ≤ rv X (p - c) ^ 3 * dot X (p - c) δ ^ 2 := by positivity
    have h5 : rv X (p - c) * nsq X δ ≤ nsq X δ := by nlinarith
    have h6 : 0 ≤ rv X (p - c) * nsq X δ := by positivity
    constructor <;> linarith

lemma hv_sub_le (X : Finset ι) (c p : ι → ℝ) {A : ℝ} (hA : 0 ≤ A) (hc : nsq X c ≤ A ^ 2) :
    |hv X c p - hv X 0 p| ≤ 4 * A := by
  have e0 : p - (0 : ι → ℝ) = p := sub_zero p
  unfold hv
  rw [e0]
  have hdiff : nsq X (p - c) - nsq X p = -(dot X c (p - c) + dot X c p) := by
    simp only [nsq, dot, Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsc : Real.sqrt (nsq X c) ≤ A := by
    rw [show A = Real.sqrt (A ^ 2) from (Real.sqrt_sq hA).symm]
    exact Real.sqrt_le_sqrt hc
  have h1 : |dot X c (p - c)| ≤ A * Real.sqrt (nsq X (p - c)) :=
    (abs_dot_le X c (p - c)).trans (mul_le_mul_of_nonneg_right hsc (Real.sqrt_nonneg _))
  have h2 : |dot X c p| ≤ A * Real.sqrt (nsq X p) :=
    (abs_dot_le X c p).trans (mul_le_mul_of_nonneg_right hsc (Real.sqrt_nonneg _))
  have h3 : |nsq X (p - c) - nsq X p| ≤
      A * (Real.sqrt (nsq X (p - c)) + Real.sqrt (nsq X p)) := by
    rw [hdiff, abs_neg]
    have := abs_add_le (dot X c (p - c)) (dot X c p)
    linarith
  have h4 := sqrt_one_add_sub (nsq_nonneg X (p - c)) (nsq_nonneg X p) hA h3
  have e : 4 * (Real.sqrt (1 + nsq X (p - c)) - 1) - 4 * (Real.sqrt (1 + nsq X p) - 1) =
      4 * (Real.sqrt (1 + nsq X (p - c)) - Real.sqrt (1 + nsq X p)) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

noncomputable def chiJ (X : Finset ι) (c p δ : ι → ℝ) : J2 :=
  (const 1).sub (((nJ X (p - c) δ).smul (1 / 2)).comp psi dpsi ddpsi)

noncomputable def chiv (X : Finset ι) (c p : ι → ℝ) : ℝ := 1 - psi (1 / 2 * nsq X (p - c))

lemma chiJ_v (X : Finset ι) (c p δ : ι → ℝ) : (chiJ X c p δ).v = chiv X c p := by
  simp only [chiJ, nJ, J2.smul, J2.sub, J2.comp, J2.const, chiv]

lemma chiJ_valid (X : Finset ι) (c p δ : ι → ℝ) : Valid (fun t : ℝ => chiJ X c (p + t • δ) δ) :=
  Valid.sub (valid_const 1) (Valid.comp (Valid.smul (1 / 2) (nJ_valid_sub X c p δ))
    (fun _ => psi_hasDerivAt _) (fun _ => dpsi_hasDerivAt _))

lemma chiJ_d (X : Finset ι) (c p δ : ι → ℝ) :
    (chiJ X c p δ).d = -(dpsi (1 / 2 * nsq X (p - c)) * dot X (p - c) δ) := by
  simp only [chiJ, nJ, J2.smul, J2.sub, J2.comp, J2.const]
  ring

lemma chiJ_s (X : Finset ι) (c p δ : ι → ℝ) :
    (chiJ X c p δ).s = -(ddpsi (1 / 2 * nsq X (p - c)) * dot X (p - c) δ ^ 2 +
      dpsi (1 / 2 * nsq X (p - c)) * nsq X δ) := by
  simp only [chiJ, nJ, J2.smul, J2.sub, J2.comp, J2.const]
  ring

lemma chiv_nonneg (X : Finset ι) (c p : ι → ℝ) : 0 ≤ chiv X c p := by
  unfold chiv; have := psi_le_one (1 / 2 * nsq X (p - c)); linarith

lemma chiv_le_one (X : Finset ι) (c p : ι → ℝ) : chiv X c p ≤ 1 := by
  unfold chiv; have := psi_nonneg (1 / 2 * nsq X (p - c)); linarith

lemma chiv_of_le (X : Finset ι) (c p : ι → ℝ) (h : nsq X (p - c) ≤ 1) : chiv X c p = 1 := by
  unfold chiv; rw [psi_of_le (by linarith)]; ring

lemma chiJ_of_ge (X : Finset ι) (c p δ : ι → ℝ) (h : 2 ≤ nsq X (p - c)) :
    chiJ X c p δ = const 0 := by
  have h1 : (1 : ℝ) ≤ 1 / 2 * nsq X (p - c) := by linarith
  apply J2.ext
  · rw [chiJ_v]; unfold chiv; rw [psi_of_ge h1]; simp [J2.const]
  · rw [chiJ_d, dpsi_of_ge h1]; simp [J2.const]
  · rw [chiJ_s, dpsi_of_ge h1, ddpsi_of_ge h1]; simp [J2.const]

lemma chiJ_bounds (X : Finset ι) (c p δ : ι → ℝ) :
    |(chiJ X c p δ).d| ≤ 8 * Real.sqrt (nsq X δ) ∧ |(chiJ X c p δ).s| ≤ 77 * nsq X δ := by
  have hA := nsq_nonneg X δ
  rcases le_or_gt 2 (nsq X (p - c)) with h | h
  · rw [chiJ_of_ge X c p δ h]
    simp only [J2.const, abs_zero]
    exact ⟨by positivity, by positivity⟩
  · have hP : dot X (p - c) δ ^ 2 ≤ 2 * nsq X δ := by
      have := dot_sq_le X (p - c) δ
      have h2 : nsq X (p - c) * nsq X δ ≤ 2 * nsq X δ := mul_le_mul_of_nonneg_right h.le hA
      linarith
    have hd0 := dpsi_nonneg (1 / 2 * nsq X (p - c))
    have hd1 := dpsi_le (1 / 2 * nsq X (p - c))
    have hdd := abs_le.mp (ddpsi_abs (1 / 2 * nsq X (p - c)))
    constructor
    · rw [chiJ_d, abs_neg]
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hA]
      have e1 : dpsi (1 / 2 * nsq X (p - c)) ^ 2 ≤ 25 := by nlinarith
      have e2 : dpsi (1 / 2 * nsq X (p - c)) ^ 2 * dot X (p - c) δ ^ 2 ≤ 25 * (2 * nsq X δ) :=
        mul_le_mul e1 hP (sq_nonneg _) (by norm_num)
      linarith
    · rw [chiJ_s, abs_neg]
      have e1 : |ddpsi (1 / 2 * nsq X (p - c)) * dot X (p - c) δ ^ 2| ≤ 36 * (2 * nsq X δ) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (dot X (p - c) δ))]
        exact mul_le_mul (ddpsi_abs _) hP (sq_nonneg _) (by norm_num)
      have e2 : |dpsi (1 / 2 * nsq X (p - c)) * nsq X δ| ≤ 5 * nsq X δ := by
        rw [abs_mul, abs_of_nonneg hd0, abs_of_nonneg hA]
        exact mul_le_mul_of_nonneg_right hd1 hA
      have := abs_add_le (ddpsi (1 / 2 * nsq X (p - c)) * dot X (p - c) δ ^ 2)
        (dpsi (1 / 2 * nsq X (p - c)) * nsq X δ)
      linarith

lemma nsq_two_smul (S : Finset ι) (a : ι → ℝ) : nsq S ((2 : ℝ) • a) = 4 * nsq S a := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma hv_zero_zero (X : Finset ι) : hv X 0 (0 : ι → ℝ) = 0 := by
  unfold hv
  have : nsq X ((0 : ι → ℝ) - 0) = 0 := by simp [nsq]
  rw [this]; simp

end LongTails.Proofs.BitBudgetLeaves
