import LongTails.Proofs.PowerMarginMesh

open Real Finset
open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.PowerMarginJet

open PowerMarginHash PowerMarginMesh PowerMarginTiles

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Bound (f : ι → ℝ → ℝ) (a : ℝ) :=
  (∀ i k, ContDiff ℝ (k : ℕ) (f i)) ∧
  ∀ k : ℕ, k ≤ 3 → ∑ i, iteratedDeriv k (f i) 0 ^ 2 ≤ (a^k)^2

lemma pair {f : ι → ℝ → ℝ} {g : κ → ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : Bound f a) (hg : Bound g b) :
    Bound (fun u : ι × κ => fun t => f u.1 t * g u.2 t) (a+b) := by
  refine ⟨fun i k => (hf.1 i.1 k).mul (hg.1 i.2 k),fun k hk => ?_⟩
  let V (j : ℕ) : EuclideanSpace ℝ (ι × κ) := WithLp.toLp 2
    (fun i => (k.choose j : ℝ) * iteratedDeriv j (f i.1) 0 *
      iteratedDeriv (k-j) (g i.2) 0)
  have hv (j) (hj : j ∈ range (k+1)) : ‖V j‖ ≤ a^j * b^(k-j) * k.choose j := by
    have hle := mem_range.mp hj
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type]
    simp only [V,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
    have hu := mul_le_mul (hf.2 j (by omega)) (hg.2 (k-j) (by omega))
      (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    convert mul_le_mul_of_nonneg_left hu (sq_nonneg (k.choose j : ℝ)) using 1 <;> ring
  have hs := (norm_sum_le (range (k+1)) V).trans (sum_le_sum hv)
  rw [← add_pow] at hs
  have he (i : ι × κ) : iteratedDeriv k (fun t => f i.1 t * g i.2 t) 0 =
      (∑ j ∈ range (k+1), V j) i := by
    rw [iteratedDeriv_fun_mul (hf.1 i.1 k).contDiffAt (hg.1 i.2 k).contDiffAt]
    simp [V]
  simp_rw [he]
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hs _

lemma repeat_prod {m : ℕ} (f : Fin m → ι → ℝ → ℝ) (a : Fin m → ℝ)
    (hn : ∀ i, 0 ≤ a i) (hf : ∀ i, Bound (f i) (a i)) :
    Bound (fun c : Fin m → ι => fun t => ∏ i, f i (c i) t) (∑ i, a i) := by
  induction m with
  | zero =>
    refine ⟨fun i k => by simp; exact contDiff_const,fun k _ => ?_⟩
    cases k <;> simp [iteratedDeriv_const]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => ι)
    let F := fun c : Fin (m+1) → ι => fun t => ∏ i, f i (c i) t
    have H : Bound (fun u => F (e u)) (∑ i, a i) := by
      have H' := pair (hn 0) (sum_nonneg fun i _ => hn i.succ) (hf 0)
        (ih (fun i => f i.succ) (fun i => a i.succ) (fun i => hn i.succ)
          (fun i => hf i.succ))
      simpa [F,e,Fin.prod_univ_succ,Fin.sum_univ_succ, Fin.consEquiv] using H'
    refine ⟨fun c k => ?_,fun k hk => ?_⟩
    · obtain ⟨v,rfl⟩ := e.surjective c
      exact H.1 v k
    rw [← Equiv.sum_comp e]
    exact H.2 k hk

noncomputable def C := 1 + ∑ i ∈ range 4, 2*size i

lemma Cpos : 1 ≤ C :=
  le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (by norm_num) (size_nonneg i))

lemma scale (k : ℕ) (hk : k ≤ 3) (hp : 0 < k) :
    3*size k^2 ≤ (C^k)^2 := by
  have he : 2*size k ≤ C := by
    unfold C
    exact le_add_of_nonneg_of_le zero_le_one
      (single_le_sum (fun i _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (size_nonneg i))
        (mem_range.mpr (by omega : k < 4)))
  have hs : 2*size k ≤ C^k :=
    he.trans (le_self_pow₀ Cpos hp.ne')
  exact le_trans (by nlinarith : 3*size k^2 ≤ (2*size k)^2)
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (size_nonneg _)) hs _)

lemma line {n : ℕ} {a : ℝ} (ha : |a| < n) (b : ℝ) :
    Bound (fun i : Box n => fun t => wave (a+b*t-i.val)) (C*|b|) := by
  refine ⟨fun i k => (wave_smooth k).comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).sub contDiff_const),fun k hk => ?_⟩
  have he (i : Box n) :
      iteratedDeriv k (fun t => wave (a+b*t-i.val)) 0 =
      b^k * iteratedDeriv k wave (a-i.val) := by
    have hs : ContDiff ℝ k (fun t => wave (a+t-i.val)) :=
      (wave_smooth k).comp ((contDiff_const.add contDiff_id).sub contDiff_const)
    rw [iteratedDeriv_comp_const_mul hs b,
      iteratedDeriv_comp_const_add k (fun z => wave (z-i.val)) a,
      iteratedDeriv_comp_sub_const k wave]
    simp
  simp only [he,mul_pow,← mul_sum]
  rw [← abs_pow,sq_abs]
  erw [Finset.sum_attach (Finset.Icc (-(n:ℤ)) n)
    (fun j => (iteratedDeriv k wave (a-j))^2)]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  by_cases h : k = 0
  · simpa [h] using (partition ha).le
  exact (sum_bound _ _ _).trans (scale k hk (Nat.pos_of_ne_zero h))

open OracleTemplate.MatrixGeneralizedZO

lemma along {d m n : ℕ} {x : Space d} {h : ℝ} (hh : 0 < h)
    (hn : √d < (n:ℝ)*h) (hx : ‖x‖ ≤ 1) (R : Sketch m d) (v : Space d) :
    Bound (fun c : Grid m n => fun t => window h R (x+t • v) c)
      (∑ i, C * |⟪v,signVec (R i)⟫ / h|) := by
  have hs (i) : |⟪x,signVec (R i)⟫/h| < (n:ℝ) := by
    rw [abs_div,abs_of_pos hh,div_lt_iff₀ hh]
    apply lt_of_le_of_lt (abs_real_inner_le_norm _ _)
    have he : ‖signVec (R i)‖ = √d := by
      rw [← norm_vec_sq (R i),sqrt_sq (norm_nonneg _)]
    exact lt_of_le_of_lt (by rw [he]; exact mul_le_of_le_one_left (by positivity) hx) hn
  simp only [window,inner_add_left,real_inner_smul_left,add_div,
    mul_div_assoc,mul_comm _ (⟪v, _⟫ / h)]
  exact repeat_prod _ _ (fun _ => mul_nonneg (zero_le_one.trans Cpos) (abs_nonneg _))
    (fun i => line (hs i) _)

end LongTails.Proofs.PowerMarginJet
