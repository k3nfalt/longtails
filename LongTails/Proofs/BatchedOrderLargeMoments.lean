import LongTails.Proofs.BatchedOrderNormal
import LongTails.Proofs.BatchedOrderMomentBounds
import LongTails.Proofs.BatchedOrderSmallMoments

open MeasureTheory ProbabilityTheory Finset

namespace LongTails.Proofs.BatchedOrderLargeMoments

open BatchedOrderTruncation BatchedOrderMomentBounds BatchedOrderSmallMoments BatchedOrderNormal

lemma perturbed_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X W : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (W k)) (hi : iIndepFun W P)
    (hid : ∀ k, IdentDistrib (W k) (W 0) P P) (h3 : MemLp (W 0) 3 P)
    (h0 : ∫ ω, W 0 ω ∂P = 0) {n : ℕ} (hn : 0 < n) {z m : ℝ} (hz : 0 < z) (hz2 : z ≤ 2)
    (vlow : 1 / 2 ≤ n * Var[W 0; P]) (vhigh : n * Var[W 0; P] ≤ 1)
    (hthird : 32768 * n * (∫ ω, |W 0 ω| ^ 3 ∂P) ≤ z)
    (hbias : |(n : ℝ) * m| ≤ z / 4) (T : Set Ω) (htail : P.real T ≤ z / 256)
    (hcmp : ∀ ω ∉ T, ∀ j < n, X j ω = W j ω + m) :
    P.real {ω | (∑ j ∈ range n, X j ω) ≤ -z} ≤ 1/2 - z/64 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hv : 0 < Var[W 0; P] := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos hn'.le hh]
  let s := Real.sqrt (n * Var[W 0; P])
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hn' hv)
  have hs2 : s ^ 2 = n * Var[W 0; P] := Real.sq_sqrt (mul_pos hn' hv).le
  have hs1 : s ≤ 1 := by nlinarith
  have hsh : 1 / 2 ≤ s := by nlinarith
  have herr : 1008 * (∫ ω, |W 0 ω| ^ 3 ∂P) ≤
      z / 2 * (Real.sqrt (Var[W 0; P]) ^ 3 * Real.sqrt (n : ℝ)) := by
    apply le_of_mul_le_mul_left _ hn'
    have he : n * (Real.sqrt (Var[W 0; P]) ^ 3 * Real.sqrt (n : ℝ)) = s ^ 3 := by
      dsimp [s]
      rw [Real.sqrt_mul hn'.le, mul_pow]
      nlinarith only [congrArg (fun x => x * (Real.sqrt (Var[W 0; P]) ^ 3 * Real.sqrt (n : ℝ)))
        (Real.sq_sqrt hn'.le)]
    have hs3 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/2) hsh 3
    nlinarith only [hthird, mul_le_mul_of_nonneg_left hs3 hz.le, congrArg (fun x => z * x) he, hz]
  let F := {ω | (∑ j ∈ range n, W j ω) / s ≤ -(z / 2)}
  have hf : P.real F ≤ 1/2 - (z/2)/24 :=
    sum_margin W hm hi hid h3 h0 hv hn (by positivity) (by linarith) herr
  have hsub : {ω | (∑ j ∈ range n, X j ω) ≤ -z} ⊆ T ∪ F := by
    intro ω hω
    by_cases ht : ω ∈ T
    · exact Or.inl ht
    · right
      have he : ∑ j ∈ range n, X j ω = (∑ j ∈ range n, W j ω) + n * m := by
        rw [sum_congr rfl (fun j hj => hcmp ω ht j (mem_range.mp hj)), sum_add_distrib]
        simp
      change (∑ j ∈ range n, X j ω) ≤ -z at hω
      rw [he] at hω
      apply (div_le_iff₀ hs).mpr
      nlinarith [mul_le_mul_of_nonneg_left hs1 hz.le, (abs_le.mp hbias).1]
  have hu := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  linarith

lemma fractional_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (h2 : MemLp (X 0) 2 P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) {n : ℕ} (hn : 0 < n) {z q : ℝ}
    (hz : 0 < z) (hz2 : z ≤ 2) (hq2 : 2 ≤ q) (hq3 : q ≤ 3)
    (hI : Integrable (fun ω => |X 0 ω| ^ q) P)
    (hsmall : 262144 * n * (∫ ω, |X 0 ω| ^ q ∂P) ≤ z)
    (hunit : n * (∫ ω, X 0 ω ^ 2 ∂P) = 1) :
    P.real {ω | (∑ j ∈ range n, X j ω) ≤ -z} ≤ 1/2 - z/64 := by
  let Z := fun k ω => trim (X k ω)
  let m := ∫ ω, Z 0 ω ∂P
  let W := fun k ω => Z k ω - m
  let I := ∫ ω, |X 0 ω| ^ q ∂P
  have hI0 : 0 ≤ I := integral_nonneg (fun ω => Real.rpow_nonneg (abs_nonneg _) _)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hκ : 262144 * n * I ≤ z := hsmall
  have hZ (k) : Measurable (Z k) := measurable_trim.comp (hm k)
  have hZ2 := trim_lp (P := P) (hm 0) 2
  have hZ3 := trim_lp (P := P) (hm 0) 3
  have hW3 : MemLp (W 0) 3 P := hZ3.sub (memLp_const m)
  have hmean : |m| ≤ I := mean_trim (hm 0) (h2.integrable (by norm_num)) h0 (by linarith) hI
  have hmb : |m| ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') hI0]
  have hm2 : m^2 ≤ I := by nlinarith [mul_nonneg (abs_nonneg m) (sub_nonneg.mpr hmb), sq_abs m]
  have hm3 : |m|^3 ≤ I := by nlinarith [mul_nonneg (sq_nonneg |m|) (sub_nonneg.mpr hmb), sq_abs m]
  have hv : Var[W 0; P] = Var[Z 0; P] := variance_sub_const (hZ 0).aestronglyMeasurable m
  have hsq : (∫ ω, (Z 0 ω)^2 ∂P) ≤ ∫ ω, X 0 ω ^ 2 ∂P :=
    integral_mono hZ2.integrable_sq h2.integrable_sq (fun ω => by
      dsimp [Z, trim]; split_ifs <;> simp [sq_nonneg])
  let T := ⋃ j ∈ range n, {ω | 1 < |X j ω|}
  have htail : P.real T ≤ n * I := by
    apply (real_union_bound _ _).trans
    calc
      _ ≤ ∑ _j ∈ range n, I := by
        apply sum_le_sum
        intro j _
        have hd := (hid j).comp (show Measurable (fun y : ℝ => |y| ^ q) by fun_prop)
        exact (tail_probability (hm j) (by linarith : 0 ≤ q) (hd.integrable_iff.mpr hI)).trans_eq hd.integral_eq
      _ = _ := by simp
  refine perturbed_sum (m := m) X W (fun k => (hZ k).sub measurable_const)
    (hi.comp (fun _ y => trim y - m) (fun _ => measurable_trim.sub measurable_const))
    (fun k => (hid k).comp (measurable_trim.sub measurable_const)) hW3
    (by change (∫ ω, Z 0 ω - m ∂P) = 0; rw [integral_sub (hZ2.integrable (by norm_num)) (integrable_const _)]; simp [m, Z])
    hn hz hz2 ?_ ?_ ?_ ?_ T ?_ ?_
  · rw [hv]
    have hl := loss_of_variance (hm 0) h2 hq2 hI
    change (∫ ω, X 0 ω ^ 2 ∂P) - I - m^2 ≤ Var[Z 0; P] at hl
    nlinarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)), hunit, hκ, hz2,
      mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ (n : ℝ))]
  · rw [hv, variance_eq_sub hZ2]
    change _ * ((∫ ω, Z 0 ω ^ 2 ∂P) - m ^ 2) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (n:ℝ)), mul_nonneg
      (by positivity : 0 ≤ (n:ℝ)) (sq_nonneg m)]
  · have hZc : (∫ ω, |Z 0 ω| ^ 3 ∂P) ≤ I :=
      body_moment (hm 0) (by linarith) (k := 3) (by exact_mod_cast hq3) (by decide) hI
    have hC : (∫ ω, |W 0 ω| ^ 3 ∂P) ≤ 4 * ((∫ ω, |Z 0 ω| ^ 3 ∂P) + |m|^3) := by
      have hzi := hZ3.integrable_norm_pow (by decide : 3 ≠ 0)
      have hwi := hW3.integrable_norm_pow (by decide : 3 ≠ 0)
      have hii := (hzi.add (integrable_const (|m| ^ 3))).const_mul 4
      have hh := integral_mono hwi hii (fun ω => centered_cubic (Z 0 ω) m)
      have hzi' : Integrable (fun ω => |Z 0 ω|^3) P := hzi
      change (∫ ω, |W 0 ω| ^ 3 ∂P) ≤ (∫ ω, 4 * (|Z 0 ω|^3 + |m|^3) ∂P) at hh
      simpa only [integral_const_mul, integral_add hzi' (integrable_const _),
        integral_const, probReal_univ, one_smul] using hh
    have hh : (∫ ω, |W 0 ω| ^ 3 ∂P) ≤ 8 * I := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)), hκ]
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    nlinarith [mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg n)]
  · nlinarith only [htail, hκ, hz]
  · intro ω ht j hj
    have hh : |X j ω| ≤ 1 := le_of_not_gt (fun hh => ht (Set.mem_iUnion₂.mpr ⟨j, mem_range.mpr hj, hh⟩))
    simp [W, Z, trim, hh]

end LongTails.Proofs.BatchedOrderLargeMoments
