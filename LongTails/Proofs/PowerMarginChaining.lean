import LongTails.Proofs.PowerMarginNets

open Real Finset MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal Topology

namespace LongTails.Proofs.PowerMarginChaining

open PowerMarginNets SubGaussianNetProbability CovarianceAcceleratedGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma power (D k : ℕ) (hd : 1 ≤ D) :
    2 * (5:ℝ)^(D*(k+1)) * exp (-(8*√D*(k+1:ℝ))^2/2) ≤
      exp (-(D:ℝ))*(1/2:ℝ)^k := by
  have ht : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hu : (5:ℝ) ≤ exp 4 := by linarith [add_one_le_exp 4]
  have hv : exp (-1) ≤ (1/2:ℝ) := by
    rw [exp_neg,inv_le_comm₀ (by positivity) (by positivity)]
    norm_num
    exact ht
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul ht (pow_le_pow_left₀ (by norm_num) hu _) (by positivity) (by positivity))
    (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv _) (by positivity))
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  push_cast
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  have hn : (1:ℝ) ≤ D := by exact_mod_cast hd
  nlinarith [show 0 ≤ (D:ℝ)*k^2 by positivity,mul_le_mul_of_nonneg_right hn
    (show 0 ≤ (k:ℝ) by positivity)]

lemma tail {D k : ℕ} {A : ℝ} (hd : 1 ≤ D) (ha : 0 < A)
    {S : Finset E} (hc : S.card ≤ 5^(D*(k+1)))
    (v : E → E) (hv : ∀ x ∈ S, ‖v x‖ ≤ A) :
    (stdGaussian E).real {z | ∃ x ∈ S, 8*√D*(k+1:ℝ)*A < |⟪v x,z⟫|} ≤
      exp (-(D:ℝ))*(1/2:ℝ)^k := by
  let a := (A^2).toNNReal
  have he : (a:ℝ) = A^2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hm (u : S) : HasSubgaussianMGF (innerSL ℝ (v u.val)) a (stdGaussian E) := by
    apply gaussian_dual_subgaussian
    rw [innerSL_apply_norm,he]
    exact pow_le_pow_left₀ (norm_nonneg _) (hv _ u.property) _
  have ht := finite_abs_tail hm (8*√D*(k+1:ℝ)*A) (by positivity)
  rw [Fintype.card_coe,he,show -(8*√D*(k+1:ℝ)*A)^2/(2*A^2) =
    -(8*√D*(k+1:ℝ))^2/2 by rw [mul_pow]; field_simp] at ht
  refine (measureReal_mono ?_).trans (ht.trans (le_trans ?_ (power D k hd)))
  · rintro z ⟨x,hx,h⟩
    exact ⟨⟨x,hx⟩,h⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)) (by positivity)

lemma join {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : ℕ → Set Ω) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ i, μ.real (s i) ≤ a * (1/2:ℝ)^i) :
    μ.real (⋃ i, s i) ≤ 2*a := by
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left a
  have he : ∑' i : ℕ, a * (1/2:ℝ)^i = 2*a := by rw [ht.tsum_eq]; ring
  rw [← he,← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal,
    ENNReal.ofReal_tsum_of_nonneg (by intros; positivity) ht.summable]
  exact (measure_iUnion_le s).trans (ENNReal.tsum_le_tsum fun i => by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hs i))

lemma uniform {s : Set E} {D : ℕ} {A : ℝ} (hc : Covers s A D)
    (hd : 1 ≤ D) (ha : 0 < A) :
    (stdGaussian E).real {z | ∃ x ∈ s, 64*√D*A < |⟪x,z⟫|} ≤ 2*exp (-(D:ℝ)) := by
  classical
  choose S hS hT hN using hc.2
  have hparent (k : ℕ) (x : E) : ∃ v : E, x ∈ S (k+1) →
      v ∈ S k ∧ ‖x-v‖ ≤ A*(1/2:ℝ)^k := by
    by_cases hx : x ∈ S (k+1)
    · obtain ⟨v,hv⟩ := hN k x (hT _ _ hx)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose p hp using hparent
  let v : ℕ → E → E
    | 0 => id
    | k+1 => fun x => x - p k x
  have hv (k) (x) (hx : x ∈ S k) : ‖v k x‖ ≤ 2*A*(1/2:ℝ)^k := by
    cases k with
    | zero => simp only [v,id_eq,pow_zero,mul_one]; linarith [hc.1 x (hT 0 x hx)]
    | succ k =>
      simp only [v,pow_succ]
      linarith [(hp k x hx).2]
  let b (k : ℕ) := 8*√D*(k+1:ℝ)*(2*A*(1/2:ℝ)^k)
  let U (k : ℕ) := {z | ∃ x ∈ S k, b k < |⟪v k x,z⟫|}
  have ht (k) : (stdGaussian E).real (U k) ≤ exp (-(D:ℝ))*(1/2:ℝ)^k :=
    tail hd (by positivity) (hS k) (v k) (hv k)
  refine (measureReal_mono ?_).trans (join U (by positivity) ht)
  rintro z ⟨x,hx,h⟩
  by_contra hu
  have hb (k y) (hy : y ∈ S k) : |⟪v k y,z⟫| ≤ b k :=
    le_of_not_gt fun e => hu (Set.mem_iUnion.mpr ⟨k,y,hy,e⟩)
  have he (k : ℕ) (y : E) (hy : y ∈ S k) :
      |⟪y,z⟫| ≤ 16*√D*A*(4-(k+3:ℝ)*(1/2:ℝ)^k) := by
    induction k generalizing y with
    | zero =>
      have hj := hb 0 y hy
      simp only [v,b,id_eq,Nat.cast_zero,zero_add,pow_zero] at hj ⊢
      linarith only [hj]
    | succ k ih =>
      have hw := hb _ _ hy
      simp only [v,inner_sub_left,b,Nat.cast_succ,pow_succ] at hw ⊢
      have hg := abs_add_le (⟪y,z⟫-⟪p k y,z⟫) ⟪p k y,z⟫
      rw [sub_add_cancel] at hg
      linarith only [hg,hw,ih _ (hp k y hy).1]
  have he' (k : ℕ) : |⟪x,z⟫| ≤ 64*√D*A + A*(1/2:ℝ)^k*‖z‖ := by
    obtain ⟨y,hy,hr⟩ := hN k x hx
    have hg := (abs_real_inner_le_norm (x-y) z).trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    rw [inner_sub_left] at hg
    have hw := abs_add_le (⟪x,z⟫-⟪y,z⟫) ⟪y,z⟫
    rw [sub_add_cancel] at hw
    linarith only [he k y hy,hg,hw,show 0 ≤ 16*√D*A*((k+3:ℝ)*(1/2:ℝ)^k) by positivity]
  have hl := tendsto_const_nhds (x:=64*√D*A) |>.add
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul A).mul_const ‖z‖)
  exact not_le.mpr h (by simpa using ge_of_tendsto hl (Eventually.of_forall he'))

end LongTails.Proofs.PowerMarginChaining
