import LongTails.Proofs.GaussNewton.ConvexGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace GaussNewton.ConvexModels

open Real Finset Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sharp_plain_step {f : E → ℝ} {m : E → E → ℝ} {L γ : ℝ} {x p z : E}
    (hm : Model f m L 0) (hL : 0 < L) (hγ : 0 < γ) (hc : ConvexOn ℝ univ f)
    (hp : IsProx (m x) (1/L) x p) (hsharp : γ*‖z-x‖ ≤ f x-f z) :
    let Δ := f x-f z
    (γ^2/L ≤ Δ → f p-f z ≤ Δ-γ^2/(2*L)) ∧ f p-f z ≤ L/(2*γ^2)*Δ^2 := by
  let Δ := f x-f z
  have hΔ : 0 ≤ Δ := (mul_nonneg hγ.le (norm_nonneg _)).trans hsharp
  have hsq := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) hsharp 2
  change (γ*‖z-x‖)^2 ≤ Δ^2 at hsq
  have comp {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
      f p-f z ≤ (1-t)*Δ + L/(2*γ^2)*t^2*Δ^2 := by
    apply (sharp_segment hm hL hc hp ht h1).trans
    change (1-t)*Δ + _ ≤ _
    apply add_le_add_right
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
  constructor
  · intro hb
    change γ^2/L ≤ Δ at hb
    have hΔp : 0 < Δ := (by positivity : 0 < γ^2/L).trans_le hb
    have h1 : γ^2/(L*Δ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      simpa [mul_comm] using (div_le_iff₀ hL).mp hb
    exact (comp (by positivity) h1).trans_eq (by field_simp; ring)
  · simpa [Δ] using comp (t := 1) (by norm_num) le_rfl

noncomputable def stageBudget (q : ℝ) : ℕ := max 1 ⌈2*sqrt q-1⌉₊

theorem stageBudget_spec {q : ℝ} (hq : 0 ≤ q) :
    0 < stageBudget q ∧ 2*sqrt q ≤ (stageBudget q:ℝ)+1 ∧
    (stageBudget q:ℝ) ≤ max 1 (2*sqrt q) ∧ (q ≤ 1/4 → stageBudget q = 1) := by
  have ha : 1 ≤ stageBudget q := le_max_left _ _
  have hb : ⌈2*sqrt q-1⌉₊ ≤ stageBudget q := le_max_right _ _
  have hh := (Nat.le_ceil (2*sqrt q-1)).trans (Nat.cast_le.mpr hb : _ ≤ (stageBudget q:ℝ))
  refine ⟨ha, by linarith, ?_, ?_⟩
  · unfold stageBudget
    rw [Nat.cast_max, Nat.cast_one]
    apply max_le (le_max_left _ _)
    by_cases h : 0 ≤ 2*sqrt q-1
    · exact (Nat.ceil_lt_add_one h).le.trans (by linarith [le_max_right (1:ℝ) (2*sqrt q)])
    · simp [Nat.ceil_eq_zero.mpr (le_of_not_ge h), zero_le_one.trans (le_max_left (1:ℝ) _)]
  · intro h
    apply le_antisymm _ ha
    apply max_le le_rfl
    apply Nat.ceil_le.mpr
    simp
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg q]

theorem restart_stage {f : E → ℝ} {m : E → E → ℝ} {L γ : ℝ} {A : ℕ → ℝ} {x u y : ℕ → E}
    (model : Model f m L 0) (hL : 0 < L) (hγ : 0 < γ)
    (run : Accelerated m (fun _ ↦ L) A x u y) (z : E) (sharp : γ*‖z-x 0‖ ≤ f (x 0)-f z) :
    let Δ := f (x 0)-f z
    let q := L*Δ/γ^2
    (∃ n, 1 ≤ n ∧ n ≤ stageBudget q ∧ f (x n)-f z ≤ Δ/2) ∧
    f (x 1)-f z ≤ L/(2*γ^2)*Δ^2 := by
  let Δ := f (x 0)-f z
  let q := L*Δ/γ^2
  have hΔ : 0 ≤ Δ := (mul_nonneg hγ.le (norm_nonneg _)).trans sharp
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsq := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) sharp 2
  change (γ*‖z-x 0‖)^2 ≤ Δ^2 at hsq
  have rate (k : ℕ) : f (x (k+1))-f z ≤ 2*q*Δ/((k:ℝ)+2)^2 := by
    have h := fixed_accelerated_rate model hL le_rfl run z k
    simp only [mul_zero,add_zero] at h
    refine h.trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    dsimp [q]
    field_simp
    nlinarith only [hsq]
  obtain ⟨hn, hs, -, -⟩ := stageBudget_spec hq
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk] at hs
  push_cast at hs
  constructor
  · refine ⟨k+1, by omega, hk.ge, (rate k).trans ?_⟩
    apply (div_le_iff₀ (by positivity)).2
    have h2 : 4*q ≤ ((k:ℝ)+2)^2 := by
      nlinarith [pow_le_pow_left₀ (show 0 ≤ 2*sqrt q by positivity) hs 2,sq_sqrt hq]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hΔ]
  · apply (rate 0).trans_eq
    dsimp [q,Δ]
    push_cast
    ring

theorem halving_decay (d : ℕ → ℝ) (hh : ∀ i, d (i+1) ≤ d i/2) (n : ℕ) :
    d n ≤ d 0*(1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; linarith only [hh n, ih]

theorem quadratic_tail (q : ℕ → ℝ) (h0 : q 0 ≤ 1/4) (hn : ∀ j, 0 ≤ q j)
    (hq : ∀ j, q j ≤ 1/4 → q (j+1) ≤ (q j)^2/2) (n : ℕ) :
    q n/2 ≤ (1/8)^(2^n) := by
  induction n with
  | zero => norm_num; linarith
  | succ n ih =>
    have hbase : (1/8:ℝ)^(2^n) ≤ 1/8 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1/8:ℝ) ≤ 1)
        (show 1 ≤ (2:ℕ)^n from Nat.one_le_pow n 2 (by decide))
    have hh := hq n (by linarith)
    rw [pow_succ (2:ℕ),pow_mul]
    nlinarith only [hh,pow_le_pow_left₀ (show 0 ≤ q n/2 by positivity [hn n]) ih 2]

private theorem large_stage_cost {q q' : ℝ} {N : ℕ} (hq : 1/4 < q) (hq' : 0 ≤ q')
    (half : q' ≤ q/2) (len : N ≤ stageBudget q) :
    (N:ℝ) ≤ (4+2*sqrt 2)*(sqrt q-sqrt q') := by
  have hn : (N:ℝ) ≤ max 1 (2*sqrt q) :=
    (Nat.cast_le.mpr len).trans (stageBudget_spec (by linarith : 0 ≤ q)).2.2.1
  rw [max_eq_right (by nlinarith [sqrt_nonneg q, sq_sqrt (show 0 ≤ q by linarith)])] at hn
  have h' : sqrt 2 * sqrt q' ≤ sqrt q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt hq', sq_sqrt (by linarith)]
    linarith
  have hc : 0 ≤ 2+2*sqrt 2 := by positivity
  have he : (2+2*sqrt 2)*(sqrt 2*sqrt q') = (4+2*sqrt 2)*sqrt q' := by
    nlinarith only [congrArg (· * sqrt q') (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  nlinarith only [hn,he,mul_le_mul_of_nonneg_left h' hc]

private theorem local_stopping_index {e : ℝ} (he : 0 < e) (hhalf : e ≤ 1/2) :
    ∃ j : ℕ, (j:ℝ) ≤ logb 2 (logb 2 (1/e))+1 ∧ 2*(1/8:ℝ)^(2^j) ≤ e := by
  let ℓ := logb 2 (1/e)
  have hℓ : 1 ≤ ℓ := by
    apply (le_logb_iff_rpow_le (by norm_num) (by positivity)).2
    rw [rpow_one,le_div_iff₀ he]
    linarith
  let j := ⌈logb 2 ℓ⌉₊
  have hpos : 0 < ℓ := by linarith
  have hj : ℓ ≤ (2:ℝ)^j := by
    rw [← rpow_natCast,← logb_le_iff_le_rpow (by norm_num) hpos]
    exact Nat.le_ceil _
  have hh : 1/e ≤ (2:ℝ)^(2^j) := by
    rw [← rpow_natCast,←logb_le_iff_le_rpow (by norm_num) (by positivity)]
    simpa [ℓ] using hj
  refine ⟨j,(Nat.ceil_lt_add_one (logb_nonneg (by norm_num) hℓ)).le,?_⟩
  have ht : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hbig : (2:ℝ) ≤ 4^(2^j) := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ht
    norm_num at this
    linarith
  have h1 : 1 ≤ e*(2:ℝ)^(2^j) := by
    have := (div_le_iff₀ he).mp hh
    linarith
  have h2 := mul_le_mul h1 hbig (by norm_num : (0:ℝ) ≤ 2) (by positivity)
  rw [div_pow,one_pow,mul_div_assoc',mul_one,div_le_iff₀ (by positivity)]
  rw [show (8:ℝ) = 2*4 by norm_num,mul_pow]
  nlinarith only [h2]

theorem restarted_complexity (q : ℕ → ℝ) (cost : ℕ → ℕ) (nonneg : ∀ s, 0 ≤ q s)
    (half : ∀ s, q (s+1) ≤ q s/2) (length : ∀ s, cost s ≤ stageBudget (q s))
    (localRate : ∀ s, q s ≤ 1/4 → q (s+1) ≤ (q s)^2/2)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) :
    ∃ n : ℕ, q n ≤ e ∧ ((∑ i ∈ range n, cost i : ℕ):ℝ) ≤
      (4+2*sqrt 2)*sqrt (q 0) + logb 2 (logb 2 (1/e))+1 := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).const_mul (q 0)
  simp only [mul_zero] at hlim
  obtain ⟨s, hs⟩ := Filter.Eventually.exists ((Filter.Tendsto.eventually_lt_const
    (by norm_num : (0:ℝ)<1/4) hlim))
  have hex : ∃ s, q s ≤ 1/4 := ⟨s,(halving_decay q half s).trans hs.le⟩
  let t := Nat.find hex
  have ht : q t ≤ 1/4 := Nat.find_spec hex
  have hpre (j : ℕ) (hj : j ≤ t) : ((∑ i ∈ range j, cost i : ℕ):ℝ) ≤
      (4+2*sqrt 2)*(sqrt (q 0)-sqrt (q j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < t := by omega
      have hq : 1/4 < q j := lt_of_not_ge (Nat.find_min hex hj')
      have h := large_stage_cost hq (nonneg _) (half j) (length j)
      rw [sum_range_succ,Nat.cast_add]
      linarith only [ih hj'.le,h]
  have hlocal (j : ℕ) : q (t+j) ≤ 1/4 := by
    induction j with
    | zero => simpa using ht
    | succ j ih => rw [← Nat.add_assoc]; linarith [half (t+j)]
  obtain ⟨j,hj,hstop⟩ := local_stopping_index he he'
  have htail := quadratic_tail (fun i ↦ q (t+i)) (by simpa using ht) (fun i ↦ nonneg _)
    (fun i hi ↦ localRate (t+i) hi) j
  refine ⟨t+j,by linarith,?_⟩
  have hcost : ∑ i ∈ range j, cost (t+i) ≤ j := by
    apply (sum_le_sum (g := fun _ ↦ 1) (fun i _ ↦ ?_)).trans (by simp)
    exact (length _).trans_eq ((stageBudget_spec (nonneg _)).2.2.2 (hlocal i))
  rw [sum_range_add,Nat.cast_add]
  have hpre' := hpre t le_rfl
  have hc := Nat.cast_le (α := ℝ) |>.mpr hcost
  nlinarith only [hpre',hc,hj,mul_nonneg (show (0:ℝ) ≤ 4+2*sqrt 2 by positivity)
    (sqrt_nonneg (q t))]

end GaussNewton.ConvexModels
