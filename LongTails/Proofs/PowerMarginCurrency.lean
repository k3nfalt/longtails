import LongTails.Proofs.PowerMarginBand

open MeasureTheory Real Set Finset

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginKernel PowerMarginMellin PowerMarginResponse

noncomputable def aperture (s : ℝ) := (√s)⁻¹

noncomputable def coin (a r s : ℝ) := (r^2)^a * density a (r^2) s

variable {m : ℕ} {x w r a s : ℝ}

lemma grid (h : (1/2:ℝ)^m ≤ x) (hu : x ≤ 1) :
    ∃ j : ℕ, j ≤ m ∧ x ≤ (1/2:ℝ)^j ∧ (1/2:ℝ)^j ≤ 2*x := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simpa using hu,by simp only [pow_zero] at *; linarith⟩
  | succ m ih =>
    by_cases he : (1/2:ℝ)^m ≤ x
    · obtain ⟨j,hj,hj'⟩ := ih he
      exact ⟨j,by omega,hj'⟩
    rw [pow_succ] at h
    exact ⟨m,by omega,(not_le.mp he).le,by linarith⟩

lemma price_gain (M : Model) (hw : 0 < w) (hr : min 1 (max w M.γ) ≤ r) :
    1 ≤ capGain M w * (r^2)^M.a := by
  have hM : 0 < max w M.γ := hw.trans_le (le_max_left _ _)
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  rcases le_total 1 r with ht|ht
  · exact one_le_mul_of_one_le_of_one_le (by unfold capGain gain; simp)
      (one_le_rpow (by nlinarith) M.ha)
  by_cases hz : r = 1
  · simp [hz,capGain,gain]
  have h : max w M.γ ≤ r := (min_le_iff.mp hr).resolve_left (fun h => hz (le_antisymm ht h))
  have hh : √(max w M.γ) ≤ (r^2)^M.a := by
    refine (sqrt_le_sqrt h).trans ?_
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hp.le]
    exact rpow_le_rpow_of_exponent_ge hp ht (by push_cast; linarith [M.ha'])
  have := sqrt_pos_of_pos hM
  have he := (one_le_div this).mpr hh
  rw [div_eq_inv_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by unfold capGain gain; simp)
    (by positivity))

lemma coin_int (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (coin a r) (Ioi 0) ∧ (∫ s in Ioi 0, coin a r s) = Gamma a := by
  refine ⟨(PowerMarginMellin.finite ha (sq_pos_of_pos hr)).const_mul _,?_⟩
  unfold coin
  rw [integral_const_mul,density_value ha (sq_pos_of_pos hr),rpow_neg (by positivity),
    ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

lemma coin_nonneg (a r : ℝ) (hs : 0 < s) : 0 ≤ coin a r s := by
  unfold coin density; positivity

noncomputable def purse (M : Model) (m : ℕ) (s : ℝ) :=
  exp 4 * (coin M.a M.γ s + ∑ j ∈ range (m+1), coin M.a ((1/2)^j) s)

lemma purse_int (M : Model) (ha : 0 < M.a) (m : ℕ) :
    IntegrableOn (purse M m) (Ioi 0) ∧
    (∫ s in Ioi 0, purse M m s) = exp 4 * (m+2) * Gamma M.a := by
  have hi := (coin_int ha M.hγ).1
  have hj (j : ℕ) (_ : j ∈ range (m+1)) :=
    (coin_int ha (by positivity : 0 < (1/2:ℝ)^j)).1
  have hh := integrable_finsetSum _ hj
  refine ⟨(hi.add hh).const_mul _,?_⟩
  unfold purse
  rw [integral_const_mul,integral_add hi hh,integral_finsetSum _ hj,(coin_int ha M.hγ).2]
  simp only [fun j : ℕ => (coin_int ha (by positivity : 0 < (1/2:ℝ)^j)).2,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

end LongTails.Proofs.PowerMarginBand
open MeasureTheory Real Set Finset

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginKernel PowerMarginMellin PowerMarginResponse

variable {m : ℕ} {s r : ℝ}

lemma purse_bound (M : Model) (hm : (1/2:ℝ)^m*4 ≤ M.γ) (hs : 0 < s) :
    density M.a (M.γ^2) s ≤ capGain M (aperture s) * purse M m s := by
  let w := aperture s
  have hw : 0 < w := by unfold w aperture; positivity
  have he : w^2*s = 1 := by
    unfold w aperture
    rw [inv_pow,sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']
  have hc : 0 ≤ capGain M w := by unfold capGain gain; positivity
  let y := coin M.a M.γ s + ∑ j ∈ range (m+1), coin M.a ((1/2)^j) s
  have step (r : ℝ) (hr : min 1 (max w M.γ) ≤ r)
      (he' : r^2*s ≤ 4 + M.γ^2*s) (hc' : coin M.a r s ≤ y) :
      density M.a (M.γ^2) s ≤ capGain M w * (exp 4 * y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc' (exp_pos _).le) hc)
    have h₁ := price_gain M hw hr
    have h₂ : exp (-(M.γ^2*s)) ≤ exp 4 * exp (-(r^2*s)) := by
      rw [←exp_add,exp_le_exp]; linarith
    have h₃ := mul_le_mul h₁ h₂ (exp_pos _).le (by positivity)
    unfold coin density
    convert mul_le_mul_of_nonneg_left h₃
      (show 0 ≤ s^(M.a-1) by positivity) using 1 <;> ring
  rcases le_total w M.γ with hg|hg
  · refine step M.γ ((min_le_right _ _).trans (max_le hg le_rfl)) (by linarith) ?_
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => coin_nonneg _ _ hs)
  have hd : (1/2:ℝ)^m ≤ min 1 w :=
    le_min (pow_le_one₀ (by norm_num) (by norm_num))
      (by linarith [show 0 < (1/2:ℝ)^m by positivity])
  obtain ⟨j,hj,hl,hu⟩ := grid hd (min_le_left _ _)
  rw [←max_eq_left hg] at hl
  refine step _ hl ?_ ?_
  · have hx := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (hu.trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) 2) hs.le
    nlinarith [show 0 ≤ M.γ^2*s by positivity]
  exact (single_le_sum (f:=fun j : ℕ => coin M.a ((1/2)^j) s)
    (fun _ _ => coin_nonneg _ _ hs) (mem_range.mpr (by omega : j < m+1))).trans
    (le_add_of_nonneg_left (coin_nonneg _ _ hs))

end LongTails.Proofs.PowerMarginBand
