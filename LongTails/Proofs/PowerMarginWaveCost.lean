import LongTails.Proofs.PowerMarginWindowBound

open Real Finset

namespace LongTails.Proofs.PowerMarginJet

open PowerMarginTiles

lemma angle_smooth (n : ℕ) : ContDiff ℝ n angle :=
  contDiff_const.mul smoothTransition.contDiff

lemma angle_est {k : ℕ} (hk : k ≤ 3) (x : ℝ) :
    |iteratedDeriv k angle x| ≤ 2*(2^20:ℝ)^k := by
  unfold angle
  rw [iteratedDeriv_const_mul_field,abs_mul]
  exact mul_le_mul (by rw [abs_of_pos (by positivity)]; linarith only [Real.pi_lt_four])
    (transition_est x hk) (abs_nonneg _) (by norm_num)

lemma chain_est {f : ℝ → ℝ} {k : ℕ} (hk : k ≤ 2) (x : ℝ)
    (hf : ContDiff ℝ k f)
    (hb : ∀ j ≤ k, |iteratedDeriv j f x| ≤ (2^24:ℝ)^j) :
    |iteratedDeriv k (fun y => f y * deriv angle y) x| ≤ (2^24:ℝ)^(k+1) := by
  have hd : ContDiff ℝ k (deriv angle) :=
    ((angle_smooth (k+1)).of_le (by norm_cast : (k : WithTop ℕ∞)+1 ≤ ((k+1 : ℕ) : WithTop ℕ∞))).deriv'
  rw [iteratedDeriv_fun_mul hf.contDiffAt hd.contDiffAt]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let a := (2:ℝ)^24
  have ht (j : ℕ) (hj : j ∈ range (k+1)) :
      |(k.choose j:ℝ)*iteratedDeriv j f x*iteratedDeriv (k-j) (deriv angle) x| ≤
        (k.choose j:ℝ)*(2*2^20*a^k) := by
    have h := mem_range.mp hj
    have hh : |iteratedDeriv (k-j) (deriv angle) x| ≤ 2*2^20*a^(k-j) := by
      rw [← iteratedDeriv_succ']
      refine (angle_est (by omega) x).trans ?_
      rw [pow_succ,mul_comm _ ((2:ℝ)^20),←mul_assoc]
      gcongr
      norm_num [a]
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hb j (by omega)) (by positivity)) hh
      (abs_nonneg _) (by positivity)).trans_eq ?_
    change (k.choose j:ℝ) * a^j * _ = _
    rw [mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le (by omega : j ≤ k),mul_assoc]
  refine (sum_le_sum ht).trans ?_
  rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
  interval_cases k <;> norm_num [a]

lemma trig_est (x : ℝ) {k : ℕ} (hk : k ≤ 3) :
    |iteratedDeriv k (fun t => sin (angle t)) x| ≤ (2^24:ℝ)^k ∧
    |iteratedDeriv k (fun t => cos (angle t)) x| ≤ (2^24:ℝ)^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
  cases k with
  | zero => simpa only [iteratedDeriv_zero,pow_zero] using
      And.intro (abs_sin_le_one (angle x)) (abs_cos_le_one (angle x))
  | succ k =>
    have h (t : ℝ) := ((angle_smooth 1).differentiable (by simp) t).hasDerivAt
    have hs : deriv (fun t => sin (angle t)) = fun t => cos (angle t) * deriv angle t :=
      funext fun t => (h t).sin.deriv
    have hc : deriv (fun t => cos (angle t)) = fun t => -(sin (angle t) * deriv angle t) := by
      funext t
      rw [(h t).cos.deriv]
      ring
    rw [iteratedDeriv_succ',hs,iteratedDeriv_succ',hc,iteratedDeriv_fun_neg,abs_neg]
    exact ⟨chain_est (by omega) x (angle_smooth k).cos
      (fun j hj => (ih j (by omega) (by omega)).2),
      chain_est (by omega) x (angle_smooth k).sin (fun j hj => (ih j (by omega) (by omega)).1)⟩

lemma crest {k : ℕ} (hk : k ≤ 3) (x : ℝ) :
    |iteratedDeriv k wave x| ≤ 2^147 := by
  have hf : ContDiff ℝ k (fun t => sin (angle (t+1))) :=
    ((angle_smooth k).comp (contDiff_id.add contDiff_const)).sin
  unfold wave
  rw [iteratedDeriv_fun_mul hf.contDiffAt (angle_smooth k).cos.contDiffAt]
  have hs {j : ℕ} (hj : j ≤ 3) : (2^24:ℝ)^j ≤ 2^72 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2^24) hj).trans_eq (by norm_num)
  rw [show (2:ℝ)^147 = 8*2^72*2^72 by norm_num]
  apply terms hk (by positivity) (by positivity) (Subset.refl _)
  · intro j hj
    have h : j ≤ 3 := by have := mem_range.mp hj; omega
    rw [iteratedDeriv_comp_add_const j (fun y => sin (angle y))]
    exact (trig_est _ h).1.trans (hs h)
  intro j _
  exact (trig_est _ (by omega : k-j ≤ 3)).2.trans (hs (by omega))

lemma Cbound : C ≤ 2^151 := by
  have h (k : ℕ) (hk : k ∈ range 4) : size k ≤ 2^147 := by
    apply csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)).image _)
    rintro _ ⟨x,_,rfl⟩
    exact crest (by have := mem_range.mp hk; omega) x
  unfold C
  refine (add_le_add le_rfl (sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (h k hk)
    (by norm_num : (0:ℝ) ≤ 2)))).trans ?_
  norm_num

end LongTails.Proofs.PowerMarginJet
