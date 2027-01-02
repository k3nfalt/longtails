import LongTails.Proofs.AdviceCounting

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

open FiniteSumNondualLowerAveraging

lemma calibrated {u : ℝ} {q : Data} (hL : 0 < q.L)
    {k N : ℕ} [NeZero N] (hu : 0 < u) (ha : 16 * (N : ℝ) * u ≤ q.R)
    (hs : 256 * (N : ℝ)^3 * u^2 = q.R^2) (hk : k ≤ N)
    (π : Fin N ↪ Fin q.d) : Family q (size q k) (hard q.R u π N) u := by
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have ht : ‖target u π‖ ≤ q.R := by
    have hh := target_norm u π
    have hr : 0 < q.R := lt_of_lt_of_le (by positivity) ha
    nlinarith only [hh,hs,hr]
  refine ⟨hard_model _ _ _ _ hu, fun y => hard_nonneg _ _ _ _ y hu, ⟨target u π,ht,?_⟩,?_⟩
  · exact attained q.R u π hu ht
  · have hr : 0 < q.R := lt_of_lt_of_le (by positivity) ha
    have hsize : (size q k : ℝ) - 1 ≤ q.σ^2 * (N : ℝ)^3 / (q.L*q.R)^2 := by
      unfold size
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have hkn : (k : ℝ) ≤ N := by exact_mod_cast hk
      apply le_trans (Nat.floor_le (by positivity))
      gcongr
    have hw := mul_le_mul_of_nonneg_right hsize (sq_nonneg (2*q.L*u))
    apply hw.trans
    field_simp
    linarith only [congrArg (fun w => q.σ^2 * w) hs, mul_nonneg (sq_nonneg q.σ) (sq_nonneg q.R)]

lemma coefficient (p : Params) (T : ℕ) (hL : 0 < p.data.L) (hR : 0 < p.data.R)
    (hd : 2^26 * (T+1) * (clock p T).k^4 ≤ p.data.d.val) (r : ℝ)
    (hr : informedBound p T r) :
    p.data.L * p.data.R^2 / (82944 * ((clock p T).k : ℝ)^2) ≤ r := by
  let k := (clock p T).k
  let N := 8*k+1
  let n : ℝ := N
  let u := p.data.R / (16*n*Real.sqrt n)
  have hk : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (sound p T).stage)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hN : 1 ≤ n := by unfold n N; push_cast; linarith
  have hn : 0 < n := by linarith
  have hnk : n ≤ 9 * (k : ℝ) := by unfold n N; push_cast; linarith
  have hu : 0 < u := by unfold u; positivity
  have hs : 256 * n^3 * u^2 = p.data.R^2 := by
    unfold u
    rw [div_pow, mul_pow, Real.sq_sqrt hn.le]
    field_simp
    ring
  have ha : 16 * n * u ≤ p.data.R := by
    have hsn := Real.one_le_sqrt.mpr hN
    unfold u
    field_simp
    nlinarith
  have hd' : 2 * crowd T N p.data.R u + n ≤ p.data.d := by
    have hcalc : (4 * p.data.R)^2 / u^2 = 4096 * n^3 := by
      apply (div_eq_iff (by positivity)).mpr
      linarith only [hs]
    unfold crowd
    rw [hcalc]
    have ht : (1:ℝ) ≤ ((T+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
    have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hnk 4)
      (Nat.cast_nonneg (T+1) : (0:ℝ) ≤ ((T+1 : ℕ) : ℝ))
    have haux : n ≤ ((T+1 : ℕ) : ℝ) * n^4 :=
      le_trans (by simpa only [pow_one] using pow_le_pow_right₀ hN (show 1 ≤ 4 by decide))
        (le_mul_of_one_le_left (by positivity) ht)
    have hd0 : (2:ℝ)^26 * ((T+1 : ℕ) : ℝ) * (k : ℝ)^4 ≤ p.data.d := by exact_mod_cast hd
    change 2 * (((T+1 : ℕ) : ℝ) * n * (4096 * n^3)) + n ≤ _
    linarith only [hd0,haux,hmul,show 0 ≤ ((T+1 : ℕ) : ℝ) * (k : ℝ)^4 by positivity]
  have hf := informed_floor (K := 8*k) p T u hL hu ha hd' (Nat.le_succ _)
    (calibrated hL hu ha hs (by change k ≤ 8*k+1; omega)) r hr
  apply le_trans _ hf
  change p.data.L * p.data.R^2 / (82944 * (k:ℝ)^2) ≤ p.data.L * (n * u^2)/4
  field_simp
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.le hnk 2)
    (show 0 ≤ n * u^2 by positivity)
  linarith only [hs,hh]

end

end LongTails.Proofs.ScheduleAdvice
