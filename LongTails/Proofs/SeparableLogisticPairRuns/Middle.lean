import LongTails.Proofs.SeparableLogisticPairRuns.Instance

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

structure Scale (H l u S : ℝ) : Prop where
  u_ge : 10^20 ≤ u
  S_ge : 10^160 ≤ S
  cube : 10^81 * u^3 ≤ H
  split : H = S * u
  square : 100 * u^11 ≤ H^2
  l_ge : 1 ≤ l
  l_le : l ≤ 10 * u
  tenth : exp (l / 10) = u

lemma scale_exists {H : ℝ} (hH : 10^200 ≤ H) : ∃ u S, Scale H (log H) u S := by
  have H0 : 0 < H := lt_of_lt_of_le (by positivity) hH
  have pow : H = exp (log H / 10) ^ 10 := by
    rw [← exp_nat_mul]
    conv_lhs => rw [← exp_log H0]
    congr 1
    push_cast
    ring
  have u0 : 10^20 ≤ exp (log H / 10) := by
    by_contra! bad
    have t := pow_lt_pow_left₀ bad (exp_pos _).le (by norm_num : 10 ≠ 0)
    rw [← pow, ← pow_mul] at t
    exact absurd hH (not_le.mpr t)
  have l0 : log H ≤ 10 * exp (log H / 10) := by linarith [add_one_le_exp (log H / 10)]
  have l1 : 1 ≤ log H := by
    rw [le_log_iff_exp_le H0]
    exact exp_one_lt_three.le.trans (le_trans (by norm_num) hH)
  obtain ⟨u, eu⟩ : ∃ u, exp (log H / 10) = u := ⟨_, rfl⟩
  rw [eu] at pow u0 l0
  have up : 0 < u := lt_of_lt_of_le (by positivity) u0
  have p4 : (10^20 : ℝ)^5 ≤ u^5 := pow_le_pow_left₀ (by positivity) u0 5
  have p8 : (10^20 : ℝ)^8 ≤ u^8 := pow_le_pow_left₀ (by positivity) u0 8
  rw [← pow_mul] at p4 p8
  have one : (1 : ℝ) ≤ u := le_trans (by norm_num) u0
  refine ⟨u, u^9, u0, ?_, ?_, ?_, ?_, l1, l0, eu⟩
  · exact p8.trans (pow_le_pow_right₀ one (by norm_num))
  · rw [pow]
    calc
      (10:ℝ)^81 * u^3 ≤ u^5 * u^3 := mul_le_mul_of_nonneg_right
        ((by norm_num : (10:ℝ)^81 ≤ 10^(20*5)).trans p4) (by positivity)
      _ = u^8 := by ring
      _ ≤ u^10 := pow_le_pow_right₀ one (by norm_num)
  · rw [pow]; ring
  · rw [pow]
    calc
      100 * u^11 ≤ u * u^11 := mul_le_mul_of_nonneg_right
        (le_trans (by norm_num) u0) (by positivity)
      _ = u^12 := by ring
      _ ≤ u^20 := pow_le_pow_right₀ one (by norm_num)
      _ = (u^10)^2 := by ring

lemma plan_exists {B c H : ℝ} (hH : 10^200 ≤ H) (hc : H ≤ c) (low : c ≤ 10^28 * B)
    (high : 10^36 * B ≤ c * log H) :
    ∃ P : Plan, P.B = B ∧ c * P.δ = 2 + P.ε ∧ c * H / 10^74 ≤ P.L * P.N ∧
      10 * (1 + 2 * P.top) ≤ H^2 := by
  obtain ⟨u, S, Z⟩ := scale_exists hH
  have tenth := Z.tenth
  have l1 := Z.l_ge
  have lu := Z.l_le
  have u0 := Z.u_ge
  generalize hl : log H = l at *
  have up : 0 < u := lt_of_lt_of_le (by positivity) u0
  have H0 : 0 < H := lt_of_lt_of_le (by positivity) hH
  have c0 : 0 < c := H0.trans_le hc
  have b : 0 < B := pos_of_mul_pos_right (c0.trans_le low) (by positivity)
  have uH : 10^160 * u ≤ H := by
    rw [Z.split]; exact mul_le_mul_of_nonneg_right Z.S_ge up.le
  have BH : H ≤ 10^28 * B := hc.trans low
  have Bu : 10^132 * u ≤ B := by linarith
  set ε : ℝ := 1/10^28 with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := by norm_num [hε]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (2 + ε) / c := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have cδ : c * δ = 2 + ε := by rw [hδ]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = B * δ := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; positivity
  have cβ : β * c = B * (2 + ε) := by rw [hβ, mul_assoc, mul_comm δ, cδ]
  have β1 : 2 / 10^28 ≤ β := by
    rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_right c0]
    have : β * 10^28 * c = 10^28 * (B * (2 + ε)) := by rw [← cβ]; ring
    rw [this]
    linarith [mul_pos b ε0]
  have β3 : β * c ≤ 3 * B := by rw [cβ]; linarith [mul_le_mul_of_nonneg_left ε1 b.le]
  have β2 : β ≤ 3 * l / 10^36 := by
    rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_right c0]
    calc
      β * 10^36 * c = 10^36 * (β * c) := by ring
      _ ≤ 10^36 * (3 * B) := mul_le_mul_of_nonneg_left β3 (by positivity)
      _ ≤ 3 * l * c := by linarith
  have βH : β * H ≤ 3 * B := (mul_le_mul_of_nonneg_left hc β0.le).trans β3
  have βu : 1 + β ≤ 2 * u := by
    have : (1:ℝ) ≤ u := le_trans (by norm_num) u0
    linarith
  have δs : δ ≤ 1/10^60 := by
    rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_left c0, ← mul_assoc, cδ]
    have : (10:ℝ)^200 ≤ c := hH.trans hc
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊H / 10^40⌋₊ := ⟨_, rfl⟩
  have big : 2 ≤ H / 10^40 := by rw [le_div_iff₀ (by positivity)]; linarith
  have N1 : (N:ℝ) ≤ H / 10^40 := by rw [hN]; exact Nat.floor_le (by positivity)
  have N2 : H / 10^41 ≤ N := by
    have t := Nat.lt_floor_add_one (H / 10^40)
    rw [← hN] at t
    linarith
  have Np : (0:ℝ) < N := lt_of_lt_of_le (by positivity) N2
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌊c / 10^32⌋₊ := ⟨_, rfl⟩
  have cbig : (10:ℝ)^200 ≤ c := hH.trans hc
  have L1 : (L:ℝ) ≤ c / 10^32 := by rw [hL]; exact Nat.floor_le (by positivity)
  have L2 : c / 10^33 ≤ L := by
    have t := Nat.lt_floor_add_one (c / 10^32)
    rw [← hL] at t
    have : 2 ≤ c / 10^32 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨n, n1, n2⟩ := exists_nat_pow_near (by linarith : 1 ≤ 8 * l) (by norm_num : (1:ℝ) < 2)
  have J1 : 8 * l ≤ 2^(n+1) := n2.le
  have J2 : (2:ℝ)^(n+1) ≤ 160 * u := by rw [pow_succ]; linarith
  have J3 : ((n+1 : ℕ):ℝ) ≤ 160 * u := by
    refine le_trans ?_ J2
    exact_mod_cast Nat.lt_two_pow_self.le
  have topH : 105 * (1 + β) * N ≤ u^11 := by
    have e : u * H = u^11 := by
      have := Z.tenth
      have p : H = u^10 := by
        rw [← this, ← exp_nat_mul, ← exp_log H0, hl]; congr 1; push_cast; ring
      rw [p]; ring
    rw [← e]
    calc
      105 * (1 + β) * N ≤ 105 * (2 * u) * (H / 10^40) :=
        mul_le_mul (by linarith) N1 Np.le (by positivity)
      _ ≤ u * H := by
        have := mul_pos up H0
        linarith
  have topp : 0 < 105 * (1 + β) * N := by positivity
  have logtop : log (105 * (1 + β) * N) ≤ 11/10 * l := by
    rw [log_le_iff_le_exp topp]
    refine topH.trans_eq ?_
    rw [← tenth, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have βN : H / 10^70 ≤ β * N := by
    calc
      H / 10^70 ≤ 2 / 10^28 * (H / 10^41) := by linarith
      _ ≤ _ := mul_le_mul β1 N2 (by positivity) β0.le
  subst hβ
  let P : Plan := {
    B := B, δ := δ, ε := ε, N := N, J := n + 1, L := L
    B_pos := b, δ_pos := δ0, ε_pos := ε0
    δ_le := δs.trans (by norm_num)
    ε_le := by norm_num [hε]
    heat := hε.le.trans ((by norm_num : (1:ℝ)/10^28 ≤ 2/10^28).trans β1)
    tail := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
      have := add_one_le_exp (B / 10)
      have : (10:ℝ)^20 ≤ B := by linarith
      norm_num at *
      linarith
    tall := by
      have : B * δ ≤ B * (1/10^60) := mul_le_mul_of_nonneg_left δs b.le
      rw [hε]
      norm_num at *
      linarith
    size := by
      calc
        10^5 * (1 + B * δ) * N ≤ 10^5 * (1 + B * δ) * (H / 10^40) :=
          mul_le_mul_of_nonneg_left N1 (by positivity)
        _ = 10^5 * (H + B * δ * H) / 10^40 := by ring
        _ ≤ 10^5 * (10^28 * B + 3 * B) / 10^40 := by gcongr
        _ ≤ B := by linarith
    long := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) βN
    mild := by
      calc
        exp (3 * (B * δ)) ≤ exp (l / 10) := exp_le_exp.mpr (by linarith)
        _ = u := tenth
        _ ≤ H / 10^41 := by rw [le_div_iff₀ (by positivity)]; linarith
        _ ≤ N := N2
    wide := by linarith
    flat := by linarith
    drift := by
      have a1 : 100 / (B * δ * N) ≤ 10^72 / H := by
        rw [div_le_div_iff₀ (by positivity) H0]
        linarith
      have a2 : 4 * 2^(n+1) / B ≤ 10^31 * u / H := by
        rw [div_le_div_iff₀ b H0]
        calc
          4 * 2^(n+1) * H ≤ 4 * (160 * u) * (10^28 * B) := by gcongr
          _ ≤ 10^31 * u * B := by linarith [mul_pos up b]
      have a3 : 100 / (B * δ * N) + 4 * 2^(n+1) / B ≤ 10^73 * u / H := by
        have : 10^72 / H + 10^31 * u / H ≤ 10^73 * u / H := by
          rw [← add_div]
          gcongr
          linarith
        linarith
      calc
        ((n+1 : ℕ):ℝ) * (100 / (B * δ * N) + 4 * 2^(n+1) / B) * (1 + B * δ)
            ≤ 160 * u * (10^73 * u / H) * (2 * u) := by gcongr
        _ = 320 * 10^73 * u^3 / H := by ring
        _ ≤ 1/10^5 := by
          rw [div_le_div_iff₀ H0 (by positivity)]
          have := Z.cube
          have : 0 < u^3 := by positivity
          linarith
    runs := by
      have r1 : B * δ * (L + 3) ≤ 6 * B / 10^32 := by
        calc
          B * δ * (L + 3) ≤ B * δ * (2 * (c / 10^32)) := by
            gcongr
            have : 3 ≤ c / 10^32 := by rw [le_div_iff₀ (by positivity)]; linarith
            linarith
          _ = 2 * (B * δ * c) / 10^32 := by ring
          _ ≤ 2 * (3 * B) / 10^32 := by gcongr
          _ = _ := by ring
      have e : 41 / ε = 41 * 10^28 := by rw [hε]; norm_num
      rw [e]
      linarith }
  refine ⟨P, rfl, cδ, ?_, ?_⟩
  · calc
      c * H / 10^74 = c / 10^33 * (H / 10^41) := by ring
      _ ≤ (L:ℝ) * N := mul_le_mul L2 N2 (by positivity) (Nat.cast_nonneg _)
  · change 10 * (1 + 2 * (105 * (1 + B * δ) * N)) ≤ H^2
    have := Z.square
    have : 1 ≤ u^11 := one_le_pow₀ (le_trans (by norm_num) u0)
    linarith

lemma middle {p : Params} (hn : (p.n : ℕ) = 3) (rp : 0 < p.R) (gp : 0 < p.γ) (ep : 0 < p.ε)
    {B c H η : ℝ} (cg : c = (p.R / p.γ)^2) (scale : p.ε * H^2 ≤ 1) (hH : 10^200 ≤ H)
    (hc : H ≤ c) (low : c ≤ 10^28 * B) (high : 10^36 * B ≤ c * log H)
    (rate : 3 * B = η * p.R^2) :
    ∃ D : Instance p, ∀ t : ℕ, (t:ℝ) < c * H / 10^74 →
      p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  obtain ⟨P, rfl, cδ, time, tops⟩ := plan_exists hH hc low high
  rw [cg] at cδ
  obtain ⟨D, fail⟩ := P.misses hn rp gp rate cδ (by
    have t0 : 0 < P.top := lt_of_lt_of_le (by positivity) P.top_large
    unfold Plan.level
    rw [lt_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left tops ep.le
    linarith)
  exact ⟨D, fun t ht => fail t (by exact_mod_cast ht.trans_le time)⟩

end LongTails.Proofs.SeparableLogisticPairRuns
