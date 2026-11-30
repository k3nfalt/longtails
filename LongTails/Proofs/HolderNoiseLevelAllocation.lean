import LongTails.Algorithms.HolderNoiseLevelAllocation
import LongTails.Proofs.DyadicHolderCount

namespace OracleTemplate.LevelAllocation

open DyadicHolder HolderNoise

lemma size_pos (v Z c V : ℝ) : 1 ≤ batchSize v Z c V := le_max_left _ _

lemma variance_nonneg {η M : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M) (ν σ : ℝ) (j : ℕ) :
    0 ≤ variance η M ν σ j := le_min (by positivity) (by positivity)

lemma cost_pos (J j : ℕ) : 0 < multiplicity J j := by unfold multiplicity; positivity

lemma weight_nonneg (c V : ℝ) : 0 ≤ weight c V := Real.sqrt_nonneg _

lemma total_nonneg (J : ℕ) (η M ν σ : ℝ) : 0 ≤ totalWeight J η M ν σ :=
  add_nonneg (weight_nonneg _ _) (Finset.sum_nonneg fun _ _ => weight_nonneg _ _)

private lemma weight_identity {c V : ℝ} (hc : 0 < c) (hV : 0 ≤ V) :
    Real.sqrt (V / c) * weight c V = V ∧ c * Real.sqrt (V / c) = weight c V := by
  rw [weight, Real.sqrt_div hV, Real.sqrt_mul hc.le]
  have hs := Real.sqrt_pos.2 hc
  constructor <;> field_simp <;> nlinarith [Real.sq_sqrt hV, Real.sq_sqrt hc.le, congrArg (fun z => Real.sqrt V * z) (Real.sq_sqrt hc.le)]

lemma error_share {v Z c V : ℝ} (hv : 0 < v) (hc : 0 < c) (hV : 0 ≤ V) :
    Z * (V / batchSize v Z c V) ≤ v * weight c V := by
  have hb : (0 : ℝ) < batchSize v Z c V := by exact_mod_cast size_pos v Z c V
  have ha := (Nat.le_ceil (Z / v * Real.sqrt (V / c))).trans
    (Nat.cast_le.mpr (le_max_right 1 _))
  change _ ≤ (batchSize v Z c V : ℝ) at ha
  rw [← mul_div_assoc, div_le_iff₀ hb]
  have ht := mul_le_mul_of_nonneg_right ha (mul_nonneg hv.le (weight_nonneg c V))
  calc Z * V = Z / v * Real.sqrt (V / c) * (v * weight c V) := by
          field_simp; nlinarith only [congrArg (fun z => Z * z) (weight_identity hc hV).1]
       _ ≤ _ := ht.trans_eq (by ring)

lemma cost_share {v Z c V : ℝ} (hv : 0 < v) (hZ : 0 ≤ Z) (hc : 0 < c) (hV : 0 ≤ V) :
    c * batchSize v Z c V ≤ c + Z / v * weight c V := by
  have ha : (batchSize v Z c V : ℝ) ≤ 1 + Z / v * Real.sqrt (V / c) := by
    rw [batchSize, Nat.cast_max, Nat.cast_one]
    apply max_le
    · have : 0 ≤ Z / v * Real.sqrt (V / c) := by positivity
      linarith
    · linarith [Nat.ceil_lt_add_one (show 0 ≤ Z / v * Real.sqrt (V / c) by positivity)]
  have ht := mul_le_mul_of_nonneg_left ha hc.le
  nlinarith only [ht, congrArg (fun z => Z / v * z) (weight_identity hc hV).2]

def entry (a : ℕ) (b : ℕ → ℕ) (k : ℕ) := if k = 0 then a else b (padicValNat 2 k)

private lemma double_sum (a : ℕ) (b : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range (2*m), entry a b k =
      m * b 0 + ∑ k ∈ Finset.range m, entry a (fun j => b (j+1)) k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    have hd : ¬ 2 ∣ 2*m+1 := by omega
    simp only [entry, show 2*m+1 ≠ 0 by omega, ite_false, padicValNat.eq_zero_of_not_dvd hd]
    by_cases hm : m = 0
    · simp [hm, Nat.add_comm]
    · simp [hm, padicValNat.mul (p := 2) (by decide : 2 ≠ 0) hm,
        Nat.add_comm 1, Nat.add_mul]; omega

lemma block_sum (a : ℕ) (b : ℕ → ℕ) (J : ℕ) :
    ∑ k ∈ Finset.range (2^J), entry a b k =
      a + ∑ j ∈ Finset.range J, multiplicity J j * b j := by
  induction J generalizing b with
  | zero => simp [entry]
  | succ J ih =>
    rw [pow_succ', double_sum, ih, Finset.sum_range_succ' (fun j => multiplicity (J+1) j * b j)]
    simp [multiplicity, Nat.sub_sub, Nat.add_comm 1]; omega

lemma calls_block (cfg : DyadicConfig) (hK : cfg.K + 1 = 2^cfg.J) :
    calls cfg = cfg.bA + ∑ j ∈ Finset.range cfg.J, multiplicity cfg.J j * cfg.b j := by
  unfold calls
  rw [hK, ← block_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [DyadicConfig.batch, DyadicConfig.level, DyadicConfig.pos, Nat.mod_eq_of_lt
    (Finset.mem_range.mp hk), entry]

lemma multiplicity_sum (J : ℕ) : 1 + ∑ j ∈ Finset.range J, multiplicity J j = 2 ^ J := by
  simpa [entry] using (block_sum 1 (fun _ => 1) J).symm

lemma allocated_error {η M ν σ v : ℝ} (J : ℕ) (hη : 0 ≤ η) (hM : 0 ≤ M) (hv : 0 < v) :
    let Z := totalWeight J η M ν σ
    let b := batchSize v Z
    σ^2 / b 1 (σ^2) + ∑ j ∈ Finset.range J,
      variance η M ν σ j / b (multiplicity J j) (variance η M ν σ j) ≤ v := by
  intro Z b
  let V := variance η M ν σ
  let c := fun j => (multiplicity J j : ℝ)
  have hc (j : ℕ) : 0 < c j := by dsimp only [c]; exact_mod_cast cost_pos J j
  have hV := variance_nonneg hη hM ν σ
  have hz : 0 ≤ Z := total_nonneg _ _ _ _ _
  have hsum := Finset.sum_nonneg (s := Finset.range J) (fun i _ => weight_nonneg (c i) (V i))
  rcases hz.eq_or_lt with hzero | hpos
  · have ha : weight 1 (σ^2) = 0 := by
      change 0 = weight 1 (σ^2) + ∑ j ∈ Finset.range J, weight (c j) (V j) at hzero
      linarith [weight_nonneg 1 (σ^2)]
    have hs := (weight_identity (c := 1) zero_lt_one (sq_nonneg σ)).1
    rw [ha, mul_zero] at hs
    have he (j) (hj : j ∈ Finset.range J) : V j = 0 := by
      have hle := Finset.single_le_sum (fun i (_ : i ∈ Finset.range J) => weight_nonneg (c i) (V i)) hj
      have h := (weight_identity (hc j) (hV j)).1
      change 0 = weight 1 (σ^2) + ∑ j ∈ Finset.range J, weight (c j) (V j) at hzero
      rw [show weight (c j) (V j) = 0 by linarith [weight_nonneg (c j) (V j)], mul_zero] at h
      exact h.symm
    change σ^2 / _ + ∑ j ∈ Finset.range J, V j / _ ≤ v
    rw [Finset.sum_eq_zero (fun j hj => by simp [he j hj]), ← hs]
    simpa using hv.le
  · have ha := error_share (Z := Z) hv (c := 1) zero_lt_one (sq_nonneg σ)
    have hs := Finset.sum_le_sum (s := Finset.range J) (fun j _ => error_share (Z := Z) hv (hc j) (hV j))
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [mul_add]
    exact (add_le_add ha hs).trans_eq (by dsimp [Z,totalWeight,c,V]; ring)

lemma config_steps (L M ν σ Δ ε : ℝ) :
    (config L M ν σ Δ ε).K + 1 = 2 ^ depth L Δ ε := by
  change 2 ^ depth L Δ ε - 1 + 1 = _
  have : 0 < 2 ^ depth L Δ ε := by positivity
  omega

lemma calls_bound {L M ν σ Δ ε : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hε : 0 < ε) :
    let J := depth L Δ ε
    let η := ε / (4 * L)
    let Z := totalWeight J η M ν σ
    (calls (config L M ν σ Δ ε) : ℝ) ≤ 2^J + Z^2 / (ε^2/16) := by
  intro J η Z
  let c := fun j => (multiplicity J j : ℝ)
  let V := variance η M ν σ
  let v := ε^2/16
  have hv : 0 < v := by dsimp [v]; positivity
  have hz : 0 ≤ Z := total_nonneg _ _ _ _ _
  have ha := cost_share hv hz (c := 1) zero_lt_one (sq_nonneg σ)
  have hs := Finset.sum_le_sum (s := Finset.range J) (fun j _ => cost_share hv hz
    (show 0 < c j by dsimp only [c]; exact_mod_cast cost_pos J j) (variance_nonneg (η := η) (by dsimp [η]; positivity) hM ν σ j))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hc : 1 + ∑ j ∈ Finset.range J, c j = (2 : ℝ)^J := by dsimp only [c]; exact_mod_cast multiplicity_sum J
  rw [calls_block _ (config_steps ..)]
  push_cast
  change ↑(batchSize v Z 1 (σ^2)) + ∑ j ∈ Finset.range J, c j * batchSize v Z (c j) (V j) ≤ _
  rw [← hc]
  calc _ ≤ _ := add_le_add (by simpa only [one_mul] using ha) hs
       _ = _ := by change _ = _ + Z^2/v; dsimp only [Z,totalWeight,c,V]; ring

end OracleTemplate.LevelAllocation
