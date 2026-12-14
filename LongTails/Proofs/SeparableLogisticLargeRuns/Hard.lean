import LongTails.Proofs.SeparableLogisticLargeRuns.Cycle
import LongTails.Proofs.SeparableLogisticThreeRows

namespace LongTails.Proofs.SeparableLogisticLargeRuns

open Real Set LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution SeparableLogisticPairRuns SeparableLogisticThreeRows

namespace Par

variable (F : Par)

noncomputable def frame (θ : ℝ) : Frame := ⟨F.δ, θ, 3 - F.μ - θ, F.S θ⟩

lemma weights_eq (θ : ℝ) {w : State} {u : St} (hv : w.E - (1 - F.δ) * w.lam = u.v)
    (hZ : w.E + F.δ * w.lam = u.Z) (hh : w.h = u.h) : (F.frame θ).weight F.B w 0 = F.p u ∧
      (F.frame θ).weight F.B w 1 = F.q u ∧ (F.frame θ).weight F.B w 2 = F.r θ u := by
  refine ⟨?_, ?_, ?_⟩
  · change Real.sigmoid (-(F.B * (w.lam + w.E))) = wt (F.B * F.x u)
    rw [sigmoid_eq, x, ← hv, ← hZ]
    congr 2; ring
  · change Real.sigmoid (-(F.B * (w.E - (1 - F.δ) * w.lam))) = wt (F.B * u.v)
    rw [sigmoid_eq, hv]
  · change Real.sigmoid (-(F.B * (w.h - (θ + (3 - F.μ - θ) * F.δ) * w.lam -
      (θ + 2 * (3 - F.μ - θ)) * w.E))) = wt (F.B * F.y θ u)
    rw [sigmoid_eq, y, x, ← hv, ← hZ, ← hh]
    congr 2; ring

lemma orbit_eq (θ : ℝ) (t : ℕ) : let w := (F.frame θ).orbit F.B t
    w.E - (1 - F.δ) * w.lam = (F.orb t θ).v ∧ w.E + F.δ * w.lam = (F.orb t θ).Z ∧
      w.h = (F.orb t θ).h := by
  induction t with
  | zero => simp [Frame.orbit, orb]
  | succ t ih =>
    obtain ⟨hv, hZ, hh⟩ := ih
    obtain ⟨e0, e1, e2⟩ := F.weights_eq θ hv hZ hh
    rw [Frame.orbit_succ, orb_succ]
    simp only [Frame.next, e0, e1, e2]
    refine ⟨?_, ?_, ?_⟩
    · change _ = (F.orb t θ).v + _ - _ + _
      rw [← hv]; unfold frame; ring
    · change _ = (F.orb t θ).Z + _
      rw [← hZ]; unfold frame; ring
    · change _ = (F.orb t θ).h + _
      rw [← hh]; rfl

lemma misses {j N : ℕ} (C : Count F j N) {p : Params} (hn : (p.n : ℕ) = 3) (rp : 0 < p.R)
    (gp : 0 < p.γ) {η : ℝ} (rate : 3 * F.B = η * p.R^2)
    (cond : 2 / F.δ + 1 / F.s = (p.R / p.γ)^2) (target : 3 * p.ε < F.δ / 100) :
    ∃ D : Instance p, ∀ t : ℕ, (t:ℝ) < 6/10 / F.δ * N →
      p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  obtain ⟨θ, h, live⟩ := alive C
  obtain ⟨t0, t1⟩ := θ_mem h
  have d0 := F.δ_pos
  have d1 := F.δ_le
  have m0 := F.μ_pos
  have m1 := F.μ_le
  norm_num at d1 m1
  obtain ⟨_, _, _, _, S1, S0, _, _⟩ := small_numbers h
  have V : (F.frame θ).Valid := by
    refine ⟨d0, by change F.δ ≤ 1; linarith, by change 0 ≤ θ; linarith,
      by change 0 ≤ 3 - F.μ - θ; linarith, S0, ?_⟩
    change (θ + (3 - F.μ - θ) * F.δ)^2 + (3 - F.μ - θ)^2 * (1 - (1 - F.δ)^2) + F.S θ ≤ 1
    have b0 : 0 ≤ θ + (3 - F.μ - θ) * F.δ := by nlinarith
    have b1 : θ + (3 - F.μ - θ) * F.δ ≤ 68/100 := by nlinarith
    have k2 : (3 - F.μ - θ)^2 ≤ 9 := by nlinarith
    have m2 : 1 - (1 - F.δ)^2 ≤ 2 * F.δ := by nlinarith
    have km := mul_le_mul k2 m2 (by nlinarith) (by norm_num)
    nlinarith
  obtain ⟨D, fail⟩ := Frame.misses V hn rp gp rate (by
    change 2 / F.δ + (1 + θ + 2 * (3 - F.μ - θ))^2 / ((7 - 2 * F.μ - θ)^2 * F.s) = _
    have A0 : 0 < 7 - 2 * F.μ - θ := by linarith
    have s0 := F.s_pos
    rw [← cond, show 1 + θ + 2 * (3 - F.μ - θ) = 7 - 2 * F.μ - θ by ring]
    congr 1
    field_simp)
  refine ⟨D, fun t ht => fail t fun i hi => ?_⟩
  obtain ⟨hv, hZ, hh⟩ := F.orbit_eq θ i
  obtain ⟨e0, e1, e2⟩ := F.weights_eq θ hv hZ hh
  rcases live i ((Nat.cast_le.mpr hi).trans_lt ht) with q | q | q
  · exact ⟨0, target.trans_le (q.trans_eq e0.symm)⟩
  · exact ⟨1, target.trans_le (q.trans_eq e1.symm)⟩
  · exact ⟨2, target.trans_le (q.trans_eq e2.symm)⟩

end Par

structure Regime (H B c : ℝ) : Prop where
  large : (10:ℝ)^100 ≤ H
  lo : H ≤ c
  hot : c * log H ≤ 10^36 * B

namespace Regime

variable {H B c : ℝ}

lemma log_large (R : Regime H B c) : 200 ≤ log H := by
  have h : (8:ℝ)^100 ≤ H :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) 100).trans R.large
  have eight : log (8:ℝ) = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  have := log_le_log (by positivity) h
  rw [log_pow] at this
  rw [eight] at this
  push_cast at this
  linarith [log_two_gt_d9]

lemma B_large (R : Regime H B c) : c ≤ 10^34 * B ∧ 10^60 ≤ B := by
  have L := R.log_large
  have a := R.large
  have b := R.lo
  have c0 : 0 < c := by linarith [show (0:ℝ) < 10^100 by positivity]
  have h := mul_le_mul_of_nonneg_left L c0.le
  have := R.hot
  norm_num at *
  constructor <;> linarith

lemma room (R : Regime H B c) : 5 * 10^7 * log B ≤ B * (10^44 / H) := by
  have L := R.log_large
  have a := R.large
  have H0 : 0 < H := by linarith [show (0:ℝ) < 10^100 by positivity]
  have c0 : 0 < c := H0.trans_le R.lo
  have b0 : 0 < B := by linarith [R.B_large.2, show (0:ℝ) < 10^60 by positivity]
  obtain ⟨u, hu⟩ : ∃ u, u = c * log H / 10^36 := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have ratio : 1 ≤ B / u := by
    rw [one_le_div u0, hu, div_le_iff₀ (by positivity)]
    linarith [R.hot]
  have cH : 1 ≤ c / H := (one_le_div H0).mpr R.lo
  have lc : log c ≤ c / H * log H := by
    have e := log_le_sub_one_of_pos (div_pos c0 H0)
    rw [log_div c0.ne' H0.ne'] at e
    nlinarith
  have lu : log u ≤ 2 * (c / H * log H) := by
    have : u ≤ c^2 := by
      have l := (log_le_sub_one_of_pos H0).trans (by linarith [R.lo] : _ ≤ c)
      rw [hu, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left l c0.le
      nlinarith [sq_nonneg c]
    have := log_le_log u0 this
    rw [log_pow] at this
    push_cast at this
    linarith
  have lB : log B ≤ B / u * (2 * (c / H * log H)) := by
    have e := log_le_sub_one_of_pos (div_pos b0 u0)
    rw [log_div b0.ne' u0.ne'] at e
    have : 1 ≤ 2 * (c / H * log H) := by nlinarith
    nlinarith
  have e : B / u * (2 * (c / H * log H)) = 2 * 10^36 * (B / H) := by
    rw [hu]
    have : log H ≠ 0 := by linarith
    field_simp
  rw [e] at lB
  calc
    _ ≤ 5 * 10^7 * (2 * 10^36 * (B / H)) := by linarith
    _ = B * (10^44 / H) := by ring

noncomputable def j (H c : ℝ) : ℕ := ⌈100 * c * (10^44 / H)⌉₊

lemma numbers (R : Regime H B c) : 0 < H ∧ 0 < c ∧ 10^44 ≤ c * (10^44 / H) ∧
    100 * c * (10^44 / H) ≤ j H c ∧ (j H c : ℝ) ≤ 101 * c * (10^44 / H) ∧
    10^44 / H ≤ 1/10^50 ∧ c - 2 / (10^44 / H) ∈ Icc (c / 2) c := by
  have a := R.large
  have H0 : 0 < H := by linarith [show (0:ℝ) < 10^100 by positivity]
  have c0 : 0 < c := H0.trans_le R.lo
  have e : 10^44 ≤ c * (10^44 / H) := by
    rw [← mul_div_assoc, le_div_iff₀ H0]
    nlinarith [R.lo]
  refine ⟨H0, c0, e, Nat.le_ceil _, ?_, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * c * (10^44 / H))
    change (⌈_⌉₊ : ℝ) ≤ _
    linarith [show (1:ℝ) ≤ 10^44 by norm_num]
  · rw [div_le_iff₀ H0]
    norm_num at a ⊢
    linarith
  · have : 2 / (10^44 / H) = H / (5 * 10^43) := by field_simp; norm_num
    rw [this]
    have l := R.lo
    constructor
    · have : H / (5 * 10^43) ≤ c / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    · linarith [div_pos H0 (by positivity : (0:ℝ) < 5 * 10^43)]

noncomputable def par (R : Regime H B c) : Par where
  B := B
  δ := 10^44 / H
  μ := 12/10 / j H c
  s := 1 / (c - 2 / (10^44 / H))
  ν := 1 / B^4
  B_pos := by linarith [R.B_large.2, show (0:ℝ) < 10^60 by positivity]
  δ_pos := div_pos (by positivity) R.numbers.1
  δ_le := R.numbers.2.2.2.2.2.1.trans (by norm_num)
  μ_pos := by
    obtain ⟨_, _, e, f, _⟩ := R.numbers
    have : (0:ℝ) < j H c := by linarith [show (0:ℝ) < 10^44 by positivity]
    positivity
  μ_le := by
    obtain ⟨_, _, e, f, _⟩ := R.numbers
    have g : (10:ℝ)^44 ≤ j H c := by linarith [show (0:ℝ) < 10^44 by positivity]
    rw [div_le_iff₀ (by linarith [show (0:ℝ) < 10^44 by positivity])]
    norm_num at g ⊢
    linarith
  s_pos := by
    obtain ⟨_, c0, _, _, _, _, g, _⟩ := R.numbers
    exact one_div_pos.mpr (by linarith)
  s_le := by
    obtain ⟨_, c0, _, _, _, _, g, _⟩ := R.numbers
    have := R.large.trans R.lo
    apply one_div_le_one_div_of_le (by norm_num)
    norm_num at this ⊢
    linarith
  sat := by
    have b : 0 < B := by linarith [R.B_large.2, show (0:ℝ) < 10^60 by positivity]
    have l : 0 ≤ log B := log_nonneg (by linarith [R.B_large.2, show (1:ℝ) ≤ 10^60 by norm_num])
    have e : 1 / B^4 = exp (-(4 * log B)) := by
      rw [exp_neg, one_div, show 4 * log B = log (B^4) by rw [log_pow]; norm_num,
        exp_log (by positivity)]
    rw [e]
    apply exp_le_exp.mpr
    have := R.room
    linarith
  steep := by
    have h := R.B_large.2
    have b : 0 < B := by linarith [show (0:ℝ) < 10^60 by positivity]
    have : B * (1 / B^4) = 1 / B^3 := by field_simp
    rw [this]
    apply one_div_le_one_div_of_le (by norm_num)
    have := pow_le_pow_left₀ (by positivity) h 3
    norm_num at this ⊢
    linarith
  tiny := by
    obtain ⟨H0, c0, _⟩ := R.numbers
    obtain ⟨g, h⟩ := R.B_large
    have b : 0 < B := by linarith [show (0:ℝ) < 10^60 by positivity]
    have k := pow_le_pow_left₀ H0.le (R.lo.trans g) 2
    have b2 : 1 ≤ B^2 := one_le_pow₀ (by linarith [show (1:ℝ) ≤ 10^60 by norm_num])
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : B^2 ≤ B^4 := by nlinarith
    norm_num [mul_pow] at k ⊢
    linarith
  heat := by
    have h := R.B_large.2
    have : 1 ≤ log B := by
      rw [le_log_iff_exp_le (by linarith [show (0:ℝ) < 10^60 by positivity])]
      linarith [exp_one_lt_d9, show (3:ℝ) ≤ 10^60 by norm_num]
    have := R.room
    linarith
  narrow := by
    obtain ⟨H0, c0, _⟩ := R.numbers
    obtain ⟨g, h⟩ := R.B_large
    have b : 0 < B := by linarith [show (0:ℝ) < 10^60 by positivity]
    have l : 0 ≤ log B := log_nonneg (by linarith [show (1:ℝ) ≤ 10^60 by norm_num])
    have a : 100 / (10^44 / H) = H / 10^42 := by field_simp; norm_num
    rw [ge_iff_le, a]
    calc
      _ ≤ B := by
        rw [div_le_iff₀ (by positivity)]
        have := R.lo
        norm_num at g ⊢
        linarith
      _ = exp (log B) := (exp_log b).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith [R.room])

lemma count (R : Regime H B c) : R.par.Count (j H c) ⌊c / 10^10⌋₊ := by
  obtain ⟨H0, c0, e, f, f', d1, g, g'⟩ := R.numbers
  obtain ⟨k, h⟩ := R.B_large
  have b : 0 < B := by linarith [show (0:ℝ) < 10^60 by positivity]
  have D0 : 0 < 10^44 / H := by positivity
  have j0 : (0:ℝ) < j H c := by linarith [show (0:ℝ) < 10^44 by positivity]
  have two : (j H c : ℝ) + 2 ≤ 102 * c * (10^44 / H) := by
    linarith [show (2:ℝ) ≤ 10^44 by norm_num]
  have s1 : 1 / (c - 2 / (10^44 / H)) ≤ 2 / c := by
    rw [div_le_div_iff₀ (by linarith) c0]; linarith
  have s2 : 1 / c ≤ 1 / (c - 2 / (10^44 / H)) := one_div_le_one_div_of_le (by linarith) g'
  constructor
  · change 12/10 / (j H c : ℝ) * j H c = _
    field_simp
  · change 10^44 / H ≤ 1 / (c - 2 / (10^44 / H)) * j H c
    calc
      _ ≤ 1 / c * (100 * c * (10^44 / H)) := by
        rw [show 1 / c * (100 * c * (10^44 / H)) = 100 * (10^44 / H) by field_simp]
        linarith
      _ ≤ _ := mul_le_mul s2 f (by positivity) (le_trans (by positivity) s2)
  · change 1 / (c - 2 / (10^44 / H)) * (j H c + 2) ≤ _
    calc
      _ ≤ 2 / c * (102 * c * (10^44 / H)) :=
        mul_le_mul s1 two (by positivity) (by positivity)
      _ = 204 * (10^44 / H) := by field_simp; norm_num
      _ ≤ _ := by norm_num at d1 ⊢; linarith
  · change 1 / B^4 * (j H c + 2) ≤ _
    have cc : (j H c : ℝ) + 2 ≤ c := by
      refine two.trans ?_
      have := mul_le_mul_of_nonneg_left d1 c0.le
      norm_num at this ⊢
      linarith
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    refine (cc.trans k).trans ?_
    have b3 := pow_le_pow_left₀ (by positivity) h 3
    have := mul_le_mul_of_nonneg_left b3 b.le
    rw [show B * B^3 = B^4 by ring] at this
    norm_num at this ⊢
    linarith
  · change 1 / (c - 2 / (10^44 / H)) * (⌊c / 10^10⌋₊ : ℝ) ≤ _
    calc
      _ ≤ 2 / c * (c / 10^10) :=
        mul_le_mul s1 (Nat.floor_le (by positivity)) (by positivity) (by positivity)
      _ = 2 / 10^10 := by field_simp
      _ ≤ _ := by norm_num

end Regime

theorem large {p : Params} (n : (p.n : ℕ) = 3) {H B c η : ℝ} (big : (10:ℝ)^100 ≤ H)
    (lo : H ≤ c) (hot : c * log H ≤ 10^36 * B) (rp : 0 < p.R) (gp : 0 < p.γ)
    (cg : c = (p.R / p.γ)^2) (step : 3 * B = η * p.R^2) (risk : p.ε * H^2 ≤ 1) :
    ∃ D : Instance p, ∀ t : ℕ, (t:ℝ) ≤ c * H / 10^62 →
      p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  have R : Regime H B c := ⟨big, lo, hot⟩
  obtain ⟨H0, c0, e, f, f', d1, g, g'⟩ := R.numbers
  obtain ⟨D, fail⟩ := R.par.misses R.count n rp gp step (by
    change 2 / (10^44 / H) + 1 / (1 / (c - 2 / (10^44 / H))) = _
    rw [one_div_one_div, ← cg]; ring) (by
    change 3 * p.ε < 10^44 / H / 100
    have : p.ε ≤ 1 / H^2 := (le_div_iff₀ (by positivity)).mpr risk
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left this (by norm_num)) ?_
    rw [div_div, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 ≤ H := le_trans (by norm_num) big
    nlinarith)
  refine ⟨D, fun t ht => fail t (ht.trans_lt ?_)⟩
  change _ < 6/10 / (10^44 / H) * (⌊c / 10^10⌋₊ : ℝ)
  have fl : c / 10^11 ≤ (⌊c / 10^10⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (c / 10^10)
    have c1 := big.trans lo
    norm_num at this c1 ⊢
    linarith
  calc
    c * H / 10^62 < 6/10 / (10^44 / H) * (c / 10^11) := by
      rw [show 6/10 / (10^44 / H) * (c / 10^11) = c * H * (6 / 10^56) by field_simp,
        div_eq_mul_one_div]
      exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left fl (by positivity)

end LongTails.Proofs.SeparableLogisticLargeRuns
