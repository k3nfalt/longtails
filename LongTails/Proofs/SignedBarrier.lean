import LongTails.Proofs.SignedAggregate
import LongTails.Proofs.SignedExecution

noncomputable section

open Real MeasureTheory LongTails.Setups.RandomizedGdSchedule
open LongTails.Proofs.SignedPower LongTails.Proofs.SignedRates
open LongTails.Proofs.SignedAggregate LongTails.Proofs.SignedExecution

namespace LongTails.Proofs.SignedBarrier

lemma strict_power (s : Supply) : 1/2 < log (base s) / log (ratio s) := by
  obtain ⟨hc,hu⟩ := ratio_bounds s
  have hb : 0 < base s := by linarith [(base_bounds s).1]
  have hl := log_lt_log (by linarith : 0 < ratio s) hu
  rw [log_pow] at hl
  push_cast at hl
  apply (lt_div_iff₀ (log_pos (by linarith : 1 < ratio s))).mpr
  linarith

lemma round_down {b c ε : ℝ} {a n : ℕ} (hb : 1 < b) (hc : 1 < c) (he : 0 < ε)
    (ht : ε ≤ 1/c^a) (hn : n < ⌊(1/ε) ^ (log b / log c) / b⌋₊+1) :
    ∃ k : ℕ, a ≤ k ∧ ε*c^k ≤ 1 ∧ (n:ℝ) ≤ b^k := by
  have hp := zero_lt_one.trans hb
  have hq := zero_lt_one.trans hc
  have hv : c^a ≤ 1/ε := (le_div_iff₀ he).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ht)
  let t := log (1/ε) / log c
  have ha : (a:ℝ) ≤ t := (le_div_iff₀ (log_pos hc)).mpr (by
    rw [← log_pow]
    exact log_le_log (by positivity) hv)
  let k := ⌊t⌋₊
  refine ⟨k, Nat.le_floor ha, ?_, ?_⟩
  · have hh := (le_div_iff₀ (log_pos hc)).mp
      (show (k:ℝ) ≤ log (1/ε) / log c from Nat.floor_le ((Nat.cast_nonneg a).trans ha))
    rw [← log_pow] at hh
    have hu := (log_le_log_iff (by positivity) (by positivity)).mp hh
    rw [mul_comm]
    exact (le_div_iff₀ he).mp hu
  have hx : (n:ℝ) ≤ (1/ε) ^ (log b / log c) / b :=
    (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_lt_succ hn)
  refine hx.trans ((div_le_iff₀ hp).mpr ?_)
  rw [← pow_succ]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity), log_pow, Nat.cast_succ]
  have hf : t ≤ (k:ℝ) + 1 := (Nat.lt_floor_add_one t).le
  exact le_trans (le_of_eq (show log b / log c * log (1/ε) = t * log b by
    unfold t
    ring)) (mul_le_mul_of_nonneg_right hf (log_pos hb).le)

lemma common (s : Supply) {ε : ℝ} {n : ℕ} (he : 0 < ε)
    (ht : ε ≤ 1/ratio s ^ ⌈cut s⌉₊)
    (hn : n < ⌊(1/ε) ^ (log (base s) / log (ratio s)) / base s⌋₊+1) :
    ∃ p : Problem, p.Valid ∧ p.L = 1 ∧ ε * ‖p.x0 - p.xstar‖^2 ≤ 1 ∧
      ∀ h : Schedule, 1 ≤ p.f (gd p h n) - p.f p.xstar := by
  obtain ⟨k,hk,hc,hb⟩ := round_down (by linarith [(base_bounds s).1] : 1 < base s)
    (by linarith [(ratio_bounds s).1] : 1 < ratio s) he ht hn
  have hcut : cut s ≤ (k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  obtain ⟨p,hp,hl,hr,hw⟩ := obstruction (bundle_budget hcut n) n (bundle_wins hcut hb)
  exact ⟨p,hp,hl,(mul_le_mul_of_nonneg_left (hr.trans (price_bound hcut hb)) he.le).trans hc,hw⟩

lemma fail (s : Supply) (q : Params) (he : 0 < q.ε)
    (law : ProbabilityMeasure Schedule) (n : ℕ) (ht : q.ε ≤ 1/ratio s ^ ⌈cut s⌉₊)
    (hn : n < ⌊(1/q.ε) ^ (log (base s) / log (ratio s)) / base s⌋₊+1) :
    ∃ p : Problem, p.Valid ∧ ¬ meets q p law n := by
  obtain ⟨p,hp,hl,hr,hw⟩ := common s he ht hn
  refine ⟨p,hp,?_⟩
  rintro ⟨hi,hu⟩
  have hh := integral_mono (integrable_const (1:ℝ)) hi hw
  rw [integral_const, probReal_univ, one_smul] at hh
  rw [hl] at hu
  linarith

end LongTails.Proofs.SignedBarrier
