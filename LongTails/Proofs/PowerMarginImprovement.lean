import LongTails.Proofs.PowerMarginWaveCost
import LongTails.Proofs.PowerMarginBind
import LongTails.Proofs.PowerMarginCenteredCost

open Real Finset MeasureTheory OracleTemplate
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginTuning

open PowerMarginJet PowerMarginMasked PowerMarginTube PowerMarginSchedule

variable {p : Params} {D L T a : ℝ} {n d l : ℕ}
set_option exponentiation.threshold 1400

open PowerMarginBudget

lemma threshold (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ)
    (ha : a = min (p.G / 5 : ℝ) (min p.ρ ((1/(2*p.κ))^(1/p.β))/6))
    {b : ℝ} (hb : b = min p.β 1) (he : 8*p.ε ≤ a)
    (hT : T = (p.d:ℝ)^(1+b)/(p.κ*p.ε^p.β)^2)
    (hL : L = log (8*p.d)) (hl : 1/2 ≤ p.β) (hu : p.β < 1)
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d))
    (hn : n ≤ ⌊min ((p.d:ℝ)^2/2^30) (T*(a/p.ε)^2/(2^1304*L^29))⌋₊) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => n) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have hε := hp.2.2.2.2.2.2
  have hκ := hp.2.2.1
  have hd : 1 ≤ (p.d:ℝ) := by exact_mod_cast NeZero.pos p.d
  have hd₀ : 0 < (p.d:ℝ) := by linarith
  have hT₀ : 0 < T := by rw [hT]; positivity
  rcases le_or_gt (n:ℝ) (T/2^119) with h|h
  · apply PowerMarginLower.general hp hf ha hb he hT A
    apply Nat.le_floor
    obtain ⟨hv,_,_,hg,_⟩ := exponent hp hb
    have he₁ : 1 ≤ a/p.ε := (one_le_div hε).mpr (by linarith)
    exact h.trans (le_mul_of_one_le_right (by positivity) (le_min
      (one_le_rpow he₁ hv.le) (one_le_rpow hd hg.le)))
  have hL₀ : 0 < L := by rw [hL]; exact Real.log_pos (by linarith)
  have hc := zero_lt_one.trans_le Cpos
  have hn' := le_min_iff.mp ((Nat.cast_le (α:=ℝ) |>.mpr hn).trans
    (Nat.floor_le (le_min (by positivity) (by positivity))))
  rw [hb,min_eq_left hu.le] at hT
  have hnum : (2:ℝ)^700*C^4 ≤ 2^1304 := by
    rw [show (2:ℝ)^1304 = 2^700 * (2^151)^4 by rw [←pow_mul,←pow_add]]
    gcongr
    exact Cbound
  have hv := hn'.2.trans (div_le_div_of_nonneg_left (by positivity)
    (show 0 < (2:ℝ)^700*C^4*L^29 by positivity) (mul_le_mul_of_nonneg_right hnum
      (by positivity : 0 ≤ L^29)))
  have H : Regime p n a p.d L T :=
    ⟨PowerMarginBudget.range hp hf ha.le he,hl,hu,rfl,hL,hT,hn'.1,h,hv⟩
  exact PowerMarginPolicy.Hard.fail hp H.transfer (H.hard H.schedule) A

end LongTails.Proofs.PowerMarginTuning
