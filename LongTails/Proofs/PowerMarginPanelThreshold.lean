import LongTails.Proofs.PowerMarginPanelEnd
import LongTails.Proofs.PowerMarginImprovement

open Real Finset MeasureTheory OracleTemplate
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

open PowerMarginMasked PowerMarginBudget Beam

variable {p : Params} {L T a M : ℝ} {n : ℕ}
set_option exponentiation.threshold 1400

lemma threshold (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ)
    (ha : a = min (p.G / 5 : ℝ) (min p.ρ ((1/(2*p.κ))^(1/p.β))/6))
    {b : ℝ} (hb : b = min p.β 1) (he : 8*p.ε ≤ a)
    (hT : T = (p.d:ℝ)^(1+b)/(p.κ*p.ε^p.β)^2)
    (hL : L = 2^20/p.β * log (8*p.d/(p.κ*(p.ε*√M)^p.β))) (hl : p.β < 1/2)
    (hm : M = min (p.d:ℝ) ((a/p.ε)^2))
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d))
    (hn : n ≤ ⌊T*(M^(1-p.β)/(2^1000*L^96))⌋₊) :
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
  have hβ := hp.2.1.1
  have ha' : 0 < a := by linarith
  have hu : 1 ≤ a/p.ε := (one_le_div hε).mpr (by linarith)
  have hm₀ : 1 ≤ M := by rw [hm]; exact le_min hd (one_le_pow₀ hu)
  have hm' : 0 < M := zero_lt_one.trans_le hm₀
  have hx : √M ≤ a/p.ε := (sqrt_le_iff.mpr ⟨by linarith, hm.trans_le (min_le_right _ _)⟩)
  let u := p.ε * √M
  have h₁ : u ≤ a := by unfold u; rw [mul_comm]; exact (le_div_iff₀ hε).mp hx
  have h₂ : p.ε ≤ u := le_mul_of_one_le_right hε.le (one_le_sqrt.mpr hm₀)
  have hp₀ : 0 < u := hε.trans_le h₂
  have hr := PowerMarginBudget.range hp hf ha.le he
  have hs : p.κ*u^p.β ≤ 1/2 := (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hp₀.le (by linarith : u ≤ 6*a) hβ.le) hκ.le).trans hr.signal
  have hL₀ : 1 ≤ L := by
    have hh : 1 ≤ log (8*p.d/(p.κ*u^p.β)) := by
      rw [le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hs (exp_pos 1).le,exp_one_lt_d9]
    rw [hL]
    exact one_le_mul_of_one_le_of_one_le ((one_le_div hβ).mpr (by linarith)) hh
  have hl₀ : 0 < L := zero_lt_one.trans_le hL₀
  have hbb : b = p.β := hb.trans (min_eq_left (by linarith))
  have hq : (p.κ*u^p.β)^2 = (p.κ*p.ε^p.β)^2 * M^p.β := by
    unfold u
    rw [mul_rpow hε.le (by positivity),←mul_assoc,mul_pow _ ((√M)^p.β),
      ←rpow_mul_natCast (by positivity : 0 ≤ √M),mul_comm p.β (↑(2:ℕ):ℝ),
      rpow_natCast_mul (by positivity : 0 ≤ √M),sq_sqrt hm'.le]
  have hh : T*(M^(1-p.β)/(2^1000*L^96)) =
      (p.d:ℝ)^(1+p.β)*M/(2^1000*L^96*(p.κ*u^p.β)^2) := by
    rw [hT,hbb,hq,rpow_sub hm',rpow_one]
    ring
  rw [hh] at hn
  have hn' := (Nat.cast_le (α:=ℝ) |>.mpr hn).trans (Nat.floor_le (by positivity))
  have hu₈ : 8*p.ε ≤ u := by
    by_contra! h'
    have hm'' : M ≤ 64 := by
      have hh' := (mul_lt_mul_iff_right₀ hε).mp
        (show p.ε * √M < p.ε * 8 by unfold u at h'; linarith)
      nlinarith [sq_sqrt hm'.le,sqrt_nonneg M]
    have hq' := mul_le_mul_of_nonneg_left (rpow_le_rpow hε.le h₂ hβ.le) hκ.le
    have hq'' := pow_le_pow_left₀ (by positivity) hq' 2
    rw [hT,hbb,div_div] at h
    have hw := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (h.trans_le hn')
    have hr' := one_le_pow₀ hL₀ (n:=96)
    have hx' : 2^1000*(p.κ*p.ε^p.β)^2 ≤ 2^1000*L^96*(p.κ*u^p.β)^2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hq''.trans
        (le_mul_of_one_le_left (sq_nonneg _) hr')) (by positivity)
    have hy := (mul_lt_mul_iff_right₀
      (show 0 < (p.d:ℝ)^(1+p.β) by positivity)).mp (by rw [← mul_assoc _ M]; exact hw :
        (p.d:ℝ)^(1+p.β)*(2^1000*L^96*(p.κ*u^p.β)^2) <
        (p.d:ℝ)^(1+p.β)*(M*((p.κ*p.ε^p.β)^2*2^119)))
    linarith only [hx',hy,mul_le_mul_of_nonneg_right hm'' (sq_nonneg (p.κ*p.ε^p.β)),
      show 0 < (p.κ*p.ε^p.β)^2 by positivity]
  have hm₂ : M = min (p.d:ℝ) ((u/p.ε)^2) := by
    have eq : u/p.ε = √M := by unfold u; field_simp
    rw [eq,sq_sqrt hm'.le,min_eq_right (hm.trans_le (min_le_left _ _))]
  rw [hT,hbb] at h
  let k := ⌊M/(2^660*L^82)⌋₊
  have F : Beam.Field p u M L p.d k n :=
    ⟨⟨PowerMarginBudget.range hp hf (h₁.trans ha.le) hu₈,hl.le⟩,rfl,hL,hm₂,h,hn',rfl⟩
  exact PowerMarginPolicy.Hard.fail hp F.transfer F.conclude A

end LongTails.Proofs.PowerMarginPanel
