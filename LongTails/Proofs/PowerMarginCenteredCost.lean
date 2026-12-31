import LongTails.Proofs.PowerMarginFrontier
import LongTails.Proofs.PowerMarginRecovery

namespace LongTails.Proofs.PowerMarginCenteredCost

open Real MeasureTheory OracleTemplate
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open PowerMarginBudget

variable {p : Params} {a b T D L : ℝ}

lemma priced (hp : parameterRange p) (hβ : p.β ≤ 1)
    (hT : T = (p.d:ℝ)^(1+p.β)/(p.κ*p.ε^p.β)^2)
    (hD : 0 < D) (hL : 0 < L) {k N : ℕ} (hk : D ≤ 2048*(k:ℝ))
    (hn : N ≤ ⌊T*(D^(1-2*p.β)/(2^140*L^p.β))⌋₊) :
    20*N*(p.κ*(4*(p.ε*D)*(64*√(L/p.d)))^p.β)^2 ≤ p.d*(k:ℝ)/512 := by
  have hd := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos p.d)
  have hε := hp.2.2.2.2.2.2
  have hκ := hp.2.2.1
  have hb := hp.2.1.1
  have hT₀ : 0 < T := by rw [hT]; positivity
  have hn' := (Nat.cast_le (α:=ℝ) |>.mpr hn).trans (Nat.floor_le (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn'
    (by norm_num : (0:ℝ) ≤ 20)) (sq_nonneg _)) ?_
  rw [hT,rpow_add hd,rpow_one,rpow_sub hD,rpow_one,
    show D^(2*p.β)=(D^p.β)^2 by rw [mul_comm,← rpow_mul_natCast hD.le]; norm_num]
  have he : (4*(p.ε*D)*(64*√(L/p.d)))^p.β =
      ((256:ℝ)^p.β*p.ε^p.β*D^p.β)*(√(L/p.d))^p.β := by
    rw [show (4*(p.ε*D)*(64*√(L/p.d))) = 256*p.ε*D*√(L/p.d) by ring,
      mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),
      mul_rpow (by positivity) (by positivity)]
  have hs : ((√(L/p.d))^p.β)^2 = L^p.β / (p.d:ℝ)^p.β := by
    rw [← rpow_mul_natCast (by positivity),mul_comm p.β, rpow_natCast_mul (by positivity),
      sq_sqrt (by positivity),div_rpow hL.le hd.le]
  have hv : (256:ℝ)^p.β ≤ 256 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) hβ).trans_eq (rpow_one _)
  rw [he,mul_pow,mul_pow,mul_pow,hs]
  have hi : ((256:ℝ)^p.β)^2*D ≤ 256^2*(2048*k) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hv 2) hk hD.le (by norm_num)
  field_simp
  nlinarith only [hi,Nat.cast_nonneg (α:=ℝ) k]

lemma threshold (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ)
    (ha : a = min (p.G / 5 : ℝ) (min p.ρ ((1/(2*p.κ))^(1/p.β))/6))
    (hb : b = min p.β 1) (he : 8*p.ε ≤ a)
    (hT : T = (p.d:ℝ)^(1+b)/(p.κ*p.ε^p.β)^2)
    {C : ℝ} (hc : C = min (p.d:ℝ) ((a/p.ε)^2)) (hL : L = log (8*p.d))
    (hD : D = min (p.d:ℝ) (a/p.ε))
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) {N : ℕ}
    (hn : N ≤ ⌊max (max (T/2^119*min ((a/p.ε)^(4*b-2*p.β)) ((p.d:ℝ)^(1-p.β/(2*b))))
      ((b*p.d/L)^(1+b/2)*C^(1-p.β/2)/(2^140*p.κ*p.ε^p.β)))
      (T*(D^(1-2*p.β)/(2^140*L^b)))⌋₊) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => N) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  rw [max_def] at hn
  split at hn
  case isFalse =>
    rw [show b*p.d/L = (p.d:ℝ)/(L/b) by rw [div_div_eq_mul_div,mul_comm]] at hn
    exact PowerMarginFrontier.threshold hp hf ha hb he hT hc (congrArg (· / b) hL) A hn
  have hε := hp.2.2.2.2.2.2
  have hκ := hp.2.2.1
  have hβ := hp.2.1.1
  have hd : 1 ≤ (p.d:ℝ) := by exact_mod_cast NeZero.pos p.d
  have hd₀ : 0 < (p.d:ℝ) := by linarith
  have hb' : 0 < b := hb.symm ▸ lt_min hβ one_pos
  have hu : b ≤ 1 := hb.le.trans (min_le_right _ _)
  have hl : 1 ≤ L := (PowerMarginTariff.scale hd hb' hu rfl).1.trans_eq hL.symm
  have hl' : 0 < L := by linarith
  have hT₀ : 0 < T := by rw [hT]; positivity
  have he₁ : 1 ≤ a/p.ε := (one_le_div hε).mpr (by linarith)
  have h₁ : 1 ≤ D := (le_min hd he₁).trans hD.ge
  have hD₀ : 0 < D := by linarith
  by_cases hs : D ≤ 65536 ∨ 1 ≤ p.β
  · have hh : D^(1-2*p.β) ≤ 65536 := by
      rcases hs with h|h
      · exact (rpow_le_rpow_of_exponent_le h₁ (by linarith : 1-2*p.β ≤ 1)).trans
          ((rpow_one D).le.trans h)
      exact (rpow_le_rpow_of_exponent_le h₁ (by linarith : 1-2*p.β ≤ 0)).trans
        (by rw [rpow_zero]; norm_num)
    obtain ⟨hv,_,_,_,_⟩ := exponent hp hb
    have hj : D^(1-2*p.β)/(2^140*L^b) ≤ 1/2^119 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hh,one_le_rpow hl hb'.le]
    apply PowerMarginLower.general hp hf ha hb he hT A
    apply hn.trans
    apply Nat.floor_mono
    apply (mul_le_mul_of_nonneg_left hj hT₀.le).trans
    rw [← mul_div_assoc,mul_one]
    obtain ⟨_,_,_,hg,_⟩ := exponent hp hb
    exact le_mul_of_one_le_right (by positivity) (le_min (one_le_rpow he₁ hv.le)
      (one_le_rpow hd hg.le))
  push Not at hs
  have hbe := hb.trans (min_eq_left hs.2.le)
  rw [hbe] at hn hT
  let k := ⌊D/1024⌋₊
  have hk : 64 ≤ (k:ℝ) := by
    exact_mod_cast Nat.le_floor (show ((64:ℕ):ℝ) ≤ D/1024 by push_cast; linarith [hs.1])
  have hk₀ : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith)
  let : NeZero k := ⟨hk₀.ne'⟩
  have hk' : (k:ℝ) ≤ D/1024 := Nat.floor_le (by positivity)
  have hr : D/1024 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk'' : D ≤ 2048*k := by linarith
  have hkd : 1024*(k:ℝ) ≤ p.d := by linarith [hD.le.trans (min_le_left _ _)]
  have hg : p.ε*D ≤ a := by
    rw [mul_comm,← le_div_iff₀ hε]
    exact hD.le.trans (min_le_right _ _)
  have H := PowerMarginBudget.range hp hf (hg.trans_eq ha)
    (by nlinarith [hs.1] : 8*p.ε ≤ p.ε*D)
  have hlog : log k ≤ L := (log_le_log (by positivity) (by linarith : (k:ℝ) ≤ 8*p.d)).trans_eq hL.symm
  have hs' : 256*(8+log k) ≤ p.d*(64*√(L/p.d))^2 := by
    rw [mul_pow,sq_sqrt (by positivity),← mul_assoc,mul_comm (p.d:ℝ),mul_assoc,
      mul_div_cancel₀ _ hd₀.ne']
    linarith
  exact PowerMarginRecovery.failure H hs.2.le (by positivity) hk hkd
    (by nlinarith [mul_le_mul_of_nonneg_right hk' hε.le]) (by positivity) hs' rfl A
    (priced hp hs.2.le hT hD₀ hl' hk'' hn)

end LongTails.Proofs.PowerMarginCenteredCost
