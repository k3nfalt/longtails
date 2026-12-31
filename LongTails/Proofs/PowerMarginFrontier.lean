import LongTails.Proofs.PowerMarginLinear
import LongTails.Proofs.PowerMarginTariff

namespace LongTails.Proofs.PowerMarginFrontier

open Real MeasureTheory OracleTemplate
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open PowerMarginLink PowerMarginExecution PowerMarginBudget PowerMarginTariff

variable {p : Params} {a b C L : ℝ}

lemma dominant (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ) (he : p.ε ≤ a)
    (hr : a ≤ p.ρ) (hb : b = min p.β 1)
    (hc : C = min (p.d:ℝ) ((a/p.ε)^2)) (hL : L = log (8*p.d)/b)
    (hs : C ≤ 1024 ∨ 1 ≤ p.β) :
    (p.d/L)^(1+b/2)*C/(2^140*p.κ*a^p.β) ≤
      (p.d:ℝ)^(1+b)/(p.κ*p.ε^p.β)^2/2^119 *
        min ((a/p.ε)^(4*b-2*p.β)) ((p.d:ℝ)^(1-p.β/(2*b))) := by
  have hε := hp.2.2.2.2.2.2
  have hκ := hp.2.2.1
  have hβ := hp.2.1.1
  have ha : 0 < a := by linarith
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast NeZero.pos p.d
  have hb' : 0 < b := hb.symm ▸ lt_min hβ one_pos
  have hu : b ≤ 1 := hb.le.trans (min_le_right _ _)
  obtain ⟨hl,hl'⟩ := scale hd hb' hu hL
  have he' : 1 ≤ a/p.ε := (one_le_div hε).mpr (by linarith)
  have ha' : p.κ*a^p.β ≤ 1 := margin_le_one (canonical hp hf) ⟨ha,hr⟩
  have hC : C ≤ 1024*((a/p.ε)^p.β)^2 := by
    rcases hs with h|h
    · exact h.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (one_le_rpow he' hβ.le)))
    have h' : a/p.ε ≤ (a/p.ε)^p.β := by simpa using rpow_le_rpow_of_exponent_le he' h
    exact (hc.le.trans (min_le_right _ _)).trans ((pow_le_pow_left₀ (by positivity) h' 2).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hdc : (p.d/L)^(1+b/2) ≤ (p.d:ℝ)^(1+b) :=
    (rpow_le_rpow (div_nonneg (by positivity) (by linarith))
      (div_le_self (by positivity) (by linarith)) (by positivity : 0 ≤ 1+b/2)).trans
      (rpow_le_rpow_of_exponent_le hd (by linarith))
  obtain ⟨hv,_,_,hg,_⟩ := exponent hp hb
  apply le_trans _ (le_mul_of_one_le_right (by positivity)
    (le_min (one_le_rpow he' hv.le) (one_le_rpow hd hg.le)))
  apply le_trans (b := ((p.d:ℝ)^(1+b)*(1024*((a/p.ε)^p.β)^2))/(2^140*p.κ*a^p.β))
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hC (rpow_nonneg (div_nonneg (by positivity) (by linarith)) _) |>.trans
      (mul_le_mul_of_nonneg_right hdc (by positivity))
  rw [div_rpow ha.le hε.le]
  field_simp
  linarith only [ha']

lemma fit (hp : parameterRange p) (ha : 0 < a)
    (hc : C = min (p.d:ℝ) ((a/p.ε)^2))
    (hs : 1024 ≤ C) {k : ℕ} (hk : k = ⌊C/1024⌋₊) :
    1 ≤ (k:ℝ) ∧ (k:ℝ) ≤ p.d ∧ C ≤ 2048*k ∧
    1024*k ≤ (p.d:ℝ) ∧ 32*p.ε*√k ≤ a := by
  have hε := hp.2.2.2.2.2.2
  have h₁ : (1:ℝ) ≤ k := by
    rw [hk]
    exact_mod_cast Nat.le_floor (show ((1:ℕ):ℝ) ≤ C/1024 by push_cast; linarith)
  have h₂ : (k:ℝ) ≤ C/1024 := by rw [hk]; exact Nat.floor_le (by linarith)
  have h₃ : C/1024 < k + (1:ℝ) := by rw [hk]; exact Nat.lt_floor_add_one _
  have he := (le_min_iff.mp hc.le)
  refine ⟨h₁,by linarith [he.1],by linarith,by linarith [he.1],?_⟩
  apply le_of_sq_le_sq _ ha.le
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  have hh := he.2
  rw [div_pow,le_div_iff₀ (by positivity)] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h₂ (sq_nonneg p.ε)]

lemma afforded (hp : parameterRange p) (ha : 0 < a) (hu : p.β ≤ 1)
    (hL : L = log (8*p.d)/p.β)
    {k M N : ℕ} (h₁ : 1 ≤ (k:ℝ)) (hkd : k ≤ (p.d:ℝ)) (hc : C ≤ 2048*k)
    (hM : M = ⌈exp (8*L)⌉₊) (hC : 0 ≤ C)
    (hn : N ≤ ⌊(p.d/L)^(1+p.β/2)*C/(2^140*p.κ*a^p.β)⌋₊) :
    N*PowerMarginLabels.fee p k M a (8*(p.d:ℝ)^3) (32*√(L/p.d)) (1/(8*p.d)^4) ≤
      p.d*(k:ℝ)/512 := by
  have hd : (1:ℝ) ≤ p.d := h₁.trans hkd
  obtain ⟨hl,hl'⟩ := scale hd hp.2.1.1 hu hL
  have hLp : 0 < L := by linarith
  have ht := tariff hp hu ha h₁ hkd hL hM
  have hκ := hp.2.2.1
  have hn' : (N:ℝ) ≤ (p.d/L)^(1+p.β/2)*C/(2^140*p.κ*a^p.β) :=
    (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))
  apply (mul_le_mul_of_nonneg_right hn' (by positivity)).trans
  rw [rpow_add (by positivity),rpow_one,show L/(p.d:ℝ) = ((p.d:ℝ)/L)⁻¹ by rw [inv_div],
    inv_rpow (by positivity)]
  have hd' : 0 < (p.d:ℝ) := by positivity
  field_simp
  linarith only [hc,h₁]

lemma threshold (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ)
    {T : ℝ} (ha : a = min (p.G / 5 : ℝ) (min p.ρ ((1/(2*p.κ))^(1/p.β))/6))
    (hb : b = min p.β 1) (he : 8*p.ε ≤ a)
    (hT : T = (p.d:ℝ)^(1+b)/(p.κ*p.ε^p.β)^2)
    (hc : C = min (p.d:ℝ) ((a/p.ε)^2)) (hL : L = log (8*p.d)/b)
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) {N : ℕ}
    (hn : N ≤ ⌊max (T/2^119*min ((a/p.ε)^(4*b-2*p.β)) ((p.d:ℝ)^(1-p.β/(2*b))))
      ((p.d/L)^(1+b/2)*C^(1-p.β/2)/(2^140*p.κ*p.ε^p.β))⌋₊) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => N) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have hε := hp.2.2.2.2.2.2
  have hap : 0 < a := by linarith
  have hg := ha.le.trans (min_le_left _ _)
  have hr : a ≤ p.ρ/6 := (ha.le.trans (min_le_right _ _)).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  let g := p.ε*√C
  have hd : 1 ≤ (p.d:ℝ) := by exact_mod_cast NeZero.pos p.d
  have he₁ : 1 ≤ a/p.ε := (one_le_div hε).mpr (by linarith)
  have h₁ : 1 ≤ C := (le_min hd (one_le_pow₀ he₁)).trans hc.ge
  have hx (C : ℝ) (hc : 0 < C) (Y : ℝ) :
      Y*C^(1-p.β/2) / (2^140*p.κ*p.ε^p.β) =
      Y*C / (2^140*p.κ*(p.ε*√C)^p.β) := by
    rw [rpow_sub hc,rpow_one,mul_rpow hε.le (sqrt_nonneg _),Real.sqrt_eq_rpow,
      ← rpow_mul hc.le,show (1:ℝ)/2*p.β = p.β/2 by ring]
    ring
  rw [hx C (by linarith)] at hn
  have he₂ : p.ε ≤ g := le_mul_of_one_le_right hε.le (Real.one_le_sqrt.mpr h₁)
  have hg₁ : 0 < g := hε.trans_le he₂
  have hg₂ : g ≤ a := by
    rw [show g = p.ε*√C by rfl,mul_comm,← le_div_iff₀ hε]
    exact sqrt_le_iff.mpr ⟨by positivity,hc.le.trans (min_le_right _ _)⟩
  have hc' : C = min (p.d:ℝ) ((g/p.ε)^2) := by
    unfold g
    rw [mul_comm, mul_div_cancel_right₀ _ hε.ne',sq_sqrt (by linarith),min_eq_right
      (hc.le.trans (min_le_left _ _))]
  by_cases h : C ≤ 1024 ∨ 1 ≤ p.β
  · subst T
    have hdom := dominant hp hf he₂ (by linarith : g ≤ p.ρ) hb hc' hL h
    obtain ⟨hv,_,_,_,_⟩ := exponent hp hb
    have hdom' := hdom.trans (mul_le_mul_of_nonneg_left (min_le_min
      (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hg₂ hε.le) hv.le)
      le_rfl) (by positivity))
    rw [max_eq_left hdom'] at hn
    exact PowerMarginLower.general hp hf ha hb he rfl A hn
  rw [max_def] at hn
  split at hn
  · push Not at h
    have hbe : b = p.β := hb.trans (min_eq_left h.2.le)
    rw [hbe] at hL hn
    let k := ⌊C/1024⌋₊
    let M := ⌈exp (8*L)⌉₊
    obtain ⟨hk,hkd,hC,hl,he'⟩ := fit hp hg₁ hc' h.1.le (k := k) rfl
    have hk₀ : 1 ≤ k := by exact_mod_cast hk
    let : NeZero k := ⟨Nat.ne_of_gt hk₀⟩
    have hM : 0 < M := Nat.ceil_pos.mpr (exp_pos _)
    obtain ⟨hl₀,hl₁⟩ := scale (hk.trans hkd) hp.2.1.1 h.2.le hL
    have hLp : 0 < L := by linarith
    have hd₀ := NeZero.pos p.d
    exact PowerMarginPrice.failure hp (canonical hp hf) h.2.le hg₁ (by linarith)
      (by linarith) (by exact_mod_cast hkd : k ≤ p.d) hl he' hM
      (by positivity : 0 ≤ 32*√(L/p.d)) (by positivity : 0 < 1/(8*(p.d:ℝ))^4)
      (plan hk hkd hp.2.1.1 h.2.le hL rfl) A
      (afforded hp hg₁ h.2.le hL hk hkd hC rfl (by linarith) hn)
  · exact PowerMarginLower.general hp hf ha hb he hT A hn

end LongTails.Proofs.PowerMarginFrontier
