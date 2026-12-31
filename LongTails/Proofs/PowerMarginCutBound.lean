import LongTails.Proofs.PowerMarginCutRate

open LongTails.Setups.PowerMarginConvex
open LongTails.Algorithms.PowerMarginCuts
open Real

namespace LongTails.Proofs.PowerMarginCutRate

variable {d : ℕ} {a s t : ℝ} {G : NNReal}

lemma compact (hd : (1:ℝ) ≤ d) (ha : 0 < a) (hG : 16*a ≤ G) (hs : s ∈ Set.Ioc (0:ℝ) 1)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    let C := 2^33*(d:ℝ)^7*log (4*d)*log (2*G/a)
    passes a G s * (cap d a G + rounds d a G) * ⌈128*log (8*G*cap d a G/(s*a))/t^2⌉₊ ≤
      ⌈2048*C*log (2*G/a)*log (8*G*C/(s*a))/(s*t^2)⌉₊ := by
  intro C
  have hg : 0 < (G:ℝ) := by linarith
  have hs' := hs.1
  have ht' := ht.1
  obtain ⟨hr,hc,hC⟩ := cap_bounds hd ha hG
  change (cap d a G:ℝ) ≤ C at hC
  have hc' : (1:ℝ) ≤ cap d a G := hr.trans hc
  have hC' : 0 < C := by linarith
  have h₁ : 1 ≤ log (2*G/a) := by
    rw [← exp_le_exp,exp_log (by positivity),le_div_iff₀ ha]
    linarith only [mul_lt_mul_of_pos_right exp_one_lt_three ha,hG,ha]
  have h₂ : 1 ≤ log (8*G*C/(s*a)) := by
    rw [← exp_le_exp,exp_log (by positivity),le_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right exp_one_lt_three (mul_pos hs' ha),hG,ha,
      mul_le_of_le_one_left ha.le hs.2,le_mul_of_one_le_right hg.le (hc'.trans hC)]
  have hj : (passes a G s:ℝ) ≤ 4*log (2*G/a)/s := by
    have hh : 1 ≤ 2*log (2*G/a)/s := by rw [le_div_iff₀ hs']; linarith [hs.2]
    refine (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*log (2*G/a)/s)).le.trans ?_
    field_simp
    linarith [hs.2]
  have hn : (⌈128*log (8*G*cap d a G/(s*a))/t^2⌉₊:ℝ) ≤ 256*log (8*G*C/(s*a))/t^2 := by
    have hf : 1 ≤ 128*log (8*G*C/(s*a))/t^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [ht.2]
    have h₃ : 128*log (8*G*cap d a G/(s*a))/t^2 ≤ 128*log (8*G*C/(s*a))/t^2 := by
      have : 0 < (cap d a G:ℝ) := by linarith
      gcongr
    refine le_trans (Nat.cast_le.mpr (Nat.ceil_mono h₃)) ?_
    refine (Nat.ceil_lt_add_one (by linarith only [hf])).le.trans ?_
    field_simp
    nlinarith [ht.2]
  have hu : (cap d a G:ℝ) + rounds d a G ≤ 2*C := by linarith only [hc,hC]
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  have h := mul_le_mul hj hu (by positivity) ((Nat.cast_nonneg _).trans hj)
  exact (mul_le_mul h hn (by positivity) ((by positivity : 0 ≤ (passes a G s:ℝ) *
    ((cap d a G:ℝ) + rounds d a G)).trans h)).trans_eq (by ring)

lemma cut_compact {p : Params} (hp : parameterRange p) (hψ : ∃ ψ, Transfer p ψ) (hε : p.ε < p.G) :
    let a := p.ε / 16
    let s := min 1 (p.ρ/(2*p.G))
    let C := 2^33*(p.d:ℝ)^7*log (4*p.d)*log (2*p.G/a)
    let t := p.κ*(s*a/(2^30*p.d^6))^p.β
    cutCost p ≤ ⌈2048*C*log (2*p.G/a)*log (8*p.G*C/(s*a))/(s*t^2)⌉₊ := by
  intro a s C t
  obtain ⟨hG,_,hk,_,hρ,_,he⟩ := hp
  have hg : 0 < (p.G:ℝ) := by positivity
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast NeZero.pos p.d
  have hd' : (0:ℝ) < p.d := by linarith
  have ha : 0 < a := by unfold a; positivity
  have ha' : 16*a ≤ p.G := by unfold a; linarith
  have hs : s ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨lt_min zero_lt_one (div_pos hρ.1 (by positivity)),min_le_left _ _⟩
  have h₁ : 0 < threshold p.d s a := by have := hs.1; unfold threshold; positivity
  have h₂ : threshold p.d s a ≤ p.ρ := by
    have hw : s*(2*p.G) ≤ p.ρ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    exact (threshold_le hd ha hs.1).trans ((mul_le_mul_of_nonneg_left (by linarith : a ≤ 2*p.G)
      hs.1.le).trans hw)
  obtain ⟨ψ,hψ⟩ := hψ
  have ht : t ∈ Set.Ioc (0:ℝ) 1 := ⟨mul_pos hk (rpow_pos_of_pos h₁ _),
    PowerMarginLink.margin_le_one hψ ⟨h₁,h₂⟩⟩
  exact compact hd ha ha' hs ht

end LongTails.Proofs.PowerMarginCutRate
