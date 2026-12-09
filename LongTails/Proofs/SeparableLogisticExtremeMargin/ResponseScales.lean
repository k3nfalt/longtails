import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ResponseScales

lemma choose {h k b : ℝ} (hh : 2^100≤h) (hk : 0≤k) (hk' : 2*k+1≤h) (hb : 1/2^50≤b) :
    ∃ B m : ℕ,0<m ∧ 16*h^2 < (B:ℝ) ∧
      4*(8:ℝ)^2*(2*(2*(4*(2*k+1)/((1/h)^2*b/8)))*((B:ℝ)+1))*64 ≤ (m:ℝ) ∧
      1≤32*((m*(B+1):ℕ):ℝ) ∧ 32*((m*(B+1):ℕ):ℝ)≤h^11 := by
  let B := ⌈16*h^2⌉₊+1
  let m := ⌈h^8⌉₊+1
  have hp : 0<h := by linarith only [hh]
  have h1 : 1≤h := by linarith only [hh]
  have h2 : 1≤h^2 := one_le_pow₀ h1
  have h8 : 1≤h^8 := one_le_pow₀ h1
  have B1 := Nat.le_ceil (16*h^2)
  have B2 := Nat.ceil_lt_add_one (show 0≤(16:ℝ)*h^2 by positivity)
  have m1 := Nat.le_ceil (h^8)
  have m2 := Nat.ceil_lt_add_one (show 0≤h^8 by positivity)
  have B3 : (B:ℝ)+1≤32*h^2 := by unfold B;push_cast;linarith only [B2,h2]
  have m3 : (m:ℝ)≤3*h^8 := by unfold m;push_cast;linarith only [m2,h8]
  have m4 : h^8≤(m:ℝ) := by unfold m;push_cast;linarith only [m1]
  have pos : 0<b := by norm_num at hb;linarith
  have den : (1/h)^2*b/8>0 := by positivity
  refine ⟨B,m,by dsimp [m];omega,by dsimp [B];push_cast;linarith only [B1],?_,?_,?_⟩
  · have down : 1/b≤2^50 := (div_le_iff₀ pos).mpr (by norm_num at hb ⊢;linarith only [hb])
    have cap := mul_le_mul_of_nonneg_left B3 (show 0≤2*k+1 by linarith)
    have cap' := mul_le_mul_of_nonneg_right hk' (show 0≤32*h^2 by positivity)
    have bound : (2*k+1)*((B:ℝ)+1)≤32*h^3 := by nlinarith only [cap,cap']
    have drop := mul_le_mul bound down (by positivity : 0≤1/b) (by positivity : 0≤32*h^3)
    have c2 : (2:ℝ)^80≤h^3 := (by have H := mul_le_mul_of_nonneg_left h2 hp.le;nlinarith only [hh,H])
    have scaled := mul_le_mul_of_nonneg_right c2 (pow_nonneg hp.le 5)
    have scaled' := mul_le_mul_of_nonneg_left drop (show 0≤(2:ℝ)^21*h^2 by positivity)
    have eq : 4*(8:ℝ)^2*(2*(2*(4*(2*k+1)/((1/h)^2*b/8)))*((B:ℝ)+1))*64 =
        (2:ℝ)^21*h^2*(((2*k+1)*((B:ℝ)+1))*(1/b)) := by field_simp;ring
    rw [eq];nlinarith only [scaled',scaled,m4,pow_nonneg hp.le 5]
  · have hn : 1≤m*(B+1) := Nat.mul_pos (by dsimp [m];omega) (by omega)
    have hn' : (1:ℝ)≤((m*(B+1):ℕ):ℝ) := by exact_mod_cast hn
    linarith only [hn']
  · push_cast
    have H := mul_le_mul m3 B3 (show 0≤(B:ℝ)+1 by positivity) (by positivity : 0≤3*h^8)
    have HX := mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le 10)
    nlinarith only [H,HX,pow_nonneg hp.le 10]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ResponseScales
