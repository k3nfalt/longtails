import LongTails.Proofs.PowerMarginRegime

open Real Finset MeasureTheory OracleTemplate
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginTuning

open PowerMarginJet PowerMarginMasked PowerMarginTube PowerMarginSchedule

variable {p : Params} {D L T a : ℝ} {n d l : ℕ}
set_option exponentiation.threshold 1024

namespace Regime

variable (H : Regime p n a D L T)
include H

lemma ratio : 2^280*C^2 ≤ a/p.ε := by
  have hc := zero_lt_one.trans_le Cpos
  have hl := zero_lt_one.trans_le H.log
  have ht := H.cost
  have he := H.eps
  have ha := H.pos
  have hh := H.hmin.le.trans H.hmax
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hh
  have hg : 2^700*C^4*L^29 ≤ (a/p.ε)^2*2^119 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hh]
  have hu : 2^700*C^4 ≤ 2^700*C^4*L^29 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ H.log)
  rw [←sq_le_sq₀ (by positivity) (by positivity)]
  ring_nf at hg hu ⊢
  linarith only [hg,hu,pow_nonneg hc.le 4]

lemma force : 2^80*C ≤ D := by
  have hc := zero_lt_one.trans_le Cpos
  have hd := H.ambient
  have hh := H.ratio.trans (H.scale.trans (H.base.trans H.bound))
  rw [←sq_le_sq₀ (by positivity) hd.le]
  ring_nf at hh ⊢
  linarith only [hh,sq_nonneg C]

lemma big : 2^80 ≤ D := (le_mul_of_one_le_right (by positivity) Cpos).trans H.force

lemma control : C ≤ D := (le_mul_of_one_le_left (zero_le_one.trans Cpos)
  (by norm_num : (1:ℝ) ≤ 2^80)).trans H.force

lemma fourth : T ≤ D^4 := by
  have hh : 2^119 ≤ D^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2^80) H.big 2]
  exact H.bound.trans ((mul_le_mul_of_nonneg_right hh (sq_nonneg D)).trans_eq (by ring))

lemma thin : D⁻¹^4 ≤ 2^40*p.ε/a := by
  have ha := H.pos
  have he := H.eps
  have hd := H.ambient
  have hh := H.scale.trans (H.base.trans H.fourth)
  rw [div_le_iff₀ he] at hh
  rw [inv_pow,inv_le_comm₀ (by positivity) (by positivity),inv_div,div_le_iff₀ (by positivity)]
  nlinarith only [hh,show 0 ≤ D^4*p.ε by positivity]

lemma narrow : 2^40*p.ε/a ≤ 1 := by
  have he := H.eps
  have ha := H.pos
  rw [div_le_iff₀ ha,one_mul,←le_div_iff₀ he]
  exact le_trans (by linarith only [show 1 ≤ C^2 from one_le_pow₀ Cpos] : 2^40 ≤ 2^280*C^2) H.ratio

lemma schedule : Window D L (p.d/2) n ⌈32*L⌉₊ := by
  have hd : 2 ≤ p.d := by exact_mod_cast (show (2:ℝ) ≤ p.d by
    linarith only [H.dim,H.big])
  refine ⟨H.big,?_,?_,H.hl,Nat.le_ceil _,?_,H.control,H.hn⟩
  · rw [H.dim]
    exact_mod_cast (show p.d ≤ 3*(p.d/2) by omega)
  · rw [H.dim]
    exact_mod_cast (show 2*(p.d/2) ≤ p.d by omega)
  · have := Nat.ceil_lt_add_one (show 0 ≤ 32*L by linarith only [H.log])
    linarith only [this,H.log]

end Regime

end LongTails.Proofs.PowerMarginTuning
