import LongTails.Algorithms.SeparableLogisticThreeSampleRate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticThreeSampleScale
open LongTails.Algorithms.SeparableLogisticThreeSampleRate

lemma cost {R γ ε : ℝ} (rp : 0<R) (gp : 0<γ) (ep : 0<ε) (eu : ε<Real.log 2)
    (hc : 33/4+1/10^6≤(R/γ)^2) (room : 1≤Real.log (1/ε)) (accurate : 2*Real.log ((R/γ)^2)+16≤Real.log (1/ε)) :
    let c := (R/γ)^2
    let L := Real.log (1/ε)
    let g := γ/(2*R)
    let m := ε/4
    1≤L ∧ ε=Real.exp (-L) ∧
      1+2*⌈800*logarithm g m/g^4⌉₊ ≤ ⌈2^20*c^2*L⌉₊ := by
  intro c L g m
  have cp : 0<c := by linarith only [hc]
  have c1 : 1≤c := by linarith only [hc]
  have gpos : 0<g := by dsimp only [g];positivity
  have norm : g^2*c=1/4 := by dsimp only [g,c];field_simp;ring
  have norm4 : g^4*c^2=1/16 := by nlinarith only [congrArg (fun u : ℝ => u^2) norm]
  have gu : g≤1 := by nlinarith only [norm,mul_le_mul_of_nonneg_left c1 (sq_nonneg g),sq_nonneg (g-1)]
  have Llarge : 1≤L := room
  have expL : ε=Real.exp (-L) := by
    dsimp only [L];rw [one_div,Real.log_inv,neg_neg,Real.exp_log ep]
  have eu1 : ε≤1 := by linarith only [eu,Real.log_two_lt_d9]
  have mpos : 0<m := by dsimp only [m];positivity
  have cmp : 1+2*(6/g^2)/(g*m) ≤ 769*c^2/ε := by
    dsimp only [m]
    apply (le_div_iff₀ ep).mpr
    have eq : (1+2*(6/g^2)/(g*(ε/4)))*ε = ε+48/g^3 := by field_simp;ring
    rw [eq]
    have res : 48/g^3=768*g*c^2 := by
      rw [div_eq_iff (by positivity)];nlinarith only [norm4]
    rw [res]
    nlinarith only [eu1,one_le_pow₀ c1 (n:=2),mul_le_mul_of_nonneg_right gu (sq_nonneg c)]
  have bound : logarithm g m≤2*L := by
    have a := Real.log_le_log (by positivity) cmp
    rw [Real.log_div (by positivity) ep.ne',Real.log_mul (by norm_num) (by positivity),Real.log_pow] at a
    have eq : L= -Real.log ε := by rw [show L=Real.log (1/ε) from rfl,one_div,Real.log_inv]
    change 1+Real.log (1+2*(6/g^2)/(g*m))≤2*L
    norm_num only [Nat.cast_ofNat] at a
    have lg := Real.log_le_log (by norm_num : (0:ℝ)<769) (by norm_num : (769:ℝ)≤2^10)
    rw [Real.log_pow] at lg
    norm_num only [Nat.cast_ofNat] at lg
    linarith only [eq,accurate,a,lg,Real.log_two_lt_d9]
  have kap : 800*logarithm g m/g^4 ≤ 25600*c^2*L := by
    rw [div_le_iff₀ (pow_pos gpos 4)]
    nlinarith only [bound,congrArg (fun u : ℝ => L*u) norm4]
  have lo : 0≤800*logarithm g m/g^4 := by
    have n : 0≤2*(6/g^2)/(g*m) := by positivity
    have l := Real.log_nonneg (by linarith only [n] : 1≤1+2*(6/g^2)/(g*m))
    dsimp only [logarithm];positivity
  have round := Nat.ceil_lt_add_one lo
  have big := Nat.le_ceil (2^20*c^2*L)
  refine ⟨Llarge,expL,?_⟩
  have h : (1:ℝ)+2*(⌈800*logarithm g m/g^4⌉₊:ℝ)≤(⌈2^20*c^2*L⌉₊:ℝ) := by
    have comp : 1≤c^2*L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1) (by linarith only [Llarge])
    have cost : ((⌈800*logarithm g m/g^4⌉₊:ℕ):ℝ)<25600*(c^2*L)+1 :=
      round.trans_le (by linarith only [kap])
    apply le_trans _ big
    linarith only [cost,comp]
  exact_mod_cast h

end LongTails.Proofs.SeparableLogisticThreeSampleScale
