import LongTails.Proofs.SeparableLogisticWindowDecay
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LongTails.Proofs.SeparableLogisticRepeatedWindows

open LongTails.Proofs.SeparableLogisticWindowDecay
open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

lemma width {g : ℝ} (hg : 0<g) (hg' : g≤1) :
    let u := g^(2/3:ℝ)/1024
    0<u ∧ u≤1 ∧ ∃ d : ℕ, 2≤d ∧ 2^23 ≤ g^2*(d:ℝ)^3 ∧ (1+u/32)^(2*d) ≤ 2 := by
  let u := g^(2/3:ℝ)/1024
  have hu : 0<u := div_pos (Real.rpow_pos_of_pos hg _) (by norm_num)
  have hu' : u ≤ 1/1024 := by
    apply div_le_div_of_nonneg_right (Real.rpow_le_one hg.le hg' (by norm_num)) (by norm_num)
  change 0<u ∧ u≤1 ∧ _
  let d := ⌊1/u⌋₊
  have hd := Nat.floor_le (a:=1/u) (by positivity)
  have hd' := Nat.lt_floor_add_one (1/u)
  change (d:ℝ) ≤ 1/u at hd
  change 1/u < (d:ℝ)+1 at hd'
  have ht := (lt_div_iff₀ hu).2 (by linarith only [hu'] : (2:ℝ)*u<1)
  have h₂ : 2≤d := by exact_mod_cast (show (2:ℝ) ≤ d by
    by_contra! hh
    have hh' : d<2 := by exact_mod_cast hh
    have h1 : (d:ℝ)≤1 := by exact_mod_cast (show d≤1 by omega)
    linarith only [hd',ht,h1])
  have hdu := (le_div_iff₀ hu).mp hd
  have hdu' := (div_lt_iff₀ hu).mp hd'
  have hcube : (g^(2/3:ℝ))^3=g^2 := by
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hg.le]; norm_num
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2)
    (show 1/2 ≤ (d:ℝ)*u by nlinarith only [hdu',hu']) 3
  have hscale : 2^23 ≤ g^2*(d:ℝ)^3 := by
    dsimp only [u] at hpow
    simp only [mul_pow,div_pow,hcube] at hpow
    nlinarith only [hpow]
  refine ⟨hu,by linarith only [hu'],d,h₂,hscale,?_⟩
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0<1+u/32)
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0≤(d:ℝ))
  nlinarith only [h,hdu,Real.log_two_gt_d9]

lemma iterate (F : ℝ → ℝ) {K b : ℝ} (hK : 0≤K) (hb : 0<b) {d : ℕ}
    (h : ∀ z,0<z → z≤b → 2^d*K ≤ z → F (z/(2^d)^2) ≤ F z/2)
    (j : ℕ) (hscale : 2^(2*d*j)*K ≤ b) :
    (2:ℝ)^j*F (b/2^(2*d*j)) ≤ F b := by
  induction j with
  | zero => simp
  | succ j ih =>
    let s := (2:ℝ)^(2*d*j)
    let r := (2:ℝ)^d
    have hs : 0<s := by positivity
    have hr : 1≤r := one_le_pow₀ (by norm_num)
    have he : (2:ℝ)^(2*d*(j+1))=s*r^2 := by
      rw [Nat.mul_succ,pow_add]
      change s*(2:ℝ)^(2*d)=s*r^2
      rw [Nat.mul_comm 2 d,pow_mul]
    rw [he] at hscale ⊢
    have h₁ : K*s ≤ b := by
      have hpow := one_le_pow₀ hr (n:=2)
      nlinarith only [hscale,mul_le_mul_of_nonneg_right hpow (mul_nonneg hs.le hK)]
    have h₂ : r*K ≤ b/s := by
      rw [le_div_iff₀ hs]
      have hpow : r≤r^2 := by nlinarith only [sq_nonneg (r-1),hr]
      nlinarith only [hscale,mul_le_mul_of_nonneg_right hpow (mul_nonneg hs.le hK)]
    have hstep := h (b/s) (div_pos hb hs) (div_le_self hb.le (one_le_pow₀ (by norm_num))) h₂
    rw [div_div] at hstep
    have hpre := ih (by change s*K≤_; linarith only [h₁])
    rw [pow_succ]
    nlinarith only [hpre,mul_le_mul_of_nonneg_left hstep (by positivity : 0≤(2:ℝ)^j)]

lemma count {a : ℕ → ℝ} {K b m u : ℝ} (hb : 0<b) (hK : 0≤K) (hu : 0<u)
    {d k T : ℕ} (hd : 0<d) (hpow : (1+u/32)^(2*d)≤2)
    (hscale : (2:ℝ)^k*K≤b) (hm : (2:ℝ)^k*m≤b) (hm' : 0≤m) (ha : ∀ t<T,m≤a t)
    (h : ∀ z,0<z → z≤b → 2^d*K ≤ z → capped a (z/(2^d)^2) T ≤ capped a z T/2) :
    (T:ℝ)*(1+u/32)^k*m ≤ 2*(b+accum a T) := by
  let j := k/(2*d)
  let r := 1+u/32
  have hr : 1≤r := by dsimp [r]; linarith
  have hmj : 2*d*j ≤ k := Nat.mul_div_le _ _
  have ht : k ≤ (2*d)*(j+1) := by
    have hh := Nat.mod_add_div k (2*d)
    have hh' := Nat.mod_lt k (by omega : 0<2*d)
    dsimp only [j]; rw [Nat.mul_succ]; omega
  have hs := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hmj
  have hlimit : m ≤ b/2^(2*d*j) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right hs hm').trans hm
  have hp := iterate (fun z => capped a z T) hK hb h j ((mul_le_mul_of_nonneg_right hs hK).trans hscale)
  have hlow : (T:ℝ)*m ≤ capped a (b/2^(2*d*j)) T := by
    have h' := Finset.sum_le_sum (s:=Finset.range T) fun t ht =>
      le_min (ha t (Finset.mem_range.mp ht)) hlimit
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h'
    apply h'.trans
    exact le_add_of_nonneg_left (by positivity)
  have hrate := pow_le_pow_right₀ hr ht
  rw [pow_mul] at hrate
  have hrpow := hrate.trans (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hr) _) hpow (j+1))
  rw [pow_succ] at hrpow
  have htop : capped a b T ≤ b+accum a T := by
    apply add_le_add le_rfl
    exact Finset.sum_le_sum fun t _ => min_le_left (a t) b
  have h1 := mul_le_mul_of_nonneg_left hlow (by positivity : 0≤(2:ℝ)^j)
  have h2 := mul_le_mul_of_nonneg_right hrpow (by positivity : 0≤(T:ℝ)*m)
  change (T:ℝ)*r^k*m ≤ _
  nlinarith only [h2,h1,hp,htop]

end LongTails.Proofs.SeparableLogisticRepeatedWindows
