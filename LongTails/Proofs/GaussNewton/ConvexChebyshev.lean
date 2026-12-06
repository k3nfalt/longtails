import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

namespace GaussNewton.Chebyshev
open Polynomial Polynomial.Chebyshev Real Finset

theorem reproduces (k : ℕ) (c : ℝ) (p : ℝ[X]) (hp : p.degree ≤ k) :
    p.eval c = ∑ i ∈ range (k+1),
      (Lagrange.basis (range (k+1)) (node k) i).eval c * p.eval (node k i) := by
  have hd : p.degree < ((range (k+1)).card : ℕ) := by
    rw [card_range]
    exact hp.trans_lt (by exact_mod_cast Nat.lt_succ_self k)
  conv_lhs => rw [Lagrange.eq_interpolate (strictAntiOn_node k).injOn hd]
  simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm]

theorem basis_sign {k i : ℕ} (hi : i ≤ k) {c : ℝ} (hc : 1 < c) :
    0 < (-1:ℝ)^i * (Lagrange.basis (range (k+1)) (node k) i).eval c := by
  let s := (range (k+1)).erase i
  have hp : 0 < ∏ j ∈ s, (c-node k j) := prod_pos fun j _ ↦
    sub_pos.mpr ((node_mem_Icc (n := k) (i := j)).2.trans_lt hc)
  have hd := zero_lt_prod_node_sub_node hi
  change 0 < (-1:ℝ)^i * ∏ j ∈ s, (node k i-node k j) at hd
  have hrepr : (Lagrange.basis (range (k+1)) (node k) i).eval c =
      (∏ j ∈ s, (c-node k j))/(∏ j ∈ s, (node k i-node k j)) := by
    simp [Lagrange.basis, Lagrange.basisDivisor, s, div_eq_mul_inv, Polynomial.eval_prod, prod_mul_distrib, mul_comm, prod_inv_distrib]
  rw [hrepr]
  have he : (-1:ℝ)^i * ((∏ j ∈ s, (c-node k j))/(∏ j ∈ s, (node k i-node k j))) =
      (∏ j ∈ s, (c-node k j))/((-1:ℝ)^i * ∏ j ∈ s, (node k i-node k j)) := by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, ← inv_pow]
  rw [he]
  exact div_pos hp hd

noncomputable def w (k i : ℕ) (c : ℝ) :=
  |(Lagrange.basis (range (k+1)) (node k) i).eval c|

theorem alternating_weight {k i : ℕ} (hi : i ≤ k) {c : ℝ} (hc : 1 < c) :
    w k i c * (-1:ℝ)^i = (Lagrange.basis (range (k+1)) (node k) i).eval c := by
  have hs := basis_sign hi hc
  have ha := abs_of_pos hs
  rw [abs_mul, abs_neg_one_pow, one_mul] at ha
  unfold w
  rw [ha]
  have h : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
  linear_combination ((Lagrange.basis (range (k+1)) (node k) i).eval c) * h

theorem weight_total (k : ℕ) {c : ℝ} (hc : 1 < c) :
    ∑ i ∈ range (k+1), w k i c = (T ℝ k).eval c := by
  rw [reproduces k c (T ℝ k) (by simp)]
  apply sum_congr rfl
  intro i hi
  have h := mem_range_succ_iff.mp hi
  rw [eval_T_real_node (mem_Iic.mpr h), ← alternating_weight h hc]
  have hs : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
  rw [mul_assoc,hs,mul_one]

theorem weighted_minimum (k : ℕ) {c : ℝ} (hc : 1 < c) (p : ℝ[X]) (hp : p.degree ≤ k)
    (hnorm : p.eval c = 1) :
    (∑ i ∈ range (k+1), w k i c) / ((T ℝ k).eval c)^2 ≤
      ∑ i ∈ range (k+1), w k i c * (p.eval (node k i))^2 := by
  let τ := (T ℝ k).eval c
  have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one (one_le_eval_T_real _ hc.le)
  have hzero := reproduces k c p hp
  rw [hnorm] at hzero
  have hn := weight_total k hc
  change ∑ i ∈ range (k+1), w k i c = τ at hn
  let v i := p.eval (node k i)
  have hcross : ∑ i ∈ range (k+1), w k i c * (-1:ℝ)^i * v i = 1 := by
    refine Eq.trans ?_ hzero.symm
    exact sum_congr rfl fun i hi ↦ by rw [alternating_weight (mem_range_succ_iff.mp hi) hc]
  have hnon : 0 ≤ ∑ i ∈ range (k+1), w k i c * (τ*v i - (-1:ℝ)^i)^2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have he : ∑ i ∈ range (k+1), w k i c * (τ*v i - (-1:ℝ)^i)^2 =
      τ^2 * (∑ i ∈ range (k+1), w k i c * (v i)^2) -
      2*τ*(∑ i ∈ range (k+1), w k i c * (-1:ℝ)^i * v i) +
      ∑ i ∈ range (k+1), w k i c := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hpow : ((-1:ℝ)^i)^2 = 1 := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
    linear_combination (w k i c) * hpow
  rw [he,hcross,hn] at hnon
  change (∑ i ∈ range (k+1), w k i c)/τ^2 ≤ ∑ i ∈ range (k+1), w k i c*(v i)^2
  rw [hn, div_le_iff₀ (by positivity)]
  linarith

theorem chebyshev_attains (k : ℕ) {c : ℝ} :
    ∑ i ∈ range (k+1), w k i c * (((T ℝ k).eval (node k i))/((T ℝ k).eval c))^2 =
      (∑ i ∈ range (k+1), w k i c)/((T ℝ k).eval c)^2 := by
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  rw [eval_T_real_node (mem_Iic.mpr (mem_range_succ_iff.mp hi)), div_pow,
    ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num [div_eq_mul_inv]

private theorem one_add_half_sq_le_cosh {x : ℝ} (hx : 0 ≤ x) : 1+x^2/2 ≤ cosh x := by
  have hh : 0 ≤ x/2 := by positivity
  have h := pow_le_pow_left₀ hh (self_le_sinh_iff.mpr hh) 2
  have hx' : x = 2*(x/2) := by ring
  nth_rw 2 [hx']
  rw [cosh_two_mul, cosh_sq]
  nlinarith

theorem chebyshev_five_thirds {k : ℕ} {κ : ℝ} (hk : 1 ≤ k) (hκ : 4 ≤ κ)
    (hr : (k:ℝ) ≤ sqrt κ/2) : (T ℝ k).eval ((κ+1)/(κ-1)) ≤ 5/3 := by
  have hden : 0 < κ-1 := by linarith
  have harg : 1 ≤ (κ+1)/(κ-1) := by rw [le_div_iff₀ hden]; linarith
  by_cases hk1 : k = 1
  · subst k
    simp
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hkp : 0 < (k:ℝ) := by linarith
  have hkq : 4*(k:ℝ)^2 ≤ κ := by
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 2*(k:ℝ) by positivity)
      (by linarith : 2*(k:ℝ) ≤ sqrt κ) 2, sq_sqrt (show 0 ≤ κ by linarith)]
  have hlog : 16/15 ≤ (log 3)^2 := by
    nlinarith [log_three_gt_d9, sq_nonneg (log 3-1)]
  have hq : 15/4*(k:ℝ)^2 ≤ κ-1 := by
    nlinarith [sq_nonneg ((k:ℝ)-2)]
  have hprod : 4*(k:ℝ)^2 ≤ (κ-1)*(log 3)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hlog hden.le,hq]
  have hc : (κ+1)/(κ-1) ≤ cosh (log 3/k) := by
    apply le_trans _ (one_add_half_sq_le_cosh (by positivity))
    rw [div_pow]
    field_simp
    linarith only [hprod]
  let θ := arcosh ((κ+1)/(κ-1))
  have he : cosh θ = (κ+1)/(κ-1) := cosh_arcosh harg
  rw [←he] at hc ⊢
  have hθ : 0 ≤ θ := arcosh_nonneg harg
  have hlogpos : 0 ≤ log 3/(k:ℝ) := by positivity
  rw [cosh_le_cosh, abs_of_nonneg hθ, abs_of_nonneg hlogpos, le_div_iff₀ hkp] at hc
  rw [T_real_cosh]
  push_cast
  have h3 : cosh (log 3) = 5/3 := by rw [cosh_eq, exp_neg, exp_log (by norm_num)]; norm_num
  rw [←h3, cosh_le_cosh, abs_of_nonneg (mul_nonneg hkp.le hθ),
    abs_of_nonneg (log_nonneg (by norm_num))]
  linarith

noncomputable def eigenvalue (k i : ℕ) (c d : ℝ) := d*(c-node k i)

noncomputable def spectralWeight (k i : ℕ) (c d : ℝ) : ℝ :=
  1/(eigenvalue k i c d * ∏ j ∈ (range (k+1)).erase i, |eigenvalue k i c d-eigenvalue k j c d|)

theorem weight_affine {k i : ℕ} (hi : i ∈ range (k+1)) {c d : ℝ} (hc : 1 < c) (hd : 0 < d) :
    w k i c = (∏ j ∈ range (k+1), eigenvalue k j c d) * spectralWeight k i c d := by
  let ev := fun j ↦ eigenvalue k j c d
  have hp (j : ℕ) : 0 < ev j := mul_pos hd (sub_pos.mpr (node_mem_Icc.2.trans_lt hc))
  have hpart (j : ℕ) :
      |(c-node k j)/(node k i-node k j)| = ev j/|ev i-ev j| := by
    have he : ev i - ev j = d*(node k j-node k i) := by dsimp [ev,eigenvalue]; ring
    rw [he, abs_mul, abs_div, abs_of_pos hd, abs_sub_comm (node k j) (node k i),
      abs_of_pos (sub_pos.mpr (node_mem_Icc.2.trans_lt hc))]
    change _ = d*(c-node k j)/(d*_)
    rw [mul_div_mul_left _ _ hd.ne']
  have hrepr : w k i c = ∏ j ∈ (range (k+1)).erase i, |(c-node k j)/(node k i-node k j)| := by
    simp [w, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, abs_prod,
      div_eq_mul_inv, mul_comm]
  rw [hrepr]
  simp_rw [hpart]
  rw [prod_div_distrib, spectralWeight, ←mul_prod_erase _ _ hi]
  change _ = (ev i * _) * (1/(ev i * _))
  rw [one_div, mul_inv_rev]
  field_simp
  exact (mul_div_mul_left _ _ (hp i).ne').symm

theorem spectral_minimum {k : ℕ} {c d : ℝ} (hc : 1 < c) (hd : 0 < d) (p : ℝ[X])
    (hp : p.natDegree ≤ k) (hnorm : p.eval 0 = 1) :
    (∑ i ∈ range (k+1), spectralWeight k i c d)/((T ℝ k).eval c)^2 ≤
      ∑ i ∈ range (k+1), spectralWeight k i c d * (p.eval (eigenvalue k i c d))^2 := by
  let g : ℝ[X] := C d * (C c-X)
  have hg : g.natDegree ≤ 1 := by
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_sub_le_of_le (by simp : (C c).natDegree ≤ 1) (by simp : (X : ℝ[X]).natDegree ≤ 1)
  have hdeg : (p.comp g).degree ≤ k := by
    apply degree_le_natDegree.trans
    exact_mod_cast natDegree_comp_le.trans (show p.natDegree * g.natDegree ≤ k by
      calc
        _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ hg
        _ ≤ k := by simpa using hp)
  have hc' : (p.comp g).eval c = 1 := by simp [g,eval_comp,hnorm]
  have hh := weighted_minimum k hc (p.comp g) hdeg hc'
  let K := ∏ j ∈ range (k+1), eigenvalue k j c d
  have hK : 0 < K := prod_pos fun j _ ↦ mul_pos hd (sub_pos.mpr (node_mem_Icc.2.trans_lt hc))
  have hs : (∑ i ∈ range (k+1), w k i c) =
      K*∑ i ∈ range (k+1), spectralWeight k i c d := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi ↦ weight_affine hi hc hd
  have hs' : (∑ i ∈ range (k+1), w k i c * ((p.comp g).eval (node k i))^2) =
      K*∑ i ∈ range (k+1), spectralWeight k i c d * (p.eval (eigenvalue k i c d))^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [weight_affine hi hc hd, mul_assoc]
    simp [g, eval_comp,K,eigenvalue]
  rw [hs,hs',mul_div_assoc] at hh
  exact le_of_mul_le_mul_left hh hK

private theorem complementary_node {k j i : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    (T ℝ (k-j:ℕ)).eval (node k i) = (-1:ℝ)^i*(T ℝ j).eval (node k i) := by
  rw [node,T_real_cos,T_real_cos]
  push_cast [hj]
  have he : ((k:ℝ)-j)*((i:ℝ)*π/k) = (i:ℝ)*π-j*((i:ℝ)*π/k) := by field_simp
  rw [he, cos_sub, cos_nat_mul_pi, sin_nat_mul_pi,zero_mul,add_zero]

theorem all_degrees_minimum {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) {c : ℝ} (hc : 1 < c)
    (p : ℝ[X]) (hp : p.natDegree ≤ j) (hnorm : p.eval c = 1) :
    ∑ i ∈ range (k+1), w k i c * (((T ℝ j).eval (node k i))/((T ℝ j).eval c))^2 ≤
      ∑ i ∈ range (k+1), w k i c * (p.eval (node k i))^2 := by
  let τ := (T ℝ j).eval c
  have hτ : 0 < τ := zero_lt_one.trans_le (one_le_eval_T_real _ hc.le)
  let Cj := C τ⁻¹ * T ℝ j
  let g := p-Cj
  have hg : g.eval c = 0 := by
    simp only [g,Cj,eval_sub,eval_mul,eval_C,hnorm]
    change 1-τ⁻¹*τ = 0
    simp [hτ.ne']
  have hdeg : (g*T ℝ (k-j:ℕ)).degree ≤ k := by
    apply degree_le_natDegree.trans
    have hC : Cj.natDegree ≤ j := (natDegree_C_mul_le _ _).trans (by simp)
    have hgd : g.natDegree ≤ j := (natDegree_sub_le _ _).trans (max_le hp hC)
    exact_mod_cast natDegree_mul_le.trans (show g.natDegree + (T ℝ (k-j:ℕ)).natDegree ≤ k by
      simp; omega)
  have hrep := reproduces k c _ hdeg
  simp only [eval_mul,hg,zero_mul] at hrep
  have horth : ∑ i ∈ range (k+1), w k i c * (T ℝ j).eval (node k i) * g.eval (node k i) = 0 := by
    refine Eq.trans ?_ hrep.symm
    apply sum_congr rfl
    intro i hi
    rw [complementary_node hk hj,← alternating_weight (mem_range_succ_iff.mp hi) hc]
    have he : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
    linear_combination -(w k i c * (T ℝ j).eval (node k i) * g.eval (node k i)) * he
  have horth' : ∑ i ∈ range (k+1), w k i c * Cj.eval (node k i) * g.eval (node k i) = 0 := by
    have hh := congrArg (fun z : ℝ ↦ τ⁻¹*z) horth
    simp only [mul_zero,mul_sum] at hh
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro i _
    simp [Cj]; ring
  have hsq : 0 ≤ ∑ i ∈ range (k+1), w k i c * (g.eval (node k i))^2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have he : ∑ i ∈ range (k+1), w k i c * (p.eval (node k i))^2 =
      (∑ i ∈ range (k+1), w k i c * (Cj.eval (node k i))^2) +
      2*(∑ i ∈ range (k+1), w k i c * Cj.eval (node k i)*g.eval (node k i)) +
      ∑ i ∈ range (k+1), w k i c * (g.eval (node k i))^2 := by
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [g]; ring
  rw [he,horth',mul_zero,add_zero]
  simpa [Cj,τ,div_eq_mul_inv,mul_comm] using le_add_of_nonneg_right (a :=
    ∑ i ∈ range (k+1), w k i c * (Cj.eval (node k i))^2) hsq

theorem artanh_ratio_increasing : StrictMonoOn (fun x : ℝ ↦ artanh x / x) (Set.Ioo 0 1) := by
  let g := fun t : ℝ ↦ (log (1+t)-log (1-t))*(1/2)
  have hg (t : ℝ) (ht : t ∈ Set.Ico 0 1) : g t = artanh t := by
    rw [artanh_eq_half_log (show t ∈ Set.Icc (-1) 1 from ⟨by linarith [ht.1],ht.2.le⟩),
      log_div (by linarith [ht.1]) (by linarith [ht.2])]
    dsimp [g]
    ring
  have hder (t : ℝ) (ht : t ∈ Set.Ico 0 1) : HasDerivAt g (1/(1-t^2)) t := by
    have hpos : 0 < 1+t := by linarith [ht.1]
    have hneg : 0 < 1-t := by linarith [ht.2]
    have hsq : 0 < 1-t^2 := by nlinarith [mul_pos hpos hneg]
    have hl := ((hasDerivAt_id t).const_add 1).log hpos.ne'
    have hr := ((hasDerivAt_id t).const_sub 1).log hneg.ne'
    convert (hl.sub hr).mul_const (1/2:ℝ) using 1
    · rfl
    · simp only [id_eq]
      field_simp
      ring
  have cv : StrictConvexOn ℝ (Set.Ico 0 1) g := by
    apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ico _ _)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
    intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    rw [(hder x hx').deriv,(hder y hy').deriv]
    apply one_div_lt_one_div_of_lt
    · nlinarith [mul_pos (show 0 < 1+y by linarith [hy'.1]) (sub_pos.mpr hy'.2)]
    · nlinarith [sq_lt_sq' (by linarith [hx'.1]) hxy]
  intro x hx y hy hxy
  have hh := cv.secant_strict_mono (a := 0) (by simp) ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩
    hx.1.ne' hy.1.ne' hxy
  simpa [hg x ⟨hx.1.le,hx.2⟩,hg y ⟨hy.1.le,hy.2⟩,hg 0 (by simp)] using hh

end GaussNewton.Chebyshev
