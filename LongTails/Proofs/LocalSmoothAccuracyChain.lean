import LongTails.Proofs.LocalOracleHardFamily
import LongTails.Proofs.MollifiedSmoothParameters

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set OracleTemplate

namespace LongTails.Proofs.LocalSmoothAccuracyChain

open Setups
open GeneralizedSmoothConvexFull (Params)
open LocalGeneralizedSmoothConvex (Space Reply)
open SmoothConvexFiniteSimulation SmoothConvexFiniteWall
open FiniteSumNondualLowerComponents SmoothConvexMollification
open MollifiedSmoothParameters MollifiedSmoothHardFamily CompactMollification
open LocalOraclePrefix LocalOracleHardFamily

noncomputable def raw {d k : ℕ} (L r δ a : ℝ) (π : Fin (k+1) ↪ Fin d) (t : ℕ) (x : Space d) : ℝ :=
  (L/512) * if 3*r ≤ ‖x‖ then wall r x else localized r (partialObjective δ a π t) x

lemma raw_eq {d k : ℕ} (L r δ a : ℝ) (hr : 0 < r) (hδ : 0 ≤ δ) (π : Fin (k+1) ↪ Fin d)
    (ha : ((k : ℝ)+1)*a^2 ≤ r^2) (t : ℕ) (x : Space d)
    (hx : ‖x‖ < 3*r → ∀ j : Fin (k+1), t ≤ j.val → |x (π j)| ≤ δ/4) :
    raw L r δ a π t x = objective L r δ a π x := by
  unfold raw objective
  congr 1
  split_ifs with h
  · exact (localized_outside r hr _ (fun w => w) (chain_upper_radius r δ a hδ π ha) x h).1.symm
  · unfold localized
    rw [partialObjective_eq δ a π t x]
    intro j hj
    have h₁ := hx (lt_of_not_ge h) j.castSucc (by simp at hj ⊢; omega)
    have h₂ := hx (lt_of_not_ge h) j.succ (by omega)
    linarith [abs_sub (x (π j.castSucc)) (x (π j.succ))]

lemma hidden {d k : ℕ} (φ : ContDiffBump (0 : Space d)) (L r δ a : ℝ) (hr : 0 < r)
    (hδ : 0 ≤ δ) (hρ : φ.rOut ≤ δ/16) (hρr : φ.rOut ≤ r) (π : Fin (k+1) ↪ Fin d)
    (ha : ((k : ℝ)+1)*a^2 ≤ r^2) (t : ℕ) (x : Space d)
    (hx : ‖x‖ < 4*r → ∀ j : Fin (k+1), t ≤ j.val → |x (π j)| ≤ δ/8) :
    average φ (raw L r δ a π t) x = value φ L r δ a π x := by
  apply integral_congr_ae
  apply ae_of_all
  intro u
  apply raw_eq L r δ a hr hδ π ha t
  intro hy j hj
  have hn := noise_norm φ u
  have hh := norm_sub_le (x-noise φ u) (-noise φ u)
  simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hh
  have hxx : ‖x‖ < 4*r := by linarith
  have hc : |noise φ u (π j)| ≤ φ.rOut :=
    by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (noise φ u) (π j)).trans hn
  change |x (π j) - noise φ u (π j)| ≤ δ/4
  linarith [abs_sub (x (π j)) (noise φ u (π j)), hx hxx j hj]

lemma failure (p : Params) (hp : LocalGeneralizedSmoothConvex.spec.valid p) (N : ℕ)
    (hlarge : 8192 ≤ Real.sqrt (p.L0*p.R^2/p.ε))
    (hN : N ≤ ⌊Real.sqrt (p.L0*p.R^2/p.ε)/16384⌋₊)
    (A : Algorithm (Space p.d) (Reply p.d) (Space p.d)) : Failure p N A := by
  classical
  have hp' := valid_reduced p hp
  obtain ⟨h0,h1,hR,hε,hupper,hdim⟩ := valid_old p hp
  let m := N + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmcast : (m : ℝ) = (N : ℝ) + 1 := by simp [m]
  let r := p.R / 4
  let a := amplitude p.R m
  let δ := deadWidth p.R m
  let φ := kernel p.d p.R hR m hm
  have hr : 0 < r := by dsimp [r]; positivity
  have ha0 : 0 < a := amplitude_pos p.R hR m hm
  have hδ : 0 < δ := deadWidth_pos p.R hR m hm
  have hρ : φ.rOut ≤ δ / 16 := (radius_bounds p.R hR m hm).1
  have hρr : φ.rOut ≤ r / 128 := (radius_bounds p.R hR m hm).2
  have ha : ((N : ℝ) + 1) * a ^ 2 = r ^ 2 := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using amplitude_square p.R m hm
  have hscale : ((N : ℝ) + 1) * δ ≤ a / 8 := by
    have hh := width_identity p.R m hm
    simpa only [m, Nat.cast_add, Nat.cast_one] using hh.le
  let f := fun π : Fin (N + 1) ↪ Fin p.d => value φ p.L0 r δ a π
  let g := fun π : Fin (N + 1) ↪ Fin p.d => grad φ p.L0 r δ a π
  have hmin (π : Fin (N + 1) ↪ Fin p.d) :
      ∃ z, ‖z‖ ≤ 4 * r ∧ IsMinOn (f π) univ z ∧ f π z ≤ p.L0 / 2 * φ.rOut ^ 2 :=
    value_minimum φ p.L0 r δ a h0.le hr hδ.le hρr π ha.le
  let z := fun π : Fin (N + 1) ↪ Fin p.d => (hmin π).choose
  have hz (π : Fin (N + 1) ↪ Fin p.d) := (hmin π).choose_spec
  let loss := fun π x => f π x - f π (z π)
  let gap := p.L0 * a ^ 2 / (16384 * (m : ℝ))
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hminGap (π : Fin (N + 1) ↪ Fin p.d) : f π (z π) ≤ gap := by
    apply (hz π).2.2.trans
    have hh := mul_le_mul_of_nonneg_left (radius_gap p.R m hm) h0.le
    dsimp [gap, φ, kernel, a]
    convert hh using 1 <;> ring
  have hnear (π : Fin (N + 1) ↪ Fin p.d) (x : EuclideanSpace ℝ (Fin p.d))
      (hx : |x (π (Fin.last N))| ≤ δ / 8) : gap ≤ loss π x := by
    have hh := value_near φ p.L0 r δ a h0.le hr hδ.le ha0.le hρ π hscale x hx
    rw [← hmcast] at hh
    change p.L0 * a ^ 2 / (8192 * (m : ℝ)) ≤ f π x at hh
    have he : p.L0 * a ^ 2 / (8192 * (m : ℝ)) = 2 * gap := by dsimp [gap]; ring
    rw [he] at hh
    dsimp [loss]
    linarith [hminGap π]
  have hfar (π : Fin (N + 1) ↪ Fin p.d) (x : EuclideanSpace ℝ (Fin p.d))
      (hx : p.R ≤ ‖x‖) : gap ≤ loss π x := by
    have hx' : 4 * r ≤ ‖x‖ := by dsimp [r]; linarith
    have hh := value_far φ p.L0 r δ a h0.le hr hδ.le (by linarith) π x hx'
    have hsmall : gap ≤ p.L0 * r ^ 2 / 16384 := by
      apply (div_le_iff₀ (by positivity : 0 < 16384 * (m : ℝ))).mpr
      have ha' : a ^ 2 ≤ r ^ 2 := by
        rw [← hmcast] at ha
        nlinarith [sq_nonneg a]
      have hh := mul_le_mul_of_nonneg_left ha' h0.le
      have hmore := mul_nonneg (show 0 ≤ p.L0 * r ^ 2 by positivity) (sub_nonneg.mpr hm1)
      nlinarith only [hh, hmore]
    change p.L0 * r ^ 2 / 64 ≤ f π x at hh
    dsimp [loss]
    have hpr : 0 ≤ p.L0 * r ^ 2 := by positivity
    linarith [hminGap π]
  let θ := δ / 8
  have hr' : p.R = 4*r := by dsimp [r]; ring
  have hlen := floor_length p.L0 p.R p.ε hlarge N hN
  have hdim' : (⌈17592186044416*(1+p.L1*p.R+Real.sqrt (p.L0*p.R^2/p.ε))^5⌉₊ : ℝ) ≤ p.d / 16 := by
    have hh := hp'.2.2.2.2.2
    have he : (↑((reduced p).d) : ℝ) ≤ p.d / 16 := Nat.cast_div_le ..
    exact (by exact_mod_cast hh : (⌈17592186044416*(1+p.L1*p.R+Real.sqrt (p.L0*p.R^2/p.ε))^5⌉₊ : ℝ) ≤ (reduced p).d).trans he
  have hDs : (m : ℝ) + 2*(m:ℝ)^2*(p.R^2/θ^2) ≤ p.d / 16 := by
    have hratio := hiding_ratio p.R hR m hm
    have hd := hiding_dimension m hm
    have hmle : (m : ℝ) ≤ 1 + p.L1 * p.R + Real.sqrt (p.L0 * p.R ^ 2 / p.ε) := by
      have hq := mul_nonneg h1 hR.le
      have hs := Real.sqrt_nonneg (p.L0 * p.R ^ 2 / p.ε)
      change (m : ℝ) ≤ _ at hlen
      linarith
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hmle 5
    have hceil := Nat.le_ceil (17592186044416 * (1 + p.L1 * p.R + Real.sqrt (p.L0 * p.R ^ 2 / p.ε)) ^ 5)
    change p.R^2/θ^2 = _ at hratio
    rw [hratio]
    nlinarith only [hd, hpow, hceil, hdim', pow_nonneg (by linarith [Real.sqrt_nonneg (p.L0*p.R^2/p.ε),mul_nonneg h1 hR.le] : 0 ≤ 1+p.L1*p.R+Real.sqrt (p.L0*p.R^2/p.ε)) 5]
  apply family p N A p.R θ gap hR (by dsimp [θ]; positivity) hε
    (accuracy_gap p.L0 p.R p.ε h0 hR hε m hm hlen) hDs f
    (fun π t => average φ (raw p.L0 r δ a π t)) z (fun π => (hz π).2.1)
  · intro π
    let O := SmoothConvexFiniteLowerBound.oracle p.x0 (g π)
    have hg := value_gradient φ p.L0 r δ a h0.le hr hδ.le π ha.le
    have hl := SmoothConvexFiniteWall.field_lipschitz p.L0 r δ a h0.le hr hδ.le π ha.le
    have hgl := SmoothConvexMollification.average_field_lipschitz φ _ p.L0 hl
    have hgd := SmoothConvexMollification.average_field_differentiable φ _ p.L0 hl
    have hadm : GeneralizedSmoothConvexFull.spec.admissible p (fun x : EuclideanSpace ℝ (Fin p.d) => f π (x - p.x0)) O := by
      refine ⟨SmoothConvexFiniteLowerBound.convex_translate p.x0 _
        (average_convex φ _ (continuous_iff_continuousAt.mpr
          (fun x => (SmoothConvexFiniteWall.objective_gradient p.L0 r δ a hr hδ.le π x).continuousAt))
          (SmoothConvexFiniteWall.objective_convex p.L0 r δ a h0.le hr hδ.le π)), ?_, ?_, ?_,
        p.x0 + z π, ?_, ?_⟩
      · intro history seed x
        exact SmoothConvexFiniteLowerBound.gradient_translate p.x0 _ _ hg x
      · intro history seed
        exact hgd.comp (differentiable_id.sub_const p.x0)
      · intro history seed x
        have hf := hgd.comp (differentiable_id.sub_const p.x0)
        have hb := GeneralizedSmoothMollification.derivative_bound_of_quadratic_increment
          (fun x => g π (x - p.x0)) x _ p.L0 0 (hf x).hasFDerivAt h0.le (by norm_num)
          (fun y => by simpa only [g, grad, zero_mul, add_zero, sub_sub_sub_cancel_right] using hgl (y - p.x0) (x - p.x0))
        exact hb.trans (le_add_of_nonneg_right (mul_nonneg h1 (norm_nonneg _)))
      · intro x _
        change f π (p.x0 + z π - p.x0) ≤ f π (x - p.x0)
        rw [add_sub_cancel_left]
        exact (hz π).2.1 (mem_univ (x - p.x0))
      · have hh := (hz π).1
        simpa only [z, sub_add_cancel_left, norm_neg, r, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hh
    exact admissible p (valid_old p hp) _ _ hadm
  · intro π ρ t h
    congr 1
    funext x
    unfold raw localized
    rw [partialObjective_prefix δ a π ρ t x h]
  · intro π t x _ hx
    exact hidden φ p.L0 r δ a hr hδ.le hρ (by linarith) π ha.le t x (hr' ▸ hx)
  · exact hnear
  · exact hfar

end LongTails.Proofs.LocalSmoothAccuracyChain
