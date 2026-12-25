import LongTails.Proofs.SeparableLogisticComparator
import LongTails.Proofs.SeparableLogisticFiring
import Mathlib.Analysis.Complex.ExponentialBounds

open Real

namespace LongTails.Proofs.SeparableLogisticModerate

lemma exp_chord {q Δ C : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hΔ : Δ ≤ C*q) :
    exp Δ ≤ 1-q+q*exp C := by
  have chord := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ C)
    (sub_nonneg.mpr hu) hq (show 1-q+q=1 by ring)
  apply (exp_le_exp.mpr hΔ).trans
  simpa only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one, mul_comm q C] using chord

lemma calibrate {g B k : ℝ} (hg : 0 < g) (hB : 0 < B) (hk : 1 ≤ k) :
    ∃ t : ℝ, g ≤ t ∧ t ≤ 3*g ∧ 3*g/2 ≤ k*t ∧
      exp (B*(k*(g^2-t*g)+2*g^2)/2) = max 1 (B*(2*g^2)) := by
  let x := B*(2*g^2)
  let L := log (max 1 x)
  have x0 : 0 < x := by unfold x; positivity
  have l0 : 0 ≤ L := log_nonneg (le_max_left _ _)
  have l1 : L ≤ 3*x/8 := by
    unfold L
    rcases le_total x 1 with h | h
    · rw [max_eq_left h, log_one]; positivity
    · rw [max_eq_right h]
      have m := log_le_sub_one_of_pos (show 0 < (3/8)*x by positivity)
      rw [log_mul (by norm_num) x0.ne'] at m
      have e : -1 ≤ log (3/8) := by
        rw [le_log_iff_exp_le (by norm_num),exp_neg,← one_div,div_le_iff₀ (exp_pos 1)]
        linarith only [exp_one_gt_d9]
      linarith only [e,m]
  let u := 1-2*L/x
  have u1 : 1/4 ≤ u := by
    have := (div_le_iff₀ x0).mpr (show 2*L ≤ 3/4*x by linarith)
    unfold u
    linarith
  have u2 : u ≤ 1 := sub_le_self _ (div_nonneg (by positivity) x0.le)
  have k0 : 0 < k := by linarith only [hk]
  let t := g*(1+2*u/k)
  have eq : k*t = k*g+2*u*g := by unfold t; field_simp
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ k0
    nlinarith only [eq,u1,hg]
  · apply le_of_mul_le_mul_left _ k0
    nlinarith only [eq,u2,hg,hk]
  · nlinarith only [eq,u1,hg,hk]
  · have e : B*(k*(g^2-t*g)+2*g^2)/2 = L := by
      calc
        _ = x*(1-u)/2 := by unfold x; linear_combination -(B*g/2)*eq
        _ = L := by unfold u; field_simp; ring
    rw [e]
    exact exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

lemma ratio {x y : ℝ} (h : x ≤ y) :
    (2-(y-x))*sigmoid (-x) ≤ 3*sigmoid (-y) := by
  have h₁ : 2-(y-x) ≤ 3*exp (x-y) := by
    have e := add_one_le_exp (1+(x-y))
    rw [exp_add] at e
    linarith only [e,mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos (x-y)).le]
  have h₂ : exp (x-y)*sigmoid (-x) ≤ sigmoid (-y) := by
    simp only [sigmoid_def,neg_neg]
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),mul_add,
      ← exp_add,sub_add_cancel]
    linarith only [exp_le_one_iff.mpr (sub_nonpos.mpr h)]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (sigmoid_pos (-x)).le]

lemma score_step {B k c d D X Y : ℝ} (hB : 0 < B) (hk : 1 ≤ k)
    (hc : c ≤ 0) (hd : 0 < d) (hangle : 0 ≤ k*c+d) (hdiff : 3*(d-c) ≤ 2*k*(D-c))
    (hy : X ≤ Y) (hcap : B*d ≤ exp X) :
    let p := sigmoid (-Y)
    let q := sigmoid (-X)
    let dy := B*(k*D*p+c*q)
    let dx := B*(k*c*p+d*q)
    0 ≤ dx ∧ X+dx ≤ Y+dy ∧ exp (X+dx) ≤ exp X+2*B*d := by
  intro p q dy dx
  have hp : 0 ≤ p := (sigmoid_pos _).le
  have hq : 0 ≤ q := (sigmoid_pos _).le
  have hpq : p ≤ q := sigmoid_monotone (neg_le_neg hy)
  have hkc : k*c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
  have hcd : -c ≤ d := by nlinarith only [hangle,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk) hc]
  have hlow : 0 ≤ dx := by
    apply mul_nonneg hB.le
    linarith only [mul_le_mul_of_nonpos_left hpq hkc,mul_nonneg hangle hq]
  have hmax : dx ≤ B*d*q := by
    unfold dx
    linarith only [mul_nonpos_of_nonneg_of_nonpos hB.le (mul_nonpos_of_nonpos_of_nonneg hkc hp)]
  have hexpq : exp X*q ≤ 1 := by
    simp only [q,sigmoid_def,neg_neg]; rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have hunit : B*d*q ≤ 1 := (mul_le_mul_of_nonneg_right hcap hq).trans hexpq
  refine ⟨hlow,?_,?_⟩
  · have e : B*(d-c)*q ≤ 2 := by
      linarith only [hunit,mul_le_mul_of_nonneg_right hcd (mul_nonneg hB.le hq)]
    have r : (2-(Y-X))*q ≤ 3*p := ratio hy
    have m := mul_le_mul_of_nonneg_left r (mul_pos hB (sub_pos.mpr (hc.trans_lt hd))).le
    have k := mul_le_mul_of_nonneg_right hdiff (mul_nonneg hB.le hp)
    unfold dx dy
    linarith only [m,k,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr hy)]
  · have he := exp_chord (Δ := dx) (C := 1) hlow (hmax.trans hunit) (by simp)
    have hsec : exp dx ≤ 1+2*dx := by
      linarith only [he,mul_le_mul_of_nonneg_left exp_one_lt_three.le hlow]
    rw [exp_add]
    linarith only [mul_le_mul_of_nonneg_left hsec (exp_pos X).le,
      mul_le_mul_of_nonneg_left hmax (exp_pos X).le,
      mul_le_mul_of_nonneg_left hexpq (mul_pos hB hd).le]

lemma growth {B k c d D : ℝ} (hB : 0 < B) (hk : 1 ≤ k) (hc : c ≤ 0) (hd : 0 < d)
    (hdiff : 3*(d-c) ≤ 2*k*(D-c)) (hfirst : exp (B*(k*c+d)/2) = max 1 (B*d))
    (X Y : ℕ → ℝ) (hx : X 0 = 0) (hy : Y 0 = 0)
    (h : ∀ j, Y (j+1) = Y j+B*(k*D*sigmoid (-Y j)+c*sigmoid (-X j)) ∧
      X (j+1) = X j+B*(k*c*sigmoid (-Y j)+d*sigmoid (-X j))) (j : ℕ) :
    exp (X j) ≤ 1+2*j*(B*d) := by
  have hangle : 0 ≤ k*c+d := by
    have h0 := one_le_exp_iff.mp (hfirst.symm ▸ le_max_left _ _)
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ B*(k*c+d)) hB
  have track (i : ℕ) : X (i+1) ≤ Y (i+1) ∧ B*d ≤ exp (X (i+1)) ∧
      exp (X (i+1)) ≤ 1+2*((i:ℝ)+1)*(B*d) := by
    induction i with
    | zero =>
      rw [(h 0).1,(h 0).2,hx,hy,neg_zero,sigmoid_zero,zero_add,zero_add,
        show B*(k*c*2⁻¹+d*2⁻¹)=B*(k*c+d)/2 by ring,hfirst,Nat.cast_zero]
      refine ⟨?_,le_max_right _ _,max_le ?_ ?_⟩
      · nlinarith only [mul_le_mul_of_nonneg_left hdiff hB.le,mul_pos hB (sub_pos.mpr (hc.trans_lt hd))]
      · linarith only [mul_pos hB hd]
      · linarith only [mul_pos hB hd]
    | succ i ih =>
      have step := score_step hB hk hc hd hangle hdiff ih.1 ih.2.1
      rw [(h (i+1)).1,(h (i+1)).2,Nat.cast_succ]
      exact ⟨step.2.1,ih.2.1.trans (exp_le_exp.mpr (le_add_of_nonneg_right step.1)),
        by linarith only [ih.2.2,step.2.2]⟩
  cases j with
  | zero => simp [hx]
  | succ i => simpa only [Nat.cast_succ] using (track i).2.2

end LongTails.Proofs.SeparableLogisticModerate
