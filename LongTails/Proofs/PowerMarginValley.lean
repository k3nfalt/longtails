import LongTails.Proofs.PowerMarginBowl

open Real Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginValley

open PowerMarginProfile PowerMarginBowl

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def insert (Q P R L : Curve) :=
  times Q (plus P (times Q (plus R L)))

noncomputable def valley (x u v : E) (z w : F) (P R : Curve) :=
  plus (plus (scale 268435456 (bowl z w)) (scale (1/1024) (radius x v)))
    (insert (cap z w) P R (affine x v u))

lemma size {x u v : E} {z w : F} {P R : Curve} {t : ℝ} (hx : ‖ray x v t‖ ≤ 1) (hu : ‖u‖ ≤ 2)
    (hp : Limits P t 1 ‖w‖ (‖w‖^2)) (hr : Limits R t 1 ‖w‖ (‖w‖^2)) :
    Limits (insert (cap z w) P R (affine x v u)) t 4
      (200*‖w‖ + 2*‖v‖) (16777216*‖w‖^2 + ‖v‖^2/1024) := by
  have ha : Limits (affine x v u) t 2 (2*‖v‖) 0 := by
    refine ⟨(abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hx hu (norm_nonneg _) zero_le_one).trans (by norm_num)),
      (abs_real_inner_le_norm _ _).trans ?_,abs_zero.le⟩
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg v)
  have he := fade z w t
  refine relax (product he (combined hp (product he (combined hr ha)))) ?_ ?_ ?_
  · norm_num
  · linarith [norm_nonneg w]
  linarith only [sq_nonneg (‖v‖ - 98304*‖w‖),sq_nonneg ‖w‖]

lemma right_size {x u v : E} {z w : F} {P R : Curve} {t : ℝ}
    (hx : ‖ray x v t‖ ≤ 1) (hu : ‖u‖ ≤ 2)
    (hp : ‖ray z w t‖ ≤ 1/2 → Limits P t 1 ‖w‖ (‖w‖^2))
    (hr : ‖ray z w t‖ ≤ 1/2 → Limits R t 1 ‖w‖ (‖w‖^2)) :
    |(valley x u v z w P R).g t| ≤ 268435656*‖w‖ + 3*‖v‖ ∧
      0 ≤ (valley x u v z w P R).h t := by
  obtain ⟨ha,hb,hc⟩ := walls z w t
  have hd : |(radius x v).g t| ≤ 2*‖v‖ := by
    simp only [radius,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hx)) (by norm_num)
  have he : (radius x v).h t = 2*‖v‖^2 := rfl
  let Q := insert (cap z w) P R (affine x v u)
  have hq : |Q.g t| ≤ 200*‖w‖ + 2*‖v‖ ∧ 0 ≤ 268435456*(bowl z w).h t +
      1/1024*(radius x v).h t + Q.h t := by
    by_cases hz : ‖ray z w t‖ ≤ 1/2
    · have hg := size (z:=z) hx hu (hp hz) (hr hz)
      exact ⟨hg.slope, by
        unfold Q
        linarith only [he,hc hz,(abs_le.mp hg.curve).1,sq_nonneg ‖w‖,sq_nonneg ‖v‖]⟩
    obtain ⟨h₁,h₂,h₃⟩ := vanish z w t (le_of_not_ge hz)
    simp only [Q,insert,times,h₁,h₂,h₃,mul_zero,zero_mul,add_zero,he,abs_zero]
    constructor <;> positivity
  refine ⟨?_,hq.2⟩
  change |268435456*(bowl z w).g t + 1/1024*(radius x v).g t + Q.g t| ≤ _
  have hm := abs_add_le (268435456*(bowl z w).g t) (1/1024*(radius x v).g t)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 268435456),
    abs_of_pos (by norm_num : (0:ℝ) < 1/1024)] at hm
  apply (abs_add_le _ _).trans
  linarith only [ha,hd,hm,hq.1,norm_nonneg v]

lemma convex (P : Curve) (h : ∀ t ∈ Icc 0 1, 0 ≤ P.h t) :
    ConvexOn ℝ (Icc 0 1) P.f := by
  have hd : deriv P.f = P.g := funext fun t => (P.first t).deriv
  have hg : deriv P.g = P.h := funext fun t => (P.second t).deriv
  apply convexOn_of_deriv2_nonneg (convex_Icc 0 1)
  · exact (continuous_iff_continuousAt.mpr fun t => (P.first t).continuousAt).continuousOn
  · exact fun t _ => (P.first t).differentiableAt.differentiableWithinAt
  · rw [hd]
    exact fun t _ => (P.second t).differentiableAt.differentiableWithinAt
  intro t ht
  rw [Function.iterate_succ_apply,Function.iterate_one,hd,hg]
  exact h t (interior_subset ht)

def Good (p : F → ℝ) (a : ℝ) := ∀ x v, ∃ Q : Curve, Q.f = (fun t => p (ray x v t)) ∧
  ∀ t, ‖ray x v t‖ ≤ 1/2 → Limits Q t a (a*‖v‖) (a*‖v‖^2)

lemma good_of_regular {p : F → ℝ} {a : ℝ}
    (hs : ∀ x v, PowerMarginRipple.Smooth (fun t => p (ray x v t)))
    (hb : ∀ x v, ‖x‖ ≤ 1/2 → ‖v‖ ≤ 1 → ∀ k : ℕ, k ≤ 2 →
      |iteratedDeriv k (fun t => p (ray x v t)) 0| ≤ a) :
    Good p a := by
  intro x v
  let Q : Curve := {
    f := fun t => p (ray x v t)
    g := iteratedDeriv 1 (fun t => p (ray x v t))
    h := iteratedDeriv 2 (fun t => p (ray x v t))
    first := fun t => by
      simpa only [iteratedDeriv_zero] using PowerMarginRipple.hd (k:=0) (hs x v) t
    second := PowerMarginRipple.hd (k:=1) (hs x v) }
  refine ⟨Q,rfl,fun t ht => ?_⟩
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ ≤ 1 := by
    by_cases hv : v = 0
    · simp [u,hv]
    simp [u,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he : ‖v‖ • u = v := by
    by_cases hv : v = 0
    · simp [hv]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  have hr (k : ℕ) (hk : k ≤ 2) :
      |iteratedDeriv k (fun t => p (ray x v t)) t| ≤ a*‖v‖^k := by
    have hm : (fun s => p (ray x v (t+s))) =
        (fun s => p (ray (ray x v t) u (‖v‖*s))) := by
      funext s
      simp only [ray,add_smul,mul_comm ‖v‖,mul_smul,he,add_assoc]
    have hn := congrArg (fun f : ℝ → ℝ => iteratedDeriv k f 0) hm
    simp only [iteratedDeriv_comp_const_add k (fun t => p (ray x v t)),
      iteratedDeriv_comp_const_mul (hs (ray x v t) u k),mul_zero,add_zero] at hn
    rw [hn,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v‖^k),mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _ _ ht hu k hk) (by positivity)
  exact ⟨by simpa only [iteratedDeriv_zero,pow_zero,mul_one,Q] using hr 0 (by decide),
    by simpa only [pow_one,Q] using hr 1 (by decide),hr 2 (by decide)⟩

lemma zero_good : Good (fun _ : F => (0:ℝ)) 0 := by
  refine good_of_regular (fun _ _ _ => contDiff_const) ?_
  intro x v _ _ k _
  simp

lemma add_good {p q : F → ℝ} {a b : ℝ} (hp : Good p a) (hq : Good q b) :
    Good (fun z => p z + q z) (a+b) := by
  intro x v
  obtain ⟨P,hP,h₁⟩ := hp x v
  obtain ⟨Q,hQ,h₂⟩ := hq x v
  refine ⟨plus P Q,?_,fun t ht => ?_⟩
  · simp only [plus,hP,hQ]
  rw [add_mul,add_mul]
  exact combined (h₁ _ ht) (h₂ _ ht)

lemma scale_good {p : F → ℝ} {a b : ℝ} (hp : Good p a) (hb : 0 ≤ b) :
    Good (fun z => b*p z) (b*a) := by
  intro x v
  obtain ⟨P,hP,h₁⟩ := hp x v
  refine ⟨scale b P,?_,fun t ht => ?_⟩
  · simp only [scale,hP]
  obtain ⟨h,h',h''⟩ := h₁ t ht
  constructor <;> simp only [scale,abs_mul,abs_of_nonneg hb,mul_assoc] <;>
    exact mul_le_mul_of_nonneg_left (by assumption) hb

noncomputable def cutoff (z : F) := HsProfile.cut (1-4*‖z‖^2)^3

noncomputable def target (p q : F → ℝ) (u x : E) (z : F) :=
  (268435456*√(1+‖z‖^2) + (1/1024)*‖x‖^2) +
    cutoff z * (p z + cutoff z * (q z + ⟪x,u⟫))

lemma valid_line {p q : F → ℝ} {a : ℝ} (hp : Good p a) (hq : Good q a) (ha : a ≤ 1)
    {x u v : E} (hx : ∀ t ∈ Icc 0 1, ‖ray x v t‖ ≤ 1) (hu : ‖u‖ ≤ 2) (z w : F) :
    let f := fun t => target p q u (ray x v t) (ray z w t)
    ConvexOn ℝ (Icc 0 1) f ∧ |f 1-f 0| ≤ 268435656*‖w‖+3*‖v‖ := by
  obtain ⟨P,hP,h₁⟩ := hp z w
  obtain ⟨Q,hQ,h₂⟩ := hq z w
  let V := valley x u v z w P Q
  have he : (fun t => target p q u (ray x v t) (ray z w t)) = V.f := by
    simp only [target,V,valley,plus,scale,radius,bowl,insert,times,affine,cap,cube,hP,hQ,cutoff]
  have hs (t) (ht : t ∈ Icc (0:ℝ) 1) :
      |V.g t| ≤ 268435656*‖w‖ + 3*‖v‖ ∧ 0 ≤ V.h t := by
    exact right_size (hx t ht) hu
      (fun hz => relax (h₁ t hz) ha (mul_le_of_le_one_left (norm_nonneg _) ha)
        (mul_le_of_le_one_left (sq_nonneg _) ha))
      (fun hz => relax (h₂ t hz) ha (mul_le_of_le_one_left (norm_nonneg _) ha)
        (mul_le_of_le_one_left (sq_nonneg _) ha))
  dsimp only
  rw [he]
  have he' (t) : target p q u (ray x v t) (ray z w t) = V.f t := congrFun he t
  rw [he',he']
  refine ⟨convex V (fun t ht => (hs t ht).2),?_⟩
  simpa only [sub_zero,mul_one] using PowerMarginRipple.mvt zero_lt_one V.first
    (fun t ht => (hs t ht).1)

end LongTails.Proofs.PowerMarginValley
