import LongTails.Proofs.PowerMarginValley
import LongTails.Proofs.PowerMarginTube

open Real Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginTerrain

open PowerMarginProfile PowerMarginValley PowerMarginTube
open LongTails.Setups.StronglyConvexDueling (Point Ball)

variable {d n : ℕ} {A : Point n →L[ℝ] Point n} {u : Point n}
    {p q : Point n → ℝ} {a τ : ℝ}

noncomputable def axis (U : Split d n) (A : Point n →L[ℝ] Point n) (τ : ℝ) :=
  τ⁻¹ • residual U A

noncomputable def scene (U : Split d n) (A : Point n →L[ℝ] Point n) (u : Point n)
    (p q : Point n → ℝ) (a τ : ℝ) (x : Point d) :=
  a*τ*(target p q u (U.X x) (axis U A τ x) - 268435456)

lemma on_segment (U : Split d n) (hp : Good p (1/256)) (hq : Good q (1/256))
    (hu : ‖u‖ ≤ 2) (τ : ℝ) (x y : Point d) (hx : x ∈ Ball d) (hy : y ∈ Ball d) :
    let L := axis U A τ
    let f := fun t => target p q u (U.X (ray x (y-x) t)) (L (ray x (y-x) t))
    ConvexOn ℝ (Icc 0 1) f ∧ |f 1 - f 0| ≤ 268435656*‖L (y-x)‖ + 3*‖U.X (y-x)‖ := by
  have hm (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖ray (U.X x) (U.X (y-x)) t‖ ≤ 1 := by
    have he : ray (U.X x) (U.X (y-x)) t = U.X ((1-t) • x + t • y) := by
      rw [ray,map_sub,map_add,map_smul,map_smul,sub_smul,one_smul,smul_sub]
      abel
    rw [he]
    exact (U.left _).trans (mem_closedBall_zero_iff.mp
      (convex_closedBall (0:Point d) 1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)))
  simpa only [ray,map_add,map_smul] using
    valid_line hp hq (by norm_num) hm hu (axis U A τ x) (axis U A τ (y-x))

lemma convex_scene (U : Split d n) (hp : Good p (1/256)) (hq : Good q (1/256))
    (hu : ‖u‖ ≤ 2) (ha : 0 < a) (ht : 0 < τ) :
    ConvexOn ℝ (Ball d) (scene U A u p q a τ) := by
  refine ⟨convex_closedBall _ _,fun x hx y hy b c hb hc hbc => ?_⟩
  have h := (on_segment (A:=A) U hp hq hu τ x y hx hy).1.2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hb hc hbc
  have he : ray x (y-x) c = b • x + c • y := by
    rw [show b=1-c by linarith,ray,sub_smul,one_smul,smul_sub]
    abel
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,he] at h
  simp only [ray,zero_smul,add_zero,one_smul,add_sub_cancel] at h
  simp only [scene,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos ha ht).le,
    congrArg (fun t : ℝ => t*(a*τ*268435456)) hbc]

lemma lipschitz_scene (U : Split d n) (hp : Good p (1/256)) (hq : Good q (1/256))
    (hu : ‖u‖ ≤ 2) (ha : 0 < a) (ht : 0 < τ) (ht' : τ ≤ 1) (hA : ‖A‖ ≤ 1)
    {G : NNReal} (hg : 2^31*a ≤ (G:ℝ)) :
    LipschitzOnWith G (scene U A u p q a τ) (Ball d) := by
  refine lipschitzOnWith_iff_norm_sub_le.mpr (fun y hy x hx => ?_)
  have h := (on_segment (A:=A) U hp hq hu τ x y hx hy).2
  simp only [ray,zero_smul,add_zero,one_smul,add_sub_cancel] at h
  rw [Real.norm_eq_abs,scene,scene,← mul_sub,sub_sub_sub_cancel_right,abs_mul,
    abs_of_pos (mul_pos ha ht)]
  apply (mul_le_mul_of_nonneg_left h (mul_pos ha ht).le).trans
  rw [axis,smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hh := residual_le U hA (y-x)
  calc
    _ = a*(268435656 * ‖residual U A (y-x)‖ + 3*τ*‖U.X (y-x)‖) := by field_simp
    _ ≤ a*((2:ℝ)^31*‖y-x‖) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      linarith only [hh,(mul_le_of_le_one_left (norm_nonneg _) ht').trans (U.left (y-x)),
        norm_nonneg (y-x)]
    _ ≤ _ := by rw [← mul_assoc,mul_comm a]; exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)

lemma at_center (hp : Good p (1/256)) {z : Point n} (hz : ‖z‖ ≤ 1/2) :
    |p z| ≤ 1/256 := by
  obtain ⟨P,hP,he⟩ := hp z 0
  have hh := (he 0 (by simpa [ray] using hz)).small
  simpa only [hP,ray,zero_smul,add_zero] using hh

lemma unit_cap (z : Point n) : cutoff z ∈ Icc (0:ℝ) 1 := by
  unfold cutoff
  have hu : HsProfile.cut (1-4*‖z‖^2) ≤ 1 := max_le (by nlinarith) zero_le_one
  exact ⟨pow_nonneg (HsProfile.cut_nonneg _) _,pow_le_one₀ (HsProfile.cut_nonneg _) hu⟩

lemma display (hp : Good p (1/256)) (hq : Good q (1/256)) (x z u : Point n) :
    cutoff z^2*⟪x,u⟫ - 1/128 ≤ target p q u x z - 268435456 := by
  have hm : 1 ≤ √(1+‖z‖^2) := by
    nlinarith [sq_sqrt (show 0 ≤ 1+‖z‖^2 by positivity),sqrt_nonneg (1+‖z‖^2)]
  unfold target
  by_cases hz : ‖z‖ ≤ 1/2
  · obtain ⟨h₁,h₂⟩ := unit_cap z
    have ht := mul_le_mul_of_nonneg_left (abs_le.mp (at_center hp hz)).1 h₁
    have hu := mul_le_mul_of_nonneg_left (abs_le.mp (at_center hq hz)).1 (sq_nonneg (cutoff z))
    linarith only [ht,hu,hm,h₂,pow_le_one₀ h₁ h₂ (n:=2),sq_nonneg ‖x‖]
  have he : cutoff z = 0 := by
    simp [cutoff,HsProfile.cut_of_nonpos (by nlinarith : 1-4*‖z‖^2 ≤ 0)]
  rw [he]
  linarith only [hm,sq_nonneg ‖x‖]

lemma low (U : Split d n) (hp : Good p (1/256)) (hq : Good q (1/256))
    (hA : ‖A‖ ≤ 1) (hu : 1/3 ≤ ‖u‖) (ha : 0 < a) (ht : 0 < τ) :
    ∃ z : Ball d, scene U A u p q a τ z.val ≤ -(a*τ)/5 := by
  have hv : 0 < ‖u‖ := by linarith
  let x := (-3/4:ℝ) • (‖u‖⁻¹ • u)
  let y := (1/4:ℝ) • A x
  have hx : ‖x‖ = 3/4 := by
    rw [show x = _ from rfl,norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hv).le,
      inv_mul_cancel₀ hv.ne']
    norm_num
  have hy : ‖y‖ ≤ 1/4 := by
    rw [show y = _ from rfl,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    apply mul_le_of_le_one_right (by norm_num)
    exact ((A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)).trans (by linarith)
  obtain ⟨z,hz,hz'⟩ := U.join x y (by linarith)
  have he : axis U A τ z.val = 0 := by
    change τ⁻¹ • (A (U.X z.val) - (4:ℝ) • U.Y z.val) = _
    rw [hz,hz']
    simp [y,smul_smul]
  have hh : cutoff (0 : Point n) = 1 := by norm_num [cutoff,HsProfile.cut]
  have hi : ⟪x,u⟫ = -3/4*‖u‖ := by
    simp only [x,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨z,?_⟩
  rw [scene,hz,he,target,hh,hx,hi,norm_zero]
  norm_num
  have he' : ‖(0:Point n)‖ ≤ 1/2 := by norm_num
  have hu' := (abs_le.mp (at_center hp he')).2
  have hv' := (abs_le.mp (at_center hq he')).2
  linarith only [mul_le_mul_of_nonneg_left hu' (mul_pos ha ht).le,
    mul_le_mul_of_nonneg_left hv' (mul_pos ha ht).le,
    mul_le_mul_of_nonneg_left hu (mul_pos ha ht).le,mul_pos ha ht]

end LongTails.Proofs.PowerMarginTerrain
