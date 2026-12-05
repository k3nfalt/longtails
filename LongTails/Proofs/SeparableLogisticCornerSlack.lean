import LongTails.Proofs.SeparableLogisticCriticalSegment
import LongTails.Proofs.SeparableLogisticCornerTest

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCornerSlack

open SeparableLogisticCornerTest SeparableLogisticCornerGeometry

lemma inflate {X Y t Z V S e f c : ℝ} (_he : 0≤e) (hef : f≤e) (hlim : f≤1/100)
    (hx : X≤1) (hy : Y≤1) (ht : 0≤t) (hz : Z≤1) (hv : 0≤V)
    (hc : 0≤c-33/4) (hd : c-33/4≤e-f)
    (h : test c (X+5*f) (Y+5*f) t (Z-V+32*f) S) :
    test (33/4) (X+5*e) (Y+5*e) t (Z-V+32*e) S := by
  intro u v w hu hv' hw
  let F := (X+5*f)*u^2+(Y+5*f)*v^2-2*t*u*v+(Z-V+32*f)*w^2
  have hF : F≤2*(u^2+v^2+w^2) := by
    dsimp only [F]
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [hx,hlim] : X+5*f≤2) (sq_nonneg u),
      mul_le_mul_of_nonneg_right (by linarith only [hy,hlim] : Y+5*f≤2) (sq_nonneg v),
      mul_le_mul_of_nonneg_right (by linarith only [hz,hv,hlim] : Z-V+32*f≤2) (sq_nonneg w),
      mul_nonneg ht (mul_nonneg hu hv')]
  have hh := mul_le_mul_of_nonneg_left hF hc
  have hd' := mul_le_mul_of_nonneg_right hd (show 0≤2*(u^2+v^2+w^2) by positivity)
  have h₀ := h u v w hu hv' hw
  change _≤c*F at h₀
  apply h₀.trans
  dsimp only [F] at hh ⊢
  nlinarith only [hh,hd',mul_le_mul_of_nonneg_right hef (sq_nonneg u),
    mul_le_mul_of_nonneg_right hef (sq_nonneg v),mul_le_mul_of_nonneg_right hef (sq_nonneg w)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma relaxed_segment (x y z : E) {A D Z d : ℝ} (hC : Cone x y z (33/4+d))
    (hA : A=‖(2:ℝ)⁻¹ • (x+y)‖^2) (hD : D= -⟪x+y,z⟫) (hZ : Z=‖z‖^2)
    (hAp : 9/20≤A) (hAl : A≤1) (hZl : Z≤1) (hDp : 0<D) (hd : 0≤d) :
    4*(A+(Z+d)+D)≤33*(A*(Z+d)-D^2/4) := by
  let v := (2:ℝ)⁻¹ • (x+y)
  let l := Z+D/2
  let r := A+D/2
  have hZp : 0≤Z := hZ ▸ sq_nonneg _
  have hl : 0≤l := by dsimp only [l]; linarith
  have hr : 0≤r := by dsimp only [r]; linarith
  have hv : ⟪v,z⟫= -D/2 := by dsimp only [v]; rw [real_inner_smul_left,hD]; ring
  have h := hC (l/2) (l/2) r (by positivity) (by positivity) hr
  have he : l • v=(l/2) • x+(l/2) • y := by dsimp only [v]; rw [smul_smul,smul_add]; simp [div_eq_mul_inv]
  rw [← he] at h
  have hlv : ‖l • v‖^2=l^2*A := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl,mul_pow,hA]
  have hrz : ‖r • z‖^2=r^2*Z := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,mul_pow,hZ]
  rw [norm_add_sq_real,hlv,hrz,real_inner_smul_left,real_inner_smul_right,hv] at h
  have hp : 0<A+Z+D := by linarith
  have base : 4*(A+Z+D)≤(33+4*d)*(A*Z-D^2/4) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    dsimp only [l,r] at h
    nlinarith only [h]
  have az : A*Z≤1 := (mul_le_mul hAl hZl hZp zero_le_one).trans_eq (one_mul _)
  nlinarith only [base,mul_le_mul_of_nonneg_left az hd,mul_nonneg hd (sq_nonneg D),mul_le_mul_of_nonneg_right hAp hd,hd]

end LongTails.Proofs.SeparableLogisticCornerSlack
