import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp

namespace LongTails.Proofs.PowerMarginSpectral

open Real Finset
open scoped RealInnerProductSpace

lemma tangent (a b : ℝ) : exp a - exp b ≤ exp a * (a-b) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add,show a+(b-a)=b by ring] at h
  linarith

lemma entry {a b c u v : ℝ} (he : (b-a)*c = u-8*v) :
    (exp b - exp a)*c^2 ≤ exp a * (c*u) +
      (exp a + exp b)*(2*u^2 + 80*v^2 - 4*c*v) := by
  have ha := exp_pos a
  have hb := exp_pos b
  have hd : |exp b - exp a| ≤ (exp a+exp b)*|b-a| := by
    rcases le_total a b with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith only [tangent b a, mul_nonneg ha.le (sub_nonneg.mpr h)]
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [tangent a b,mul_nonneg hb.le (sub_nonneg.mpr h)]
  have hu : |u-8*v| * |u-4*v| ≤ 2*u^2+80*v^2 := by
    rw [← abs_mul,abs_le]
    constructor <;> nlinarith [sq_nonneg (u-6*v),sq_nonneg (u+6*v),sq_nonneg v]
  have hh : (exp b-exp a)*c*(u-4*v) ≤ (exp a+exp b)*(2*u^2+80*v^2) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (abs_nonneg c))
      (abs_nonneg _)).trans
    rw [mul_assoc (exp a+exp b),← abs_mul,he,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have ht := mul_le_mul_of_nonneg_right (tangent b a) (sq_nonneg c)
  rw [sq,mul_assoc (exp b),← mul_assoc (b-a),he] at ht
  linarith only [ht,hh]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def mass (A : E →ₗ[ℝ] E) (ha : A.IsSymmetric) :=
  ∑ i : Fin (Module.finrank ℝ E), exp (ha.eigenvalues rfl i)

noncomputable def charge (A : E →ₗ[ℝ] E) (ha : A.IsSymmetric) (U : E →ₗ[ℝ] E) :=
  ∑ i : Fin (Module.finrank ℝ E), exp (ha.eigenvalues rfl i) *
    ⟪ha.eigenvectorBasis rfl i, U (ha.eigenvectorBasis rfl i)⟫

noncomputable def slack (U : E →ₗ[ℝ] E) (x y : E) :=
  2*⟪U x,y⟫^2 + 80*⟪U (U x),y⟫^2 - 4*⟪x,y⟫*⟪U (U x),y⟫

variable {A B U : E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] in
lemma slack_sum (hu : U.IsSymmetric) (hs : ∀ x, ‖U x‖ ≤ ‖x‖/16)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i, slack U x (b i) ≤ 0 := by
  have h : (∑ i, ⟪x,b i⟫*⟪U (U x),b i⟫) = ‖U x‖^2 := by
    simp_rw [real_inner_comm _ (U (U x))]
    rw [b.sum_inner_mul_inner,← hu x (U x),real_inner_self_eq_norm_sq]
  simp only [slack,sum_sub_distrib,sum_add_distrib,mul_assoc (4:ℝ),← mul_sum,
    b.sum_sq_inner_left,h]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hs (U x)) 2,sq_nonneg ‖U x‖]

omit [FiniteDimensional ℝ E] in
lemma slack_symm (hu : U.IsSymmetric) (x y : E) : slack U x y = slack U y x := by
  unfold slack
  rw [hu x y, real_inner_comm (U y) x,hu (U x) y,hu x (U y),
    real_inner_comm (U (U y)) x,real_inner_comm y x]

lemma step (ha : A.IsSymmetric) (hb : B.IsSymmetric) (hu : U.IsSymmetric)
    (hs : ∀ x, ‖U x‖ ≤ ‖x‖/16) (h : ∀ x, B x = A x + U x - (8:ℝ) • U (U x)) :
    mass B hb - mass A ha ≤ charge A ha U := by
  let X := ha.eigenvectorBasis rfl
  let Y := hb.eigenvectorBasis rfl
  let a := ha.eigenvalues rfl
  let b := hb.eigenvalues rfl
  let C := fun i j => ⟪X i,Y j⟫
  let V := fun i j => ⟪U (X i),Y j⟫
  have he i j : (b j-a i)*C i j = V i j - 8*⟪U (U (X i)),Y j⟫ := by
    have hh := hb (X i) (Y j)
    rw [h,inner_sub_left,inner_add_left,real_inner_smul_left] at hh
    have hx : A (X i) = a i • X i := ha.apply_eigenvectorBasis rfl i
    have hy : B (Y j) = b j • Y j := hb.apply_eigenvectorBasis rfl j
    rw [hx,hy,real_inner_smul_left,real_inner_smul_right] at hh
    unfold C V
    linarith only [hh]
  have h₁ i : ∑ j, C i j^2 = 1 := by
    unfold C
    rw [Y.sum_sq_inner_left,X.orthonormal.1 i,one_pow]
  have h₂ j : ∑ i, C i j^2 = 1 := by
    unfold C
    rw [X.sum_sq_inner_right,Y.orthonormal.1 j,one_pow]
  have h₃ i : ∑ j, C i j*V i j = ⟪X i,U (X i)⟫ := by
    simp only [C,V,real_inner_comm _ (U (X i)),Y.sum_inner_mul_inner]
  have hh i j : exp (b j)*C i j^2 - exp (a i)*C i j^2 ≤
      exp (a i)*(C i j*V i j) + exp (a i)*slack U (X i) (Y j) +
      exp (b j)*slack U (X i) (Y j) := by
    have ht := entry (he i j)
    rw [sub_mul, add_mul (exp (a i)),← add_assoc] at ht
    exact ht
  have hu₁ : (∑ i, ∑ j, exp (a i)*slack U (X i) (Y j)) ≤ 0 := by
    apply sum_nonpos
    intro i _
    rw [← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (slack_sum hu hs Y _)
  have hu₂ : (∑ i, ∑ j, exp (b j)*slack U (X i) (Y j)) ≤ 0 := by
    rw [sum_comm]
    apply sum_nonpos
    intro j _
    simp_rw [slack_symm hu _ (Y j),← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (slack_sum hu hs X _)
  have hh' := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hh i j
  simp only [sum_sub_distrib,sum_add_distrib] at hh'
  have h₄ : ∑ i, ∑ j, exp (b j)*C i j^2 = mass B hb := by
    rw [sum_comm]
    simp only [← mul_sum,h₂,mul_one]
    rfl
  have h₅ : ∑ i, ∑ j, exp (a i)*C i j^2 = mass A ha := by
    simp only [← mul_sum,h₁,mul_one]
    rfl
  have h₆ : ∑ i, ∑ j, exp (a i)*(C i j*V i j) = charge A ha U := by
    simp only [← mul_sum,h₃]
    rfl
  rw [h₄,h₅,h₆] at hh'
  linarith only [hh',hu₁,hu₂]

lemma monotone (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (h : ∀ x, ⟪x,B x⟫ ≤ ⟪x,A x⟫) : mass B hb ≤ mass A ha := by
  let X := ha.eigenvectorBasis rfl
  let Y := hb.eigenvectorBasis rfl
  let a := ha.eigenvalues rfl
  let b := hb.eigenvalues rfl
  let C := fun i j => ⟪X i,Y j⟫
  have h₁ i : ∑ j, C i j^2 = 1 := by
    unfold C
    rw [Y.sum_sq_inner_left,X.orthonormal.1 i,one_pow]
  have h₂ j : ∑ i, C i j^2 = 1 := by
    unfold C
    rw [X.sum_sq_inner_right,Y.orthonormal.1 j,one_pow]
  have h₃ j : ∑ i, a i * C i j^2 = ⟪Y j,A (Y j)⟫ := by
    rw [← X.sum_inner_mul_inner]
    apply sum_congr rfl
    intro i _
    have hx : A (X i) = a i • X i := ha.apply_eigenvectorBasis rfl i
    rw [← ha (X i) (Y j),hx,real_inner_smul_left,real_inner_comm (X i) (Y j)]
    unfold C
    ring
  have hh j : exp (b j) ≤ ∑ i, exp (a i) * C i j^2 := by
    have hv := h (Y j)
    have hy : B (Y j) = b j • Y j := hb.apply_eigenvectorBasis rfl j
    rw [hy,real_inner_smul_right,real_inner_self_eq_norm_sq,Y.orthonormal.1,one_pow,mul_one] at hv
    have ht := sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_right (tangent (b j) (a i)) (sq_nonneg (C i j))
    simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,h₂,h₃,mul_one] at ht
    nlinarith only [ht,mul_le_mul_of_nonneg_left hv (exp_pos (b j)).le]
  have hf := sum_le_sum (s:=univ) fun j _ => hh j
  rw [sum_comm] at hf
  simp only [← mul_sum,h₁,mul_one] at hf
  exact hf

omit [FiniteDimensional ℝ E] in
lemma symmetry (ha : A.IsSymmetric) (hu : U.IsSymmetric) {c : ℝ}
    (h : ∀ x, B x = A x + U x - c • U (U x)) : B.IsSymmetric := by
  intro x y
  rw [h,h,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,ha x y,hu x y,hu (U x) y,hu x (U y)]

lemma strong (ha : A.IsSymmetric) (hb : B.IsSymmetric) (hu : U.IsSymmetric)
    (hs : ∀ x, ‖U x‖ ≤ ‖x‖/16) (h : ∀ x, B x = A x + U x - (64:ℝ) • U (U x)) :
    mass B hb - mass A ha ≤ charge A ha U := by
  let F := A + U - (8:ℝ) • (U.comp U)
  have hf (x) : F x = A x + U x - (8:ℝ) • U (U x) := rfl
  have hF := symmetry ha hu hf
  have hm : mass B hb ≤ mass F hF := by
    apply monotone
    intro x
    rw [h,hf,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      ← hu x (U x),real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖U x‖]
  exact (sub_le_sub hm le_rfl).trans (step ha hF hu hs hf)

omit [FiniteDimensional ℝ E] in
lemma norm_bounds (hu : U.IsSymmetric) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ x, U (U (U x)) = r^2 • U x) (x : E) :
    ‖U x‖ ≤ r*‖x‖ ∧ r*⟪x,U x⟫ ≤ ‖U x‖^2 := by
  have h : ‖U (U x)‖ = r*‖U x‖ := by
    have hh := hu (U x) (U (U x))
    rw [hc,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      ← mul_pow] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hh
  have ht := (le_abs_self _).trans (abs_real_inner_le_norm x (U (U x)))
  rw [← hu x (U x),real_inner_self_eq_norm_sq,h] at ht
  have h₁ : ‖U x‖ ≤ r*‖x‖ := by
    by_contra! hb
    nlinarith only [mul_lt_mul_of_pos_right hb (show 0 < ‖U x‖ by exact lt_of_le_of_lt (by positivity) hb),ht]
  refine ⟨h₁,?_⟩
  rcases hr.eq_or_lt with h₀|h₀
  · rw [← h₀,zero_mul]; exact sq_nonneg _
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm (U x) (U (U x)))
  rw [hu x (U (U x)),hc,real_inner_smul_right,h] at hi
  apply le_of_mul_le_mul_left _ h₀
  linarith only [hi]

noncomputable def modify (A U : E →ₗ[ℝ] E) (x : ℝ) :=
  A + x • U - (64:ℝ) • ((x • U).comp (x • U))

omit [FiniteDimensional ℝ E] in
lemma modify_symm (ha : A.IsSymmetric) (hu : U.IsSymmetric) (x : ℝ) :
    (modify A U x).IsSymmetric := by
  have hs : (x • U).IsSymmetric := by
    intro a b
    simp only [LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,hu a b]
  exact symmetry (c:=64) ha hs (fun _ => rfl)

lemma increment (ha : A.IsSymmetric) (hu : U.IsSymmetric) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ x, U (U (U x)) = r^2 • U x) (z s : ℝ) (hs₁ : |z| * r ≤ s) (hs₂ : s ≤ 3* (|z| * r)) :
    mass (modify A U z) (modify_symm ha hu z) - mass A ha ≤
      if s ≤ 1/16 then z * charge A ha U else 0 := by
  let V := z • U
  have hs : V.IsSymmetric := by
    intro a b
    simp only [V,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,hu a b]
  have hc' (x : E) : V (V (V x)) = (|z| * r)^2 • V x := by
    simp only [V,LinearMap.smul_apply,map_smul,hc,mul_pow,sq_abs,smul_smul]
    congr 1
    ring
  have hv := norm_bounds hs (by positivity : 0 ≤ |z| * r) hc'
  split
  next h =>
    have ht : ∀ x, ‖V x‖ ≤ ‖x‖/16 := fun x =>
      (hv x).1.trans (by nlinarith only [mul_le_mul_of_nonneg_right (hs₁.trans h) (norm_nonneg x)])
    have hh := strong ha (modify_symm ha hu z) hs ht (fun _ => rfl)
    refine hh.trans_eq ?_
    simp only [charge,V,LinearMap.smul_apply,real_inner_smul_right,mul_sum,
      mul_left_comm z]
  next h =>
    apply sub_nonpos.mpr
    apply monotone
    intro x
    change ⟪x,A x + V x - (64:ℝ) • V (V x)⟫ ≤ _
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,← hs x (V x),
      real_inner_self_eq_norm_sq]
    rcases le_total 0 ⟪x,V x⟫ with h₀|h₀
    · nlinarith only [(hv x).2,mul_le_mul_of_nonneg_right (show 1/16 ≤ 3*(|z| * r) by linarith) h₀,sq_nonneg ‖V x‖]
    linarith only [h₀,sq_nonneg ‖V x‖]

lemma binary (ha : A.IsSymmetric) (hu : U.IsSymmetric) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ x, U (U (U x)) = r^2 • U x) {p : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4))
    (b : ℝ) :
    let M := fun z => mass (modify A U z) (modify_symm ha hu z)
    p * M ((1-p)*b) + (1-p) * M (-p*b) ≤ mass A ha := by
  intro M
  let s := (3/4:ℝ) * (|b| * r)
  have hp₁ : 0 ≤ p := by linarith [hp.1]
  have hp₂ : 0 ≤ 1-p := by linarith [hp.2]
  have hx (t : ℝ) (ht : |t| ∈ Set.Icc (1/4:ℝ) (3/4)) :
      M (t*b) - mass A ha ≤ if s ≤ 1/16 then t*b * charge A ha U else 0 := by
    apply increment ha hu hr hc
    · rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
    rw [abs_mul,mul_assoc,← mul_assoc 3]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.1] : (3/4:ℝ) ≤ 3*|t|) (by positivity)
  have h₁ := hx (1-p) (by rw [abs_of_nonneg hp₂]; constructor <;> linarith [hp.1,hp.2])
  have h₂ := hx (-p) (by rw [abs_neg,abs_of_nonneg hp₁]; exact hp)
  by_cases hs : s ≤ 1/16 <;> simp only [hs,ite_true,ite_false] at h₁ h₂ <;>
    linarith only [mul_le_mul_of_nonneg_left h₁ hp₁,mul_le_mul_of_nonneg_left h₂ hp₂]

end LongTails.Proofs.PowerMarginSpectral
