import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic
namespace LogisticUniformCollision
lemma half {x : ℝ} (h : Real.sigmoid x≤1/2) : x≤0 := by
  by_contra! hp
  have p:=Real.sigmoid_strictMono hp
  rw [Real.sigmoid_zero] at p
  linarith
lemma edge {u v w d r η q z : ℝ} (r0 : 0<r) (r1 : r≤1/2) (d0 : 3/5≤d) (_d1 : d≤1)
    (t : 0≤η) (small : 100*η≤r)
    (axial : -η≤v+d*u) (qpos : 0≤q) (safe : q≤r ∧ z≤r)
    (sign_u : q≤1/2 → u≤0) (sign_v : z≤1/2 → v+d*q≤η)
    (ret : u-q+d*z-η≤w) (boundary : max q z=r) : q<r ∧ z=r ∧ r/3≤w := by
  have un:=sign_u (safe.1.trans r1)
  have vn:=sign_v (safe.2.trans r1)
  have dp : 0≤d := by linarith
  have v0 : -η≤v := by linarith only [axial,mul_nonpos_of_nonneg_of_nonpos dp un]
  have ub : q≤4*η := by nlinarith only [vn,v0,mul_le_mul_of_nonneg_right d0 qpos,t]
  have qb : q<r := by linarith
  have zz : z=r := by rw [max_eq_right (le_of_not_ge (by intro h;rw [max_eq_left h] at boundary;linarith))] at boundary;exact boundary
  have v1 : v≤η := by linarith only [vn,mul_nonneg dp qpos]
  have ul : -4*η≤u := by nlinarith only [axial,v1,mul_le_mul_of_nonpos_right d0 un,t]
  rw [zz] at ret
  refine ⟨qb,zz,?_⟩
  nlinarith only [r0,ret,ul,ub,small,mul_le_mul_of_nonneg_right d0 r0.le]
end LogisticUniformCollision
