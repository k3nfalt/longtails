import LongTails.Proofs.SeparableLogisticIsotonic.RollingGate

namespace LogisticRenewal.Rolling
noncomputable section
open scoped RealInnerProductSpace
variable {n : ℕ}

def marker (Y : Fin n→ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single j (Y j)

lemma marker_read (Y : Fin n→ℝ) (s t : Fin n) :
    ⟪marker Y s,marker Y t⟫=if s=t then (Y s)^2 else 0 := by
  simp only [marker,EuclideanSpace.inner_single_left,PiLp.single_apply,starRingEnd_apply,star_trivial]
  split_ifs <;> simp_all [sq]

lemma outer_clearance (Y : Fin n→ℝ) (s t u : Fin n) (different : s≠t) (moves : u≠t)
    :
    (Y t)^2 ≤ ⟪marker Y u-marker Y t,marker Y s⟫-⟪marker Y u-marker Y t,marker Y t⟫ := by
  simp only [inner_sub_left,marker_read,ite_eq_right moves,ite_eq_right different.symm,ite_true]
  split_ifs <;> nlinarith only [sq_nonneg (Y u)]

lemma outer_cost (Y : Fin n→ℝ) (t u : Fin n) (moves : u≠t) :
    ‖marker Y u-marker Y t‖^2=(Y u)^2+(Y t)^2 := by
  rw [norm_sub_sq_real]
  have p (i : Fin n) : ‖marker Y i‖^2=(Y i)^2:=by
    simpa [real_inner_self_eq_norm_sq] using marker_read Y i i
  rw [p,p,marker_read,ite_eq_right moves];ring

lemma raw_clearance (A : Fin n→ℝ) {Γ : ℝ} (g : 0≤Γ) (s t u : Fin n)
    (pos : ∀ i,0<A i) (different : s≠t) (moves : u≠t) :
    let Y:=fun i=>Real.sqrt (A i*Γ)
    let pilot:=(A t)⁻¹ • (marker Y u-marker Y t)
    Γ≤⟪pilot,marker Y s⟫-⟪pilot,marker Y t⟫ := by
  dsimp
  rw [real_inner_smul_left,real_inner_smul_left,←mul_sub]
  have h:=outer_clearance (fun i=>Real.sqrt (A i*Γ)) s t u different moves

  rw [Real.sq_sqrt (mul_nonneg (pos _).le g)] at h
  calc
    _ = (A t)⁻¹*(A t*Γ) := by field_simp [(pos t).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (pos _).le)

lemma raw_cost (A : Fin n→ℝ) {Γ : ℝ} (g : 0≤Γ) (t u : Fin n)
    (pos : ∀ i,0<A i) (moves : u≠t) :
    let Y:=fun i=>Real.sqrt (A i*Γ)
    ‖(A t)⁻¹ • (marker Y u-marker Y t)‖^2=Γ/(A t)*(1+A u/A t) := by
  dsimp
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,outer_cost _ _ _ moves]
  rw [Real.sq_sqrt (mul_nonneg (pos _).le g),Real.sq_sqrt (mul_nonneg (pos _).le g)]
  field_simp [(pos t).ne'];ring
end
end LogisticRenewal.Rolling
