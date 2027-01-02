import LongTails.Proofs.MeanLogisticFamily
import LongTails.Proofs.MeanLogisticOscillation

open LongTails.Setups.SeparableLogisticLossGDExpectation
open LongTails.Proofs.SeparableLogisticRareDynamics (softplus)
open scoped RealInnerProductSpace
open Real

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params}

namespace Family

variable (D : Family p) (B : ℝ) (w : Point p)

def X := p.γ * D.f.coord w 0 / B
def Y := p.R * D.f.coord w 1 / (B*D.G.m*D.a)
def Z := √3 * p.γ * D.f.coord w 2 / B
def U := D.b * p.R * D.f.coord w 3 / B
def H := 2 * D.X B w / D.k

lemma scores (bp : 0 < B) :
    ⟪w,D.A⟫ = B*(2*D.X B w + D.k*D.Y B w) ∧
    ⟪w,D.C⟫ = B*(2*D.X B w - D.k*D.Y B w) ∧
    ⟪w,D.rare⟫ = B*(-D.X B w + D.Z B w) ∧
    ⟪w,D.launch⟫ = B*(2*D.X B w - D.q*D.k*D.Y B w + D.U B w) := by
  have ap : 0 < D.a := by linarith [D.low]
  have mp := D.freq.1
  simp only [A, C, rare, launch, Frame.score, X, Y, Z, U, k]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

def P := sigmoid (-⟪w,D.A⟫)
def Q := sigmoid (-⟪w,D.C⟫)
def W := sigmoid (-⟪w,D.rare⟫)
def V := sigmoid (-⟪w,D.launch⟫)

lemma value : loss D.rows w =
    D.G.m*softplus ⟪w,D.A⟫ + D.G.m*softplus ⟪w,D.C⟫ +
    D.G.α*softplus ⟪w,D.rare⟫ + D.G.β*softplus ⟪w,D.launch⟫ :=
  D.G.average _ _ _ _ (fun v => softplus ⟪w,v⟫)

lemma coords (η : ℝ) (j : Fin 4) :
    D.f.coord (step D.rows η w) j = D.f.coord w j +
      η * (D.G.m * (D.P w * D.f.coord D.A j) + D.G.m * (D.Q w * D.f.coord D.C j) +
      D.G.α * (D.W w * D.f.coord D.rare j) + D.G.β * (D.V w * D.f.coord D.launch j)) := by
  rw [Frame.step_coord]
  exact congrArg (fun x => D.f.coord w j + η*x) (D.G.average _ _ _ _
    (fun v => sigmoid (-⟪w,v⟫) * D.f.coord v j))

variable {B w} {η : ℝ}

lemma moveX (rp : 0 < p.R) (bp : 0 < B) (eq : B = η*p.R^2) :
    D.X B (step D.rows η w) = D.X B w + (p.γ/p.R)^2 *
      (2*D.G.m*(D.P w + D.Q w) - D.G.α*D.W w + 2*D.G.β*D.V w) := by
  have ep : η ≠ 0 := by intro h; rw [h, zero_mul] at eq; linarith
  unfold X
  rw [D.coords, eq]
  simp [A, C, rare, launch, Frame.eval]
  field_simp
  ring

lemma moveZ (rp : 0 < p.R) (bp : 0 < B) (eq : B = η*p.R^2) :
    D.Z B (step D.rows η w) = D.Z B w + 3*(p.γ/p.R)^2*D.G.α*D.W w := by
  have ep : η ≠ 0 := by intro h; rw [h, zero_mul] at eq; linarith
  unfold Z
  rw [D.coords, eq]
  simp [A, C, rare, launch, Frame.eval]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

lemma moveU (rp : 0 < p.R) (bp : 0 < B) (eq : B = η*p.R^2) :
    D.U B (step D.rows η w) = D.U B w + D.b^2*D.G.β*D.V w := by
  have ep : η ≠ 0 := by intro h; rw [h, zero_mul] at eq; linarith
  unfold U
  rw [D.coords, eq]
  simp [A, C, rare, launch, Frame.eval]
  field_simp

lemma moveY (rp : 0 < p.R) (bp : 0 < B) (eq : B = η*p.R^2) :
    D.Y B (step D.rows η w) = swing (B*D.k) (D.H B w) (D.Y B w) + -(D.c * D.V w) := by
  have ep : η ≠ 0 := by intro h; rw [h, zero_mul] at eq; linarith
  have ap : 0 < D.a := by linarith [D.low]
  have mp := D.freq.1
  have lp := D.freq.2.2.1
  have kp : 0 < D.k := by linarith [D.k_bounds.1]
  have hs := D.scores B w bp
  have h1 : B*D.k*(D.H B w + D.Y B w) = ⟪w,D.A⟫ := by
    rw [hs.1]; unfold H; field_simp
  have h2 : B*D.k*(D.H B w - D.Y B w) = ⟪w,D.C⟫ := by
    rw [hs.2.1]; unfold H; field_simp
  rw [swing, h1, h2, ← P, ← Q]
  unfold Y
  rw [D.coords, eq]
  simp [A, C, rare, launch, Frame.eval, q]
  field_simp
  ring

end Family

end

end LongTails.Proofs.MeanLogistic
