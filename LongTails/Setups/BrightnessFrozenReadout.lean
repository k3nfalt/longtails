import LongTails.Setups.BrightnessScaledTwoTap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.BrightnessFrozenReadout

open TwoSampleQuadraticPerceptron (Features)

structure Input where
  d : ℕ
  n : ℕ+
  start : ℝ × Features d

structure Rows (u : Input) where
  dc : Fin u.n → ℝ
  detail : Fin u.n → Features u.d

noncomputable def score {u : Input} (X : Rows u) (w : ℝ × Features u.d) (i : Fin u.n) : ℝ :=
  X.dc i * w.1 + ⟪w.2,X.detail i⟫

noncomputable def vote (m : ℝ) : ℝ := 1 / (1 + Real.exp m)

noncomputable def mean {n : ℕ+} (x : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i, x i

def fits {u : Input} (X : Rows u) (w : ℝ × Features u.d) : Prop := ∀ i, 0 < score X w i

noncomputable def answer {u : Input} (X : Rows u) (w : ℝ × Features u.d) :
    (ℝ × Features u.d) × Bool := by
  classical
  let g := fun i => vote (score X w i)
  exact ((mean (fun i => X.dc i * g i),
    (u.n : ℝ)⁻¹ • ∑ i, g i • X.detail i), decide (fits X w))

structure RawParams where
  d : ℕ
  n : ℕ+
  R : ℝ
  t : ℝ
  w : Features d
  dc : Fin n → ℝ
  z : Fin n → Features d
  m : ℝ
  D : ℝ
  H : ℝ
  window : ℕ
  debt : ℝ

@[reducible] noncomputable def RawParams.input (p : RawParams) : Input := ⟨p.d,p.n,(p.t / p.R,p.w)⟩

noncomputable def RawParams.rows (p : RawParams) : Rows p.input := ⟨fun i => p.R*p.dc i,p.z⟩

noncomputable def RawParams.b (p : RawParams) : ℝ :=
  mean (fun i => p.dc i * vote (p.t*p.dc i+⟪p.w,p.z i⟫))

noncomputable def RawParams.positive (p : RawParams) : ℝ :=
  mean (fun i => if 0 < p.dc i then p.dc i else 0)

noncomputable def RawParams.negative (p : RawParams) : ℝ :=
  mean (fun i => if p.dc i < 0 then p.dc i else 0)

noncomputable def RawParams.period (p : RawParams) : ℝ := p.positive - p.negative

noncomputable def RawParams.phase (p : RawParams) (k : ℕ) : AddCircle p.period :=
  (p.b : AddCircle p.period) + k • (p.positive : AddCircle p.period)

noncomputable def RawParams.δ (p : RawParams) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (p.window + 1) => ‖p.phase j‖)

noncomputable def RawParams.threshold (p : RawParams) : ℝ :=
  16 * (1+|p.t| * p.D+p.H*‖p.w‖) / (p.m*p.δ)

structure RawConditions (p : RawParams) : Prop where
  scale : 1 ≤ Real.log p.R
  positiveScale : 0 < p.R
  minPos : 0 < p.m
  gapPos : 0 < p.δ
  detailPos : 0 < p.H
  debtPos : 0 < p.debt
  minDC : ∀ i, p.dc i ≠ 0 → p.m ≤ |p.dc i|
  maxDC : ∀ i, |p.dc i| ≤ p.D
  detail : ∀ i, ‖p.z i‖ ≤ p.H
  signs : ∃ i j, 0 < p.dc i ∧ p.dc j < 0
  balanced : ∃ (i j : Fin p.n) (a : ℝ),
    0 ≤ a ∧ a ≤ 1 ∧ a*p.dc i+(1-a)*p.dc j=0 ∧
    a*⟪p.w,p.z i⟫+(1-a)*⟪p.w,p.z j⟫ ≤ -p.debt
  size : 16*p.D*(1+p.m*p.δ/(8*p.H^2)) ≤ p.δ*p.R^2

open ManySampleConvolutionalPerceptron (Space axis)
open TwoSampleQuadraticPerceptron (shift)
open BrightnessScaledTwoTap (centered)
open MeasureTheory

structure Cohort where
  d : ℕ+
  n : ℕ+
  x : Fin n → Features d
  i : Fin n
  j : Fin n
  weight : ℝ
  D : ℝ
  J : ℝ
  μ : ℝ
  γ : ℝ
  m : ℝ
  H : ℝ

noncomputable def Cohort.dc (X : Cohort) (i : Fin X.n) := ⟪axis X.d,X.x i⟫

noncomputable def Cohort.z (X : Cohort) (i : Fin X.n) := centered (X.x i)

noncomputable def Cohort.detailScore (X : Cohort) (s : Space X.d) (i : Fin X.n) : ℝ :=
  s.1.1 * ⟪X.z i,s.2⟫ + s.1.2 * ⟪shift (X.z i),s.2⟫

noncomputable def Cohort.debt (X : Cohort) (s : Space X.d) : ℝ :=
  -(X.weight * X.detailScore s X.i + (1-X.weight) * X.detailScore s X.j)

noncomputable def Cohort.region (X : Cohort) : Set (Space X.d) :=
  {s | ‖s‖ < 4 ∧ s.1.1 + s.1.2 ≠ 0 ∧ s.1.1 - s.1.2 ≠ 0 ∧ 0 < X.debt s}

noncomputable def Cohort.law (X : Cohort) : Measure (Space X.d) :=
  ProbabilityTheory.cond volume X.region

@[reducible] noncomputable def Cohort.joint (X : Cohort) (s : Space X.d) (R : ℝ) :
    BrightnessScaledTwoTap.Params :=
  ⟨X.d,X.n,R,X.D,X.μ,X.J,X.γ,(s.1.1+s.1.2)/Real.sqrt 2,
    (s.1.1-s.1.2)/Real.sqrt 2,s.2⟩

noncomputable def reverseShift {d : ℕ} (v : Features d) : Features d :=
  WithLp.toLp 2 fun i => v (finRotate d i)

noncomputable def Cohort.raw (X : Cohort) (s : Space X.d) (R : ℝ) (T : ℕ) : RawParams :=
  ⟨X.d,X.n,R,(s.1.1+s.1.2)*⟪axis X.d,s.2⟫,
    s.1.1 • centered s.2 + s.1.2 • reverseShift (centered s.2),X.dc,X.z,
    X.m,X.D,X.H,T,X.debt s⟩

structure Cohort.Regular (X : Cohort) : Prop where
  geometry : BrightnessScaledTwoTap.Geometry (X.joint 0 1) X.x
  mass : 0 < X.μ
  margin : 0 < X.γ
  brightness : 0 < X.D
  spatial : 0 < X.J
  lower : 0 < X.m
  radius : 0 < X.H
  minDC : ∀ i, X.dc i ≠ 0 → X.m ≤ |X.dc i|
  detail : ∀ i, ‖X.z i‖ ≤ X.H
  pos : 0 < X.dc X.i
  neg : X.dc X.j < 0
  weight : X.weight ∈ Set.Icc 0 1
  balance : X.weight * X.dc X.i + (1-X.weight) * X.dc X.j = 0

noncomputable def window (a R : ℝ) : ℕ := ⌊R/(Real.log R)^a⌋₊


def gain {d : ℕ} (s : Space d) := s.1.1 + s.1.2

noncomputable def filtered (X : Cohort) (s : Space X.d) (i : Fin X.n) : Features X.d :=
  (gain s)⁻¹ • (s.1.1 • X.z i + s.1.2 • shift (X.z i))

@[reducible] noncomputable def coordinates (X : Cohort) (s : Space X.d) (R : ℝ) (K : ℕ) (debt : ℝ) :
    RawParams :=
  ⟨X.d,X.n,R,gain s * ⟪axis X.d,s.2⟫,gain s • centered s.2,X.dc,filtered X s,
    X.m,X.D,1 + Finset.univ.sup' Finset.univ_nonempty (fun i => ‖filtered X s i‖),K,debt⟩

def update {d : ℕ} (θ : Space d) (η : ℝ) (r : BrightnessScaledTwoTap.Reply d) : Space d :=
  if r.fitted then θ else (θ.1, θ.2 + η • r.descent.2)

def usesRate (p : BrightnessScaledTwoTap.Params) (η : ℝ)
    (A : Algorithm (Space p.d) (BrightnessScaledTwoTap.Reply p.d) (Space p.d)) : Prop :=
  ∃ (point : A.State → Space p.d),
    (∀ seed, point (A.initial seed) = BrightnessScaledTwoTap.start p) ∧
    (∀ s, A.query s = (0,point s)) ∧
    (∀ s r, point (A.update s r) = update (point s) η r) ∧ ∀ s, A.output s = point s

def frozen (p : BrightnessScaledTwoTap.Params)
    (A : Algorithm (Space p.d) (BrightnessScaledTwoTap.Reply p.d) (Space p.d)) : Prop :=
  ∃ η > 0, usesRate p η A

structure Params where
  X : Cohort
  s : Space X.d
  R : ℝ
  a : ℝ
  debt : ℝ

noncomputable def Params.normalized (p : Params) :=
  coordinates p.X p.s p.R (window p.a p.R) p.debt

noncomputable def spec : Setup where
  Params := Params
  Public := BrightnessScaledTwoTap.Params
  publicInput p := p.X.joint p.s p.R
  valid p := p.X.Regular ∧ gain p.s ≠ 0 ∧ 1 < p.a ∧
    let r := p.normalized
    RawConditions r ∧ r.window*r.H^2 ≤ r.R^2*(r.m*r.δ/8) ∧
      r.window*(r.threshold*Real.log r.R)*r.H^2 ≤ r.R^2*r.debt
  Instance := BrightnessScaledTwoTap.Images
  Query p := Space p.d
  Reply p := BrightnessScaledTwoTap.Reply p.d
  Output p := Space p.d
  admissible p x o := x = p.X.x ∧ ∀ h q ξ,
    o.answer h q ξ = BrightnessScaledTwoTap.answer (p.X.joint p.s p.R) x q.2
  successful p x out law := ∀ᵐ ξ ∂(law : Measure _),
    BrightnessScaledTwoTap.Fitted (p.X.joint p.s p.R) x (out ξ)
  allowedAlgorithm := frozen

end LongTails.Setups.BrightnessFrozenReadout
