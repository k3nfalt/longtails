import LongTails.Template
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

open Matrix OracleTemplate MeasureTheory

namespace LongTails.Setups.AdaptiveNormMixture

noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

structure Geometry (d : ℕ) (c : ℝ) where
  N : Seminorm ℝ (Vec d)
  definite : ∀ x, N x = 0 → x = 0
  compact : IsCompact {x | N x ≤ 1}
  ψ : Vec d → ℝ
  cont : ContinuousOn ψ {x | N x ≤ 1}
  origin : ψ 0 = 0
  range : ∀ x, N x ≤ 1 → 0 ≤ ψ x ∧ ψ x ≤ c
  strong : ∀ x y, N x ≤ 1 → N y ≤ 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ψ ((1 - t) • x + t • y) ≤
      (1 - t) * ψ x + t * ψ y - t * (1 - t) * N (x - y) ^ 2 / 2

def dual {d : ℕ} {c : ℝ} (H : Geometry d c) (v : Vec d) :=
  sSup ((fun x => v ⬝ᵥ x) '' {x | H.N x ≤ 1})

structure Public where
  d : ℕ
  k : ℕ
  c : Fin k → ℝ
  H : (i : Fin k) → Geometry d (c i)
  ε : ℝ
  R : ℝ

structure Params extends Public where
  L : Fin k → ℝ
  a : Fin k → ℝ
  r : Fin k → ℝ
  ρ : ℝ
  B : ℝ
  J : ℝ

def Valid (p : Params) : Prop :=
  0 < p.k ∧ 0 < p.ε ∧ 0 < p.R ∧ 0 ≤ p.ρ ∧ 0 ≤ p.B ∧ 0 ≤ p.J ∧
  ∀ i, 0 < p.L i ∧ 0 ≤ p.r i

def Extra (p : Params) (f : Vec p.d → ℝ) (g : Vec p.d → Vec p.d) (u : Vec p.d) : Prop :=
  u = 0 ∨ (u ⬝ᵥ u ≤ p.R ^ 2 ∧
    (∃ P : Mat p.d, P.PosSemidef ∧ Real.log (1 + P).det ≤ p.J ∧
      ∀ x v, f (x + v) ≤ f x + g x ⬝ᵥ v + p.ρ * (v ⬝ᵥ v + v ⬝ᵥ (P *ᵥ v)) / 2) ∧
    ∀ x (s : ℝ), f (x + s • u) ≤ f x + s * (g x ⬝ᵥ u) + p.B * s ^ 2 / 2)

structure Model (p : Params) (f : Vec p.d → ℝ) (g : Vec p.d → Vec p.d)
    (U : Vec p.d) : Prop where
  minimum : ∀ x, f U ≤ f x
  tangent : ∀ x y, f x + g x ⬝ᵥ (y - x) ≤ f y
  smooth : ∀ i x v, f (x + v) ≤ f x + g x ⬝ᵥ v + p.L i * (p.H i).N v ^ 2 / 2
  initial : ∀ i, dual (p.H i) (g 0) = p.a i
  split : ∃ u, ∃ z : Fin p.k → Vec p.d, U = u + ∑ i, z i ∧ Extra p f g u ∧
    ∀ i, (p.H i).N (z i) ≤ p.r i

abbrev spec : Setup where
  Params := Params
  Public := Public
  Instance p := Vec p.d → ℝ
  Query p := Vec p.d
  Reply p := Vec p.d
  Output p := Vec p.d
  publicInput := Params.toPublic
  valid := Valid
  admissible p f oracle :=
    ∃ g U, Model p f g U ∧ ∀ k seed x, oracle.answer k (0, x) seed = g x
  successful p f output P :=
    ∃ U, (∀ x, f U ≤ f x) ∧ ∀ᵐ ω ∂(P : Measure _), f (output ω) - f U ≤ p.ε

end

end LongTails.Setups.AdaptiveNormMixture
