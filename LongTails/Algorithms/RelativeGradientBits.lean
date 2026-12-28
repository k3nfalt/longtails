import LongTails.Setups.RelativeGradientBits
import LongTails.Algorithms.QuantizedGd

open OracleTemplate

namespace LongTails.Algorithms.RelativeGradientBits

open LongTails.Setups.RelativeGradientBits

noncomputable def test (p : Params) (v : ℝ × Point p) : Word p :=
  if ‖v.2‖ ≤ p.ε then ⟨0, Nat.two_pow_pos _⟩ else ⟨2 ^ p.B - 1, by have := Nat.two_pow_pos p.B; omega⟩

noncomputable def checked (p : Params) : Algorithm (Query p) (Reply p) (Point p) where
  State := Point p
  initial _ := p.x0
  query x := (0, x, fun _ => test p)
  update x r := if r.2.val = 0 then x else x - p.L⁻¹ • r.1.1
  output x := x

noncomputable def coded (p : Params) : Algorithm (Query p) (Reply p) (Point p) where
  State := (QuantizedGd.quantizedGd p.toParams).State
  initial _ := (QuantizedGd.quantizedGd p.toParams).initial ()
  query s :=
    let q := (QuantizedGd.quantizedGd p.toParams).query s
    (0, q.2.1, fun _ => q.2.2)
  update s r := (QuantizedGd.quantizedGd p.toParams).update s r.2
  output := (QuantizedGd.quantizedGd p.toParams).output

noncomputable def solver (p : Params) : Algorithm (Query p) (Reply p) (Point p) :=
  if ⌈3 * p.L * p.Δ / (p.ρ * p.ε ^ 2)⌉₊ ≤
      ⌈5 * (p.d : ℝ) / p.B⌉₊ * ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊ then checked p else coded p

end LongTails.Algorithms.RelativeGradientBits
