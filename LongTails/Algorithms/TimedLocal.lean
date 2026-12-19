import LongTails.Setups.TimedPairedGradients
import LongTails.Algorithms.DistributedQuantization
import LongTails.Algorithms.Clipping
import Mathlib.Analysis.SpecialFunctions.Log.Base

open DistributedTemplate LongTails.Setups.TimedPairedGradients

namespace LongTails.Algorithms.TimedLocal

open DistributedQuantization

noncomputable section

def mass (K i : ℕ) : ℝ := (i : ℝ)^2 / (K : ℝ)^2

def weight (K i : ℕ) : ℝ := (2 * (i : ℝ) + 1) / (K : ℝ)^2

def height (t : ℕ) : ℝ := t + 2

def speed (q : ℝ) (t : ℕ) : ℝ := 2 * q * height t

def anchor (q : ℝ) (t : ℕ) : ℝ := q * t * height t

def scale (q : ℝ) (t : ℕ) : ℝ := q * (height t)^2

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mix (t : ℕ) (z v : E) : E := (height t)⁻¹ • ((t : ℝ) • z + (2 : ℝ) • v)

def mean (K i : ℕ) (w u : E) : E :=
  (mass K (i+1))⁻¹ • (mass K i • w + weight K i • u)

def point (K t i : ℕ) (z : E) (s : E × E) : E := mix t z (mean K i s.2 s.1)

def move (D q : ℝ) (K t i : ℕ) (v : E) (s : E × E) (g : E) : E × E :=
  let l := weight K i
  let y := OracleTemplate.clip D ((1+l)⁻¹ • (s.1 + l • v - (l * speed q t) • g))
  (y, mean K i s.2 y)

def finish (t : ℕ) (z : E) (s : E × E) : E × E :=
  (mix t z s.2, (2 : ℝ)⁻¹ • (s.1 + s.2))

def plan (D q : ℝ) (K t : ℕ) (z v c a : E) : (n : ℕ) → ℕ → E × E → Policy E n
  | 0, _, s => .done (finish t z s)
  | n+1, i, s =>
    .pair (point K t i z s) c fun gx gc =>
      plan D q K t z v c a n (i+1) (move D q K t i v s (gx - gc + a))

end

def tolerance (p : Params) := p.ε / (64*p.D)

def radius (p : Params) := 4*(p.L+p.S)*p.D + 4*p.σ^2/tolerance p + tolerance p

def width (p : Params) :=
  17 + ⌈Real.logb 2 (((p.d : ℝ)+1) * (1 + (p.L+p.S)*p.D^2/p.ε + (p.σ*p.D/p.ε)^2))⌉₊

def payload (p : Params) : ℕ := p.d * width p + clockBits

def depth (p : Params) := ⌊p.b * payload p / p.h⌋₊ + 1

def epochs (p : Params) (K : ℕ) :=
  ⌈16 * Real.sqrt (p.L/p.ε) * p.D / K +
    32 * Real.sqrt (p.S / (p.ε * Real.sqrt K)) * p.D +
    512 * (p.σ*p.D/p.ε)^2 / (p.m * (K : ℝ))⌉₊

def factor (p : Params) (R : ℕ) : ℝ := 4*p.D^2 / ((R : ℝ)^2*p.ε)

def spacing (p : Params) : ℝ := tolerance p / (2*((p.d : ℝ)+1))

def down (p : Params) : ℝ := p.D * spacing p / radius p

def send (p : Params) (a : ℝ) (x : Point p) := message p.d (width p) a x

def read (p : Params) (a : ℝ) (bits : List Bool) :=
  receive p.d (width p) a (bits.take (p.d * width p))

def center (p : Params) (x : Point p) : Point p :=
  OracleTemplate.clip p.D (read p (down p) (send p (down p) x))

def encodeMean (p : Params) (x : Point p) := send p (spacing p) (OracleTemplate.clip (radius p) x)

def decodeMean (p : Params) (x : Point p) := read p (spacing p) (encodeMean p x)

def pool (p : Params) (x : ℕ → Point p) :=
  (p.m : ℝ)⁻¹ • ∑ i ∈ Finset.range p.m, x i

def batch (p : Params) (K : ℕ) (g : Point p → p.Ω → Point p)
    (c : Point p) (ξ : ℕ → p.Ω) :=
  (K : ℝ)⁻¹ • ∑ j ∈ Finset.range K, g c (ξ j)

def estimate (p : Params) (K : ℕ) (g : Point p → p.Ω → Point p)
    (c : Point p) (ξ : ℕ → ℕ → p.Ω) :=
  pool p fun i => decodeMean p (batch p K g c (ξ (i+1)))

def epoch (p : Params) (K : ℕ) (q : ℝ) (g : Point p → p.Ω → Point p)
    (t : ℕ) (s : Value p) (ξ ζ : ℕ → ℕ → p.Ω) : Value p :=
  let c := center p (mix t s.1 s.2)
  runPairs g (plan p.D q K t s.1 s.2 c (estimate p K g c ξ) K 0 (s.2, s.2)) (ζ 0)

def train (p : Params) (K : ℕ) (q : ℝ) (g : Point p → p.Ω → Point p) :
    ℕ → ℕ → Value p → Samples p → Value p
  | 0, _, s, _ => s
  | n+1, t, s, ξ => train p K q g n (t+1) (epoch p K q g t s (ξ 0) (ξ 1)) (fun i => ξ (i+2))

def output (p : Params) (g : Point p → p.Ω → Point p) (ξ : Samples p) : Point p :=
  let K := depth p
  let R := epochs p K
  (train p K (factor p R) g R 0 (0, 0) ξ).1

end

end LongTails.Algorithms.TimedLocal
