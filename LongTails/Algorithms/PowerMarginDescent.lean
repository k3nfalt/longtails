import LongTails.Algorithms.PowerMarginSearch

section

open LongTails.Algorithms.PowerMarginSearch

namespace LongTails.Algorithms.PowerMarginWalk

open Trial

variable {Q X Y : Type} [MeasurableSpace Q]

def limit (fail : Y) (k : X → ℕ → Trial Q Y) : Trial Q X → ℕ → Trial Q Y
  | done x, n => k x n
  | coin t l, n => coin t fun b => limit fail k (l b) n
  | ask _ _ _, 0 => done fail
  | ask q h l, n+1 => ask q h fun b => limit fail k (l b) n

def walk (step : X → Trial Q X) : (s : ℕ) → ℕ → X → Trial Q (Fin (s+1) → X)
  | 0, _, x => done fun _ => x
  | s+1, n, x => limit (fun _ => x)
      (fun y m => (walk step s m y).map (Fin.cons x)) (step x) n

def copies (u : Trial Q X) : (n : ℕ) → Trial Q (Fin n → X)
  | 0 => done Fin.elim0
  | n+1 => u.bind fun x => (copies u n).map (Fin.cons x)

def fold (compare : X → X → Trial Q X) :
    {n : ℕ} → (Fin n → X) → X → Trial Q X
  | 0, _, x => done x
  | _+1, row, x => (compare x (row 0)).bind (fun y => fold compare (fun i => row i.succ) y)

end LongTails.Algorithms.PowerMarginWalk

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginWalk
open LongTails.Algorithms.PowerMarginStep LongTails.Algorithms.DuelingReferenceDescent
open LongTails.Setups.StronglyConvexDueling (Ball)

namespace LongTails.Algorithms.PowerMarginChampion

variable {d : ℕ} {X Q : Type} [MeasurableSpace Q]

noncomputable def partialStep (r : ℝ) (x y : Ball d) : Ball d :=
  retract ((1-r) • x.val + r • y.val)

noncomputable def contest (r t : ℝ) (n : ℕ) (x y : Ball d) : Trial (Pair d) (Ball d) :=
  let z := partialStep r x y
  (average (duel x z) n).map (fun a => if t < a then z else x)

def sweep {n : ℕ} (cmp : X → X → Trial Q X) (u : Trial Q (Fin n → X)) (x : X) : Trial Q X :=
  u.bind (fun row => fold cmp row x)

def repeatStep (step : X → Trial Q X) (x : X) : ℕ → Trial Q X
  | 0 => .done x
  | n+1 => (repeatStep step x n).bind step

end LongTails.Algorithms.PowerMarginChampion

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginWalk
open LongTails.Algorithms.PowerMarginStep LongTails.Algorithms.PowerMarginChampion
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open OracleTemplate

namespace LongTails.Algorithms.PowerMarginDescent

variable {d : ℕ}

structure Tune where
  L : ℕ
  K : ℕ
  M : ℕ
  N : ℕ
  S : ℕ
  C : ℕ
  σ : ℝ
  η : ℝ
  R : ℝ
  s : ℝ
  r : ℝ
  t : ℝ
  n : ℕ
  J : ℕ

noncomputable def advance (u : Tune) (x : Point d) : Trial (Pair d) (Point d) :=
  searchStep u.L u.K u.σ u.η (schedule u.N u.M) (cutoff u.s u.M) u.M (clip u.R) (clip u.R x)

noncomputable def candidates (d : ℕ) (u : Tune) : Trial (Pair d) (Fin (u.S+1) → Ball d) :=
  (walk (advance u) u.S u.C (0 : Point d)).map (fun row i => retract (clip u.R (row i)))

noncomputable def search (d : ℕ) (u : Tune) : Trial (Pair d) (Ball d) :=
  repeatStep (sweep (contest u.r u.t u.n) (candidates d u)) (retract 0) u.J

end LongTails.Algorithms.PowerMarginDescent

end

section

open Real OracleTemplate
open LongTails.Setups.StronglyConvexDueling (Ball Point)
open LongTails.Setups.PowerMarginConvex
open LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginDescent
open LongTails.Algorithms.DuelingReferenceDescent (retract)

namespace LongTails.Algorithms.PowerMarginParameters

noncomputable def levels (d : ℕ) (G a : ℝ) : ℕ :=
  ⌈256 + log (d*G/a)⌉₊

noncomputable def resolution (G a : ℝ) (L : ℕ) (A : ℝ) : ℕ :=
  ⌈log (4*G*L*A/a) / log 2⌉₊

noncomputable def build (p : Params) (a A : ℝ) (L M : ℕ) : Tune :=
  let J : ℝ := 2^M
  let r := min 1 (p.ρ/(2*p.G))
  let σ := min a p.ρ / (p.G*A)
  let h := σ*a/A
  let s := p.κ * min ((J*h)^p.β) (J*h^p.β)/4
  let t := p.κ * (r*a)^p.β/4
  let m := 4096*J
  let V : ℕ := (M+1)*4^M
  let S := 262144*V
  let N := ⌈8*log (24*(M+1:ℝ)*J)/s^2⌉₊
  { L, K := ⌈A*m^2*√p.d⌉₊, M, N, S, C := 1048576*V*(M+1)*N, σ,
    η := 1/(360*A*(M+1:ℝ)*J), R := 1-a/p.G, s, r, t,
    n := ⌈8*log (4*(S+1:ℝ)*p.G/(r*a))/t^2⌉₊,
    J := ⌈2*log (2*p.G/a)/r⌉₊ }

noncomputable def tune (p : Params) : Tune :=
  let a := p.ε/16
  let L := levels p.d p.G a
  let A := 128*√p.d*L
  build p a A L (resolution p.G a L A)

noncomputable def plan (p : Params) : PowerMarginSearch.Trial (Pair p.d) (Ball p.d) :=
  if (p.G:ℝ) ≤ p.ε then .done (retract 0) else search p.d (tune p)

end LongTails.Algorithms.PowerMarginParameters

end
