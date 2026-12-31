import LongTails.Setups.PowerMarginConvex
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.UnitInterval
import LongTails.Proofs.PowerMarginVariance
import Mathlib.Data.ZMod.ValMinAbs
import LongTails.Algorithms.DuelingReferenceDescent

section

open MeasureTheory OracleTemplate
open scoped unitInterval

namespace LongTails.Algorithms.PowerMarginSearch

inductive Trial (Q : Type) [MeasurableSpace Q] (X : Type) where
  | done (x : X)
  | coin (t : I) (k : Bool → Trial Q X)
  | ask (q : I → Q) (hq : Measurable q) (k : Bool → Trial Q X)

namespace Trial

variable {Q X Y : Type} [MeasurableSpace Q]

def bind (k : X → Trial Q Y) : Trial Q X → Trial Q Y
  | done x => k x
  | coin t l => coin t (fun b => bind k (l b))
  | ask q h l => ask q h (fun b => bind k (l b))

def map (k : X → Y) (u : Trial Q X) := u.bind (fun x => done (k x))

def cut (x : X) : Trial Q X → ℕ → Trial Q X
  | done y, _ => done y
  | coin t l, n => coin t (fun b => cut x (l b) n)
  | ask _ _ _, 0 => done x
  | ask q h l, n+1 => ask q h (fun b => cut x (l b) n)

def depth : Trial Q X → ℕ
  | done _ => 0
  | coin _ k => max (depth (k true)) (depth (k false))
  | ask _ _ k => max (depth (k true)) (depth (k false)) + 1

def tail (s : ℕ → I) (i : ℕ) := s (i+1)

noncomputable def start : Trial Q X → (ℕ → I) → Trial Q X × (ℕ → I)
  | done x, s => (done x,s)
  | ask q h k, s => (ask q h k,s)
  | coin t k, s => start (k (decide (s 0 ≤ t))) (tail s)

noncomputable def next (z : Trial Q X × (ℕ → I)) (b : Bool) : Trial Q X × (ℕ → I) :=
  match z.1 with
  | ask _ _ k => start (k b) (tail z.2)
  | _ => z

def output (fallback : X) (z : Trial Q X × (ℕ → I)) : X :=
  match z.1 with
  | done x => x
  | _ => fallback

noncomputable def algorithm (u : Trial Q X) (q₀ : Q) (x₀ : X) : Algorithm Q Bool X where
  Seed := ℕ → I
  law := ⟨Measure.infinitePi fun _ : ℕ => (volume : Measure I),inferInstance⟩
  State := Trial Q X × (ℕ → I)
  initial := u.start
  query z := (0,match z.1 with
    | ask q _ _ => q (z.2 0)
    | _ => q₀)
  update := next
  output := output x₀

noncomputable def toss (t : I) : Trial Q Bool := coin t done

noncomputable def query (q : Q) : Trial Q Bool := ask (fun _ => q) measurable_const done

end Trial

variable {Q X : Type} [MeasurableSpace Q]

noncomputable def mass (w : X → ℝ) (s : List X) := (s.map w).sum

noncomputable def pick (w : X → ℝ) (x₀ : X) : List X → Trial Q X
  | [] => .done x₀
  | x :: s =>
    if h : w x / mass w (x :: s) ∈ I then
      .coin ⟨_,h⟩ (fun b => if b then .done x else pick w x₀ s)
    else .done x₀

noncomputable def draw [Fintype X] (w : X → ℝ) (x₀ : X) : Trial Q X :=
  pick w x₀ Finset.univ.toList

noncomputable def vote (q r : I → Q) (hq : Measurable q) (hr : Measurable r) : Trial Q ℝ :=
  let v := LongTails.Setups.StronglyConvexDueling.score
  .coin ⟨1/2,by constructor <;> norm_num⟩ (fun b =>
    if b then .ask q hq (fun y => .done (v y)) else .ask r hr (fun y => .done (-v y)))

noncomputable def total (u : Trial Q ℝ) : ℕ → Trial Q ℝ
  | 0 => .done 0
  | n+1 => u.bind (fun x => (total u n).map (fun y => x+y))

noncomputable def average (u : Trial Q ℝ) (n : ℕ) : Trial Q ℝ :=
  (total u n).map (fun x => x/n)

end LongTails.Algorithms.PowerMarginSearch

end

section

namespace LongTails.Algorithms.PowerMarginRank

open PowerMarginSearch Trial

variable {Q : Type} [MeasurableSpace Q]

noncomputable def resolve (t : ℝ) (v : Trial Q ℝ) (z : ℝ) : Trial Q ℝ :=
  if t < z then done 1 else if z < -t then done (-1) else v

noncomputable def retry (v : Trial Q ℝ) : Trial Q ℝ :=
  coin ⟨1/2,by constructor <;> norm_num⟩ (fun b =>
    if b then v.map (fun x => 2*x) else done 0)

noncomputable def rank (u : Trial Q ℝ) (n : ℕ → ℕ) (t : ℕ → ℝ) : ℕ → Trial Q ℝ
  | 0 => (average u (n 0)).bind (resolve (t 0) (done 0))
  | j+1 => (average u (n (j+1))).bind (resolve (t (j+1)) (retry (rank u n t j)))

end LongTails.Algorithms.PowerMarginRank

end

section

open LongTails.Setups.StronglyConvexDueling (Point)
open LongTails.Proofs.PowerMarginVariance

namespace LongTails.Algorithms.PowerMarginProbes

abbrev Axis (L K : ℕ) := ZMod (2*(L*K)+1)
abbrev Grid (d L K : ℕ) := Fin d → Axis L K

variable {d L K : ℕ}

noncomputable def coord (x : Axis L K) : ℝ := x.valMinAbs / (K:ℝ)

noncomputable def vec (x : Grid d L K) : Point d := WithLp.toLp 2 (fun i => coord (x i))

noncomputable def raw (x : Axis L K) : ℝ := Real.exp (-(coord x)^2/2)

noncomputable def weight (x : Axis L K) : ℝ := raw x / ∑ z : Axis L K, raw z

noncomputable def prob (x : Grid d L K) : ℝ := law weight x

end LongTails.Algorithms.PowerMarginProbes

end

section

open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginProbes
open LongTails.Algorithms.PowerMarginRank
open LongTails.Algorithms.DuelingReferenceDescent (retract)

namespace LongTails.Algorithms.PowerMarginStep

abbrev Pair (d : ℕ) := Ball d × Ball d

variable {d L K : ℕ}

noncomputable def duel (x y : Ball d) : Trial (Pair d) ℝ :=
  vote (fun _ => (x,y)) (fun _ => (y,x)) measurable_const measurable_const

noncomputable def probe (x : Point d) (σ : ℝ) (i : Grid d L K) :=
  retract (x + σ • vec i)

noncomputable def rankTrial (x : Point d) (σ : ℝ) (n : ℕ → ℕ) (t : ℕ → ℝ) (M : ℕ)
    (i j : Grid d L K) : Trial (Pair d) ℝ :=
  rank (duel (probe x σ i) (probe x σ j)) n t M

noncomputable def schedule (N M : ℕ) (i : ℕ) := N * 4^(M-i)

noncomputable def cutoff (s : ℝ) (M i : ℕ) := s / 2^(M-i)

noncomputable def searchStep (L K : ℕ) (σ η : ℝ) (n : ℕ → ℕ) (t : ℕ → ℝ) (M : ℕ)
    (P : Point d → Point d) (x : Point d) : Trial (Pair d) (Point d) :=
  (draw prob (0 : Grid d L K)).bind fun i =>
    (draw prob (0 : Grid d L K)).bind fun j =>
      (rankTrial x σ n t M i j).map fun a => P (x - (η*a) • vec i)

end LongTails.Algorithms.PowerMarginStep

end
