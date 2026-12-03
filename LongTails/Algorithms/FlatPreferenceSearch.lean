import LongTails.Setups.FlatPreferenceConvex
import LongTails.Algorithms.DuelingReferenceDescent
import LongTails.Algorithms.SampledQueryPlan
import LongTails.Proofs.ZerothOrderSmoothing
import Mathlib.Analysis.Normed.Module.Normalize

open MeasureTheory OracleTemplate
open LongTails.Setups.StronglyConvexDueling (Point Ball score)
open LongTails.Setups.FlatPreferenceConvex (Params)
open LongTails.Algorithms.DuelingReferenceDescent (retract Direction)

namespace LongTails.Algorithms.FlatPreferenceSearch

structure Block (Q X Y : Type) where
  calls : ℕ
  Seed : Type
  [space : MeasurableSpace Seed]
  law : ProbabilityMeasure Seed
  plan : X → Seed → QueryPlan Q Bool Y calls

attribute [instance] Block.space

namespace Block

variable {Q X Y U V Z S : Type}

noncomputable def draw [MeasurableSpace S] (P : ProbabilityMeasure S) (value : X → S → Y) :
    Block Q X Y where
  calls := 0
  Seed := S
  law := P
  plan x s := .done (value x s)

noncomputable def pure (value : X → Y) : Block Q X Y :=
  draw (⟨Measure.dirac (), inferInstance⟩ : ProbabilityMeasure Unit) (fun x _ => value x)

noncomputable def ask (query : X → Q) (value : X → Bool → Y) : Block Q X Y where
  calls := 1
  Seed := Unit
  law := ⟨Measure.dirac (), inferInstance⟩
  plan x _ := .ask (query x) fun b => .done (value x b)

noncomputable def adapt (A : Block Q X Y) (input : U → X) (value : U → Y → Z) : Block Q U Z where
  calls := A.calls
  Seed := A.Seed
  law := A.law
  plan x s := (A.plan (input x) s).map (value x)

noncomputable def map (A : Block Q X Y) (value : X → Y → Z) : Block Q X Z :=
  A.adapt id value

noncomputable def combine (A : Block Q X Y) (B : Block Q U V)
    (input : X → Y → U) (value : X → Y → V → Z) : Block Q X Z where
  calls := B.calls + A.calls
  Seed := A.Seed × B.Seed
  law := ⟨(A.law : Measure _).prod (B.law : Measure _), inferInstance⟩
  plan x s := (A.plan x s.1).bind fun y => (B.plan (input x y) s.2).map (value x y)

noncomputable def copies (A : Block Q X Y) : (n : ℕ) → Block Q X (Fin n → Y)
  | 0 => pure fun _ => Fin.elim0
  | n+1 => combine A (copies A n) (fun x _ => x) (fun _ y ys => Fin.cons y ys)

noncomputable def iterate (step : ℕ → Block Q X X) : ℕ → Block Q X X
  | 0 => pure id
  | n+1 => combine (iterate step n) (step n) (fun _ x => x) (fun _ _ x => x)

end Block

abbrev Pair (d : ℕ) := Ball d × Ball d

noncomputable def center (d : ℕ) : Ball d := retract (0 : Point d)

noncomputable def repeatedScore {d : ℕ} (n : ℕ) : Block (Pair d) (Pair d) ℝ :=
  ((Block.ask id fun _ b => score b).copies n).map fun _ scores => (∑ i, scores i) / n

noncomputable def scout {d : ℕ} [NeZero d] (n : ℕ) (threshold : ℝ) :
    Block (Pair d) Unit (Ball d × Bool) :=
  let choose : Block (Pair d) Unit (Ball d) := Block.draw (ZerothOrder.sphereLaw (Point d)) fun _ v =>
    retract ((1/2:ℝ) • (v : Point d))
  choose.combine (repeatedScore n) (fun _ x => (x, center d))
    (fun _ x s => (x, decide (threshold ≤ s)))

noncomputable def firstFlag {d : ℕ} : {n : ℕ} → (Fin n → Ball d × Bool) → Ball d × Bool
  | 0, _ => (center d,false)
  | _+1, row => if (row 0).2 then row 0 else firstFlag (fun i => row i.succ)

noncomputable def scoutingBlock {d : ℕ} [NeZero d] (probes repeats : ℕ) (threshold : ℝ) :
    Block (Pair d) Unit (Ball d × Bool) :=
  ((scout repeats threshold).copies probes).map fun _ => firstFlag

noncomputable def flagCount {α : Type} {n : ℕ} (row : Fin n → α × Bool) : ℕ :=
  ∑ i, if (row i).2 then 1 else 0

abbrev References (d : ℕ) := ℕ × (ℕ → Ball d)

abbrev Indices := (j : ℕ) → Fin (j+1)

noncomputable def indexLaw : ProbabilityMeasure Indices :=
  ⟨Measure.infinitePi (fun j : ℕ => (PMF.uniformOfFintype (Fin (j+1))).toMeasure), inferInstance⟩

noncomputable def drawLaw (d : ℕ) [NeZero d] : ProbabilityMeasure (Direction d × Bool × Indices) :=
  ⟨(ZerothOrder.sphereLaw (Point d) : Measure _).prod
    ((PMF.uniformOfFintype Bool).toMeasure.prod (indexLaw : Measure Indices)), inferInstance⟩

noncomputable def reference {d : ℕ} (a : References d) (coin : Bool) (i : Indices) : Ball d :=
  if coin then center d else a.2 (i a.1).val

noncomputable def store {d n : ℕ} (a : Fin (n+1) → Ball d × Bool) : References d :=
  (n, fun j => (a (Fin.ofNat (n+1) j)).1)

abbrev RangeState (d : ℕ) := ℝ × References d × Bool

noncomputable def initialRange (d : ℕ) : RangeState d := (0,(0, fun _ => center d),false)

noncomputable def scanLevel {d : ℕ} [NeZero d] (probes repeats groups : ℕ) (height threshold : ℝ) :
    Block (Pair d) (RangeState d) (RangeState d) :=
  let rows := (scoutingBlock (d := d) probes repeats threshold).copies (groups+1)
  rows.adapt (fun _ => ()) (fun state row =>
    if groups+1 ≤ 2 * flagCount row then (height,store row,true) else state)

abbrev Probe (d : ℕ) := Point d × ℝ × References d

abbrev ProbeDraw (d : ℕ) := Direction d × Bool × Indices

noncomputable def probeQuery {d : ℕ} (x : Probe d) (u : ProbeDraw d) : Pair d :=
  (retract (x.1 + x.2.1 • (u.1 : Point d)), reference x.2.2 u.2.1 u.2.2)

noncomputable def probeVector {d : ℕ} (x : Probe d) (u : ProbeDraw d) (b : Bool) : Point d :=
  ((d:ℝ) / x.2.1 * score b) • (u.1 : Point d)

noncomputable def directionSample {d : ℕ} [NeZero d] : Block (Pair d) (Probe d) (Point d) :=
  let draw : Block (Pair d) (Probe d) (Direction d × Bool × Indices) := Block.draw (drawLaw d) fun _ v => v
  draw.combine (Block.ask id (fun _ b => b)) probeQuery probeVector

noncomputable def growthCandidate {d : ℕ} [NeZero d] (samples tests : ℕ) (c : ℝ) (q : ℕ) :
    Block (Pair d) (RangeState d) (Ball d × Bool) :=
  let batch := (directionSample (d := d)).copies samples
  let direction : Block (Pair d) (RangeState d) (Ball d) :=
    batch.adapt (fun state => (0,1/4,state.2.1))
      (fun _ vs => retract (NormedSpace.normalize (∑ i, vs i)))
  direction.combine (repeatedScore tests) (fun _ x => (x,center d))
    (fun state x z => (x,decide (2*c*(2*state.1)^q ≤ z)))

noncomputable def growthLevel {d : ℕ} [NeZero d] (samples tests groups : ℕ) (c : ℝ) (q : ℕ) :
    Block (Pair d) (RangeState d) (RangeState d) :=
  ((growthCandidate samples tests c q).copies (groups+1)).map (fun state row =>
    if state.2.2 && decide (groups+1 ≤ 2 * flagCount row) then
      (2*state.1,store row,true)
    else (state.1,state.2.1,false))

abbrev DescentState (d : ℕ) := (ℝ × References d) × Ball d × Point d

noncomputable def descentStep {d : ℕ} [NeZero d] (N : ℕ) : Block (Pair d) (DescentState d) (DescentState d) :=
  directionSample.adapt
    (fun state => ((1-2*state.1.1) • (state.2.1 : Point d), state.1))
    (fun state v => (state.1,
      retract ((state.2.1 : Point d) - (state.1.1 / (d * Real.sqrt N)) • v),
      state.2.2 + (1-2*state.1.1) • (state.2.1 : Point d)))

noncomputable def descent {d : ℕ} [NeZero d] (N : ℕ) (ε cutoff scale : ℝ) :
    Block (Pair d) (RangeState d) (Ball d) :=
  (Block.iterate (fun _ => descentStep (d := d) N) N).adapt
    (fun state => ((min (1/4) (ε/(scale*state.1)),state.2.1),center d,0))
    (fun state s => if state.1 ≤ ε/cutoff then center d else retract ((N:ℝ)⁻¹ • s.2.2))

def transformQuery {Q R X : Type} (map : Q → R) : {n : ℕ} → QueryPlan Q Bool X n → QueryPlan R Bool X n
  | _, .done x => .done x
  | _, .ask q k => .ask (map q) fun b => transformQuery map (k b)

noncomputable def localPoint {d : ℕ} (ρ : ℝ) (x z : Ball d) : Ball d :=
  retract ((1-ρ) • (x : Point d) + ρ • (z : Point d))

noncomputable def atCenter {d : ℕ} (A : Block (Pair d) Unit (Ball d)) (ρ : ℝ) :
    Block (Pair d) (Ball d) (Ball d) where
  calls := A.calls
  Seed := A.Seed
  law := A.law
  plan x seed := (transformQuery (Prod.map (localPoint ρ x) (localPoint ρ x)) (A.plan () seed)).map
    (localPoint ρ x)

noncomputable def forecast (p : Params) : ℝ :=
  let q := p.k+1
  (65536:ℝ)^q * q * (1+p.C/p.c)^2

noncomputable def shrink (p : Params) : ℝ :=
  let q := p.k+1
  256*(512*forecast p)^q * q * (1+p.C/p.c)^2

noncomputable def firstHeight (d : ℕ) (ε : ℝ) : ℝ := ε/(8192*Real.sqrt d)

noncomputable def trials (δ : ℝ) (j : ℕ) : ℕ := ⌈512*Real.log (128*((j:ℝ)+1)*(j+2)/δ)⌉₊

noncomputable def levelHeight (d : ℕ) (ε : ℝ) (i : ℕ) : ℝ := (2:ℝ)^i * firstHeight d ε

def scoutCount (q j : ℕ) : ℕ := 2^((q+1)*j+13)

noncomputable def scanStage (p : Params) (ε δ : ℝ) (j : ℕ) : Block (Pair p.d) (RangeState p.d) (RangeState p.d) :=
  let q := p.k+1
  let u := levelHeight p.d ε j
  let M := scoutCount q j
  let n := ⌈32*Real.log (2048*(M:ℝ))/(p.c*u^q)^2⌉₊
  scanLevel M n (trials δ j) u (2*p.c*u^q)

noncomputable def scan (p : Params) (G ε δ : ℝ) : Block (Pair p.d) Unit (RangeState p.d) :=
  (Block.iterate (scanStage p ε δ) (Nat.clog 2 ⌈G/firstHeight p.d ε⌉₊ + 1)).adapt
    (fun _ => initialRange p.d) (fun _ s => s)

noncomputable def growthStage (p : Params) (ε δ : ℝ) (i : ℕ) : Block (Pair p.d) (RangeState p.d) (RangeState p.d) :=
  let q := p.k+1
  let A := (2:ℝ)^(q+20)*(1+p.C/p.c)*forecast p
  let u := levelHeight p.d ε i
  let n := ⌈(A*p.d / (p.c*ε^2*u^(p.k-1)))^2⌉₊
  let tests := ⌈256 / (p.c*(2*u)^q)^2⌉₊
  growthLevel n tests (trials δ i) p.c q

noncomputable def grow (p : Params) (ε δ : ℝ) : Block (Pair p.d) (RangeState p.d) (RangeState p.d) :=
  Block.iterate (growthStage p ε δ) (Nat.clog 2 ⌈128*Real.sqrt p.d⌉₊ + 1)

noncomputable def post (p : Params) (ε δ : ℝ) : Block (Pair p.d) (RangeState p.d) (Ball p.d) :=
  let q := p.k+1
  let A := (2:ℝ)^(q+20)*(1+p.C/p.c)*shrink p*(8*forecast p)^(p.k-1)
  let n := ⌈(A*p.d/(p.c*ε^q))^2 * Real.log (16/δ)⌉₊
  descent n ε (8*forecast p) (shrink p)

noncomputable def localSearch (p : Params) (G ε δ : ℝ) : Block (Pair p.d) Unit (Ball p.d) :=
  let q := p.k+1
  let range := (scan p G ε δ).combine (grow p ε δ) (fun _ s => s) (fun _ _ s => s)
  let candidate := range.combine (post p ε δ) (fun _ s => s) (fun _ _ x => x)
  let n := ⌈128 * Real.log (16/δ) / (p.c*(ε/4)^q)^2⌉₊
  candidate.combine (repeatedScore n) (fun _ x => (x,center p.d))
    (fun _ x z => if z < 0 then x else center p.d)

noncomputable def search (p : Params) : Block (Pair p.d) Unit (Ball p.d) :=
  let ρ := min 1 (p.r/(2*p.G))
  let S := Nat.clog 2 ⌈(p.G:ℝ)/p.ε⌉₊
  let K := ⌈2/ρ⌉₊
  let stage := fun j =>
    let u := p.ε*(2:ℝ)^(S-j)
    let η := p.δ/((K:ℝ)*(2:ℝ)^(S-j))
    let run := atCenter (localSearch p (ρ*p.G) (ρ*u/4) η) ρ
    Block.iterate (fun _ => run) K
  (Block.iterate stage S).adapt (fun _ => center p.d) (fun _ x => x)

noncomputable def algorithm (p : Params) : Algorithm (Pair p.d) Bool (Ball p.d) :=
  let A := search p
  QueryPlan.algorithm A.law (center p.d,center p.d) (center p.d) A.calls (A.plan ())

noncomputable def output (p : Params) (O : Oracle (Pair p.d) Bool) (K : ℕ)
    (seed : (algorithm p).Seed) (ξ : (k : ℕ) → O.Seed k) : Ball p.d :=
  execute O (algorithm p) (fun _ => K) seed ξ

end LongTails.Algorithms.FlatPreferenceSearch
