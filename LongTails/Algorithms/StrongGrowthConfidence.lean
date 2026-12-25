import LongTails.Algorithms.HighProbabilityStationarity
import LongTails.Algorithms.AffineGradientEstimator
import LongTails.Setups.StrongGrowthConfidence

open MeasureTheory OracleTemplate

namespace LongTails.Algorithms.StrongGrowthConfidence

open HighProbabilityStationarity StochasticEnvelopeProgram
open LongTails.Setups.StrongGrowthConfidence

noncomputable section

structure Schedule where
  n : ℕ
  k : ℕ
  b : ℕ
  ε : ℝ
  η : ℝ
  hn : 0 < n

namespace Schedule

variable (s : Schedule)

def size := s.n * s.n

def rounds := 2 * s.size

def width := s.n + s.n

def train := s.k * s.b

def test := (s.n * s.k) * s.b

def cost := s.test * s.width + s.train * s.rounds

lemma size_pos : 0 < s.size := Nat.mul_pos s.hn s.hn

lemma rounds_pos : 0 < s.rounds := Nat.mul_pos (by decide) s.size_pos

lemma width_pos : 0 < s.width := Nat.add_pos_left s.hn _

abbrev Seed := Fin s.n → Fin s.size

def law : ProbabilityMeasure s.Seed :=
  letI : Nonempty (Fin s.size) := ⟨⟨0, s.size_pos⟩⟩
  ⟨Measure.pi fun _ => (PMF.uniformOfFintype (Fin s.size)).toMeasure, inferInstance⟩

def rank (τ : s.Seed) : Fin s.width → Fin s.size :=
  Fin.addCases (fun i : Fin s.n => ⟨i.val, lt_of_lt_of_le i.isLt
    (Nat.le_mul_of_pos_right _ s.hn)⟩) τ

def slot (a : Fin s.rounds → Bool) (j : Fin s.size) : Fin s.rounds :=
  let F := Finset.univ.filter fun t => a t = true
  if h : j.val < F.card then F.orderEmbOfFin rfl ⟨j.val, h⟩ else ⟨0, s.rounds_pos⟩

def accepted (a : Fin s.width → Bool) : Fin s.width :=
  if h : ∃ i, a i = true then h.choose else ⟨0, s.width_pos⟩

end Schedule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def estimate (ε : ℝ) (k b : ℕ) (v : Fin (k * b) → E) :=
  AffineGradient.center (1 / 64) (ε / 64) (SublevelRobustGradient.blockMean k b v)

def record (s : Schedule) (z : Trajectory E × (ℕ → Bool)) (v : Fin s.train → E) :
    Trajectory E × (ℕ → Bool) :=
  let g := estimate s.ε s.k s.b v
  (⟨normalizedStep s.η z.1.point g, z.1.time + 1,
    Function.update z.1.path z.1.time z.1.point⟩,
    Function.update z.2 z.1.time (decide (‖g‖ ≤ s.ε / 4)))

def fit (s : Schedule) (x : E) :
    QueryPlan E E (Trajectory E × (ℕ → Bool)) (s.train * s.rounds) :=
  stepRepeat s.rounds (fun z => (samplePlan z.1.point s.train).map (record s z))
    (⟨x, 0, fun _ => x⟩, fun _ => false)

def shortlist (s : Schedule) (τ : s.Seed) (x : Fin s.rounds → E)
    (a : Fin s.rounds → Bool) (i : Fin s.width) : E :=
  x (s.slot a (s.rank τ i))

def output (s : Schedule) (y : Fin s.width → E) (v : Fin s.width → Fin s.test → E) :=
  y (s.accepted fun i => decide (‖estimate s.ε (s.n * s.k) s.b (v i)‖ ≤ 3 * s.ε / 4))

def plan (s : Schedule) (x : E) (τ : s.Seed) : QueryPlan E E E s.cost :=
  (fit s x).bind fun z =>
    let y := shortlist s τ (fun i => z.1.path i) (fun i => z.2 i)
    (collectPlans s.width fun i => samplePlan (y i) s.test).map (output s y)

def schedule (q : Params) : Schedule :=
  let n := ⌈4096 * Real.sqrt (q.L * q.Δ / q.ε ^ 2)⌉₊ + 1
  let ℓ := Real.log (16 / q.δ)
  let D := Real.log (1 + 1 / q.B)
  ⟨n, 2 ^ 26 * (1 + ⌈ℓ / (n * (1 + q.B) * D)⌉₊), 1 + ⌈2 ^ 30 * q.B⌉₊,
    q.ε, q.ε / (128 * q.L), Nat.succ_pos _⟩

def algorithm (q : Params) :=
  QueryPlan.algorithm (schedule q).law q.x0 q.x0 _ (plan (schedule q) q.x0)

end

end LongTails.Algorithms.StrongGrowthConfidence
