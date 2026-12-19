import LongTails.Setups.EnvelopeSaddle
import LongTails.Algorithms.PointwiseHessianModelFlow

namespace LongTails.Algorithms.AdaptiveSaddle

open OracleTemplate LongTails.Setups.EnvelopeSaddle
open scoped RealInnerProductSpace
open Classical

noncomputable section

def target (p : Public) (h : ℝ) : ℝ := min p.ε (Real.sqrt (p.δ * h))

def model (p : Public) (h : ℝ) : LongTails.Setups.PointwiseHessianStationarity.Params :=
  let s := target p h
  let M := s ^ 3 / h ^ 2
  ⟨p.d, M, M / s, h, 0, s⟩

def flow (p : Public) (h : ℝ) (x : Point p) (r : Reply p) : Point p :=
  PointwiseHessianModelFlow.output (p := model p h)
    (PointwiseHessianModelFlow.step (model p h) x r.2.1 r.2.2)

def downhill (p : Public) (g : Point p) (H : Point p →L[ℝ] Point p) (v : Point p) : Prop :=
  ‖v‖ = 1 ∧ ⟪g, v⟫ ≤ 0 ∧ p.δ < ‖H v‖ ∧ ⟪v, H v⟫ = -‖H v‖

def direction (p : Public) (g : Point p) (H : Point p →L[ℝ] Point p) : Point p :=
  if e : ∃ v, downhill p g H v then Classical.choose e else 0

def proposal (p : Public) (h : ℝ) (y : Point p) (r : Reply p) : Point p :=
  if ‖r.2.1‖ ≤ target p h then
    y + (h / (32 * target p h)) • direction p r.2.1 r.2.2
  else y

def scale (p : Public) (j : ℤ) : ℝ := p.ε ^ 2 / p.δ * 2 ^ j

inductive Phase (p : Public) where
  | high (k : ℕ)
  | low (k : ℕ)
  | bisect (j : ℤ) (k : ℕ)
  | work (x : Point p) (h : ℝ)

def anchor {p : Public} : Phase p → Point p
  | .work x _ => x
  | _ => 0

def stake {p : Public} : Phase p → ℝ
  | .high k => scale p (2 ^ k)
  | .low k => scale p (-(2 ^ k))
  | .bisect j k => scale p (j + 2 ^ k)
  | .work _ h => h

def narrow (p : Public) (j : ℤ) (k : ℕ) : Phase p :=
  match k with
  | 0 => .work 0 (scale p j)
  | n + 1 => .bisect j n

def advance {p : Public} (z : Point p) (accept : Bool) : Phase p → Phase p
  | .high k => if accept then .high (k + 1) else .low k
  | .low k => if accept then .bisect (-(2 ^ k)) k else .high (k + 1)
  | .bisect j k => narrow p (if accept then j + 2 ^ k else j) k
  | .work x h => if accept then .work z h else .work x (h / 2)

inductive State (p : Public) where
  | start (a : Phase p)
  | check (a : Phase p) (b : ℝ) (y : Point p)
  | verify (a : Phase p) (b : ℝ) (z : Point p)
  | done (y : Point p)

def output {p : Public} : State p → Point p
  | .start a | .check a _ _ | .verify a _ _ => anchor a
  | .done y => y

def query {p : Public} : State p → Point p
  | .start a => anchor a
  | .check _ _ y => y
  | .verify _ _ z => z
  | .done _ => 0

def update (p : Public) : State p → Reply p → State p
  | .start a, r => .check a r.1 (flow p (stake a) (anchor a) r)
  | .check a b y, r =>
    if certified p r.2.1 r.2.2 then .done y else .verify a b (proposal p (stake a) y r)
  | .verify a b z, r =>
    .start (advance (p := p) z (decide (r.1 + stake a / 4096 ≤ b)) a)
  | .done y, _ => .done y

def algorithm (p : Public) : Algorithm (Point p) (Reply p) (Point p) where
  State := State p
  initial _ := .start (.high 0)
  query s := (0, query s)
  update := update p
  output := output

end

end LongTails.Algorithms.AdaptiveSaddle
