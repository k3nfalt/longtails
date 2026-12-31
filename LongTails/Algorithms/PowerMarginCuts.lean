import LongTails.Proofs.PowerMarginCenter
import LongTails.Algorithms.PowerMarginEscalation

open LongTails.Proofs.PowerMarginCenter
open LongTails.Setups.StronglyConvexDueling (Ball Point)
open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open scoped RealInnerProductSpace

noncomputable section

namespace LongTails.Algorithms.PowerMarginCuts

variable {d : ℕ} {K : Set (Point d)} {α : ℝ}

def axes (d : ℕ) : List (Point d) :=
  (Finset.univ : Finset (Fin d × Bool)).toList.map fun i =>
    if i.2 then EuclideanSpace.single i.1 1 else -EuclideanSpace.single i.1 1

def direction (z : Point d) := ‖z‖⁻¹ • z

def move (h : ℝ) (z v : Point d) :=
  let t := direction z
  (1-h^2) • z + (h*‖z‖) • (v - ⟪t,v⟫ • t)

def point (F : Frame K α) (r : ℝ) (z : Point d) := F.c + r • F.V z

def slice (F : Frame K α) (z : Point d) :=
  K ∩ {x | ⟪direction z,F.V.symm (x-F.c)⟫ ≤ d*α/8}

structure Plan where
  α : ℝ
  r : ℝ
  h : ℝ
  κ : ℝ
  β : ℝ
  e : ℝ
  n : ℕ
  M : ℕ

def higher (q : Plan) (F : Frame K q.α) (u z : Point d) :=
  test q.κ q.β q.e q.n (retract (point F q.r u)) (retract (point F q.r z))

def initial (q : Plan) (F : Frame K q.α) :
    List (Point d) → Point d → Trial (Pair d) (Point d)
  | [], z => .done z
  | v :: l, z => (higher q F v z).bind fun b => initial q F l (if b then v else z)

def probe (q : Plan) (F : Frame K q.α) (z : Point d) :
    List (Point d) → Trial (Pair d) (Option (Point d))
  | [] => .done none
  | v :: l =>
    let y := move q.h z v
    (higher q F y z).bind fun b => if b then .done (some y) else probe q F z l

def climb (q : Plan) (F : Frame K q.α) : ℕ → Point d → Trial (Pair d) (Point d)
  | 0, z => .done z
  | j+1, z => (probe q F z (axes d)).bind fun
    | some y => climb q F j y
    | none => .done z

def normal (q : Plan) (F : Frame K q.α) :=
  (initial q F (axes d) 0).bind (climb q F q.M)

open Classical in
def centers (q : Plan) : (j : ℕ) → Set (Point d) → Trial (Pair d) (Fin j → Ball d)
  | 0, _ => .done Fin.elim0
  | j+1, K =>
    if h : Nonempty (Frame K q.α) then
      let F := Classical.choice h
      (normal q F).bind fun z =>
        (centers q j (slice F z)).map (Fin.cons (retract F.c))
    else .done (fun _ => retract 0)

end LongTails.Algorithms.PowerMarginCuts

end
