import LongTails.Algorithms.PowerMarginSearch
import LongTails.Proofs.DuelingReferenceSampling
import LongTails.Algorithms.PowerMarginDescent

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Proofs.DuelingReferenceSampling (measurable_retract)
open MeasureTheory
open scoped unitInterval

namespace LongTails.Algorithms.PowerMarginRay

variable {d : ℕ}

noncomputable def line (x y : Ball d) (s : ℝ) := retract ((1-s) • x.val + s • y.val)

lemma line_measurable (x y : Ball d) : Measurable (line x y) :=
  measurable_retract.comp (show Measurable (fun s : ℝ => (1-s) • x.val + s • y.val) by fun_prop)

noncomputable def target (x y z : Ball d) (a : ℝ) (s : I) :=
  if a ≤ (s:ℝ) then line x y s else z

lemma target_measurable (x y z : Ball d) (a : ℝ) : Measurable (target x y z a) :=
  Measurable.ite (measurableSet_le measurable_const measurable_subtype_coe)
    ((line_measurable x y).comp measurable_subtype_coe) measurable_const

noncomputable def ray (x y z : Ball d) (a : ℝ) : Trial (Pair d) ℝ :=
  vote (fun s => (z,target x y z a s)) (fun s => (target x y z a s,z))
    (measurable_const.prodMk (target_measurable _ _ _ _))
    ((target_measurable _ _ _ _).prodMk measurable_const)

noncomputable def test (κ β r : ℝ) (n : ℕ) (x y : Ball d) : Trial (Pair d) Bool :=
  (average (duel x y) n).map (fun u => decide (κ*r^β/2 ≤ u))

noncomputable def bisect (κ β r : ℝ) (n : ℕ) (x y : Ball d) : ℕ → ℝ → ℝ → Trial (Pair d) ℝ
  | 0, _, u => .done u
  | k+1, l, u =>
    let a := (l+u)/2
    (test κ β r n (line x y a) x).bind fun b =>
      if b then bisect κ β r n x y k l a else bisect κ β r n x y k a u

end LongTails.Algorithms.PowerMarginRay

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Algorithms.PowerMarginBatch

variable {d L K : ℕ}

noncomputable def sample (x y : Ball d) (l : ℝ) (W : Grid d L K → Point d) :
    Trial (Pair d) (Point d) :=
  (draw prob (0 : Grid d L K)).bind fun i =>
    (ray x y (retract (W i)) l).map fun a => a • vec i

noncomputable def batch (u : Trial (Pair d) (Point d)) : ℕ → Trial (Pair d) (Point d)
  | 0 => .done 0
  | n+1 => u.bind fun x => (batch u n).map fun y => x+y

noncomputable def unit (v : Point d) := retract (‖v‖⁻¹ • v)

end LongTails.Algorithms.PowerMarginBatch

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Algorithms.PowerMarginEscalation

abbrev Exit (d : ℕ) := Ball d ⊕ Ball d

structure Design where
  L : ℕ
  K : ℕ
  σ : ℝ
  τ : ℝ
  a : ℝ
  κ : ℝ
  β : ℝ
  Δ : ℝ
  tests : ℕ
  group : ℕ
  size : ℕ
  rounds : ℕ
  cuts : ℕ
  pilots : ℕ
  repeats : ℕ

variable {d : ℕ} (q : Design)

noncomputable def boostPoints (i : Grid d q.L q.K) :=
  (q.a^4/8) • (q.τ • vec i)

noncomputable def boost (x y : Ball d) (l : ℝ) : Trial (Pair d) (Exit d) :=
  (batch (sample x y l (boostPoints q)) q.size).map fun v =>
    Sum.inr (line x (LongTails.Algorithms.PowerMarginBatch.unit v) (1/3))

noncomputable def rate (r : ℝ) := q.a^15*q.τ*(min r q.Δ)^2/4

noncomputable def weight (r : ℝ) := q.a^8*(min r q.Δ)/r

noncomputable def center (x v : Ball d) := line x v (q.a^4)

noncomputable def inner (r : ℝ) (x v : Ball d) :=
  let t := weight q r
  retract (((1-t)/(1+t)) • (center q x v).val)

noncomputable def cloud (r : ℝ) (x v : Ball d) (i : Grid d q.L q.K) :=
  let t := weight q r
  (1-t) • (center q x v).val + t • (q.τ • vec i)

noncomputable def move (r : ℝ) (x y : Ball d) (l : ℝ) (v : Ball d) :
    Trial (Pair d) (Ball d) :=
  let s := rate q r / (2*q.group*(2*(q.L:ℝ))^2)
  (batch (sample x y l (cloud q r x v)) q.group).map fun w => retract (v.val-s • w)

noncomputable def march (r : ℝ) (x y : Ball d) (l : ℝ) : ℕ → Ball d → Trial (Pair d) (Exit d)
  | 0, _ => .done (.inl x)
  | n+1, v =>
    (test q.κ q.β (2*r/q.a) q.group (line x v (1/4)) x).bind fun high =>
      if high then .done (.inr (line x v (1/3)))
      else (test q.κ q.β (q.a^6*min r q.Δ) q.group x (inner q r x v)).bind fun low =>
        if low then .done (.inl (inner q r x v))
        else (move q r x y l v).bind (march r x y l n)

end LongTails.Algorithms.PowerMarginEscalation

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Algorithms.PowerMarginStage

variable {d : ℕ} {Q X : Type} [MeasurableSpace Q]

noncomputable def retry (u : Trial Q (Option X)) (x : X) : ℕ → Trial Q X
  | 0 => .done x
  | n+1 => u.bind fun b => b.elim (retry u x n) Trial.done

variable (q : Design)

noncomputable def climb (r : ℝ) (x y : Ball d) (l : ℝ) : Trial (Pair d) (Option (Exit d)) :=
  (boost q x y l).bind fun b => match b with
    | .inl _ => .done none
    | .inr z => (test q.κ q.β (2*r/q.a) q.tests (line x z (3/4)) x).map fun c =>
        if c then some b else none

noncomputable def verify (x : Ball d) (b : Exit d) : Option (Exit d) := by
  classical
  exact if b = .inl x then none else some b

open scoped Classical in
noncomputable def once (r : ℝ) (x y : Ball d) (l : ℝ) : Trial (Pair d) (Option (Exit d)) :=
  if x.val = 0 ∧ r < q.a^3*q.Δ then climb q r x y l
  else (march q r x y l q.rounds x).map (verify x)

noncomputable def stage (r : ℝ) (x y : Ball d) : Trial (Pair d) (Exit d) :=
  (bisect q.κ q.β (q.a*r) q.tests x y q.cuts 0 (3/4)).bind fun l =>
    retry (once q r x y l) (.inl x) q.repeats

noncomputable def extend (x : Ball d) (v : Point d) : Ball d :=
  retract ((4/3:ℝ) • v - (1/3:ℝ) • x.val)

noncomputable def certify (r : ℝ) (x : Ball d) (v : Point d) :
    Trial (Pair d) (Option (Ball d)) :=
  (test q.κ q.β (2*r/q.a) q.tests (retract v) x).map fun b =>
    if b then some (extend x v) else none

noncomputable def pilot (r : ℝ) (x : Ball d) : Trial (Pair d) (Option (Ball d)) :=
  (draw prob (0 : Grid d q.L q.K)).bind fun i =>
    let v := q.σ • vec i
    (certify q r x v).bind fun b => match b with
      | some y => .done (some y)
      | none => certify q r x (-v)

noncomputable def screen (r : ℝ) (x : Ball d) (u : Trial (Pair d) (Exit d)) :
    ℕ → Trial (Pair d) (Exit d)
  | 0 => u
  | k+1 => (pilot q r x).bind fun b => b.elim (screen r x u k) (fun y => .done (.inr y))

noncomputable def climbFrom (x : Ball d) : ℕ → ℝ → Ball d → Trial (Pair d) (Ball d)
  | 0, _, _ => .done x
  | k+1, r, y =>
    (screen q r x (stage q r x y) q.pilots).bind fun b => match b with
      | .inl v => .done v
      | .inr z => climbFrom x k (2*r) z

end LongTails.Algorithms.PowerMarginStage

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace
open LongTails.Algorithms.PowerMarginStage LongTails.Algorithms.PowerMarginChampion
open MeasureTheory

namespace LongTails.Algorithms.PowerMarginPhases

variable {d : ℕ} {Q Z X : Type} [MeasurableSpace Q] [MeasurableSpace Z]

def relocate (f : Q → Z) (hf : Measurable f) : Trial Q X → Trial Z X
  | .done x => .done x
  | .coin t k => .coin t (fun b => relocate f hf (k b))
  | .ask q h k => .ask (f ∘ q) (hf.comp h) (fun b => relocate f hf (k b))

noncomputable def liftPair (s : ℝ) (x : Ball d) (v : Pair d) :=
  (line x v.1 s,line x v.2 s)

lemma lift_measurable (s : ℝ) (x : Ball d) : Measurable (liftPair s x) := by
  unfold liftPair line
  apply Measurable.prodMk <;> apply LongTails.Proofs.DuelingReferenceSampling.measurable_retract.comp <;> fun_prop

noncomputable def base (q : Design) := q.a^15*q.σ*q.Δ

noncomputable def seek (q : Design) (j : ℕ) (x : Ball d) : Trial (Pair d) (Ball d) :=
  climbFrom q x j (base q) x

noncomputable def localTrial (q : Design) (j : ℕ) (x : Ball d) : Trial (Pair d) (Ball d) :=
  let o := retract (0 : Point d)
  let r := q.a^12*q.Δ
  (test q.κ q.β r q.tests o x).bind fun b =>
    if b then seek q j x else
    (test q.κ q.β r q.tests x o).bind fun c =>
      if c then .done o else seek q j o

noncomputable def guardStep (q : Design) (j : ℕ) (x : Ball d) : Trial (Pair d) (Ball d) :=
  (localTrial q j x).bind fun y =>
    (test q.κ q.β (q.a^23*q.Δ) q.tests x y).map fun b => if b then y else x

noncomputable def phaseStep (s : ℝ) (q : Design) (j : ℕ) (x : Ball d) : Trial (Pair d) (Ball d) :=
  (relocate _ (lift_measurable s x) (guardStep q j x)).map fun y => line x y s

noncomputable def phases (s : ℝ) (Q : ℝ → Design) (j m : ℕ) (x : Ball d) :
    ℕ → Trial (Pair d) (Ball d)
  | 0 => .done x
  | k+1 => (phases s Q j m x k).bind fun y =>
      repeatStep (phaseStep s (Q (1/2^(k+1))) j) y m

end LongTails.Algorithms.PowerMarginPhases

end
