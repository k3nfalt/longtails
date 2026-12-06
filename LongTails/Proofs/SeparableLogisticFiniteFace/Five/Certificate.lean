import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Subdivision

namespace LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds
open Lean Meta Elab Tactic

private def spanExpr (v : Span) : Expr :=
  mkApp2 (mkConst ``Span.mk) (toExpr v.lo) (toExpr v.hi)

private def boxExpr (v : CloudBox Span) : Expr :=
  mkAppN (mkConst ``CloudBox.mk) #[mkConst ``Span,spanExpr v.z,spanExpr v.r,spanExpr v.C,
    spanExpr v.H,spanExpr v.w,spanExpr v.d,spanExpr v.A]

private def axisExpr (v : Axis) : Expr :=
  mkConst (match v with
    | .z => ``Axis.z | .r => ``Axis.r | .C => ``Axis.C | .H => ``Axis.H
    | .w => ``Axis.w | .d => ``Axis.d | .A => ``Axis.A)

private def width (b : CloudBox Span) (j : Axis) : ℤ :=
  let a := axis b j
  let k := match j with | .z => 9 | .r => 8 | .H => 2 | .d => 4 | .A => 3 | _ => 0
  (a.hi-a.lo)*k

private def residual (x : CloudBox Span) : ℤ :=
  let y := crop x
  if y.C.hi < y.C.lo || 10000000 < y.C.lo+y.H.lo then 0 else
    max 0 (shortfall y)

private def selectAxis (x : CloudBox Span) : Axis := Id.run do
  let axes := [Axis.z,.r,.H,.d,.A]
  let widestAxis := axes.foldl (fun i j => if width x i < width x j then j else i) .z
  let maxWidth := width x widestAxis
  let mut best := widestAxis
  let mut price : Option (ℤ × ℤ × ℤ) := none
  for j in axes do
    let len := width x j
    if 4*len < maxWidth then continue
    let (a,b) := halves x j
    let l := residual a
    let r := residual b
    let score : ℤ × ℤ × ℤ := ((if l > 0 then 1 else 0)+(if r > 0 then 1 else 0),4*max l r+l+r,-len)
    if price.all (fun t => score.1 < t.1 || (score.1 == t.1 && (score.2.1 < t.2.1 || (score.2.1 == t.2.1 && score.2.2 < t.2.2)))) then
      best := j
      price := some score
  return best

private def boolProof : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

private def proveBox (depth : Nat) (b : CloudBox Span) : MetaM (Expr × Nat) := do
  let be := boxExpr b
  let y := crop b
  if doneBox y then return (mkApp2 (mkConst ``localBox) be boolProof,1)
  match depth with
  | 0 => throwError "subdivision exceeds certificate depth"
  | f+1 =>
    let j := selectAxis y
    let (lo,hi) := halves y j
    let (left,lc) ← proveBox f lo
    let (right,rc) ← proveBox f hi
    let a := boxExpr lo
    let d := boxExpr hi
    let boxType := mkApp (mkConst ``CloudBox) (mkConst ``Span)
    let pairType := mkApp2 (mkConst ``Prod [.zero,.zero]) boxType boxType
    let pair := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) boxType boxType a d
    let eq := mkApp2 (mkConst ``Eq.refl [.succ .zero]) pairType pair
    let e := mkAppN (mkConst ``splitBox) #[be,axisExpr j,a,d,eq,boolProof,left,right]
    if lc+rc < 40 then return (e,lc+rc)
    let name ← mkAuxLemma [] (mkApp (mkConst ``Sound) be) e (some `cells) (cache := false)
    return (mkConst name,1)

def certify : TacticM Unit := do
  let (e,_) ← proveBox 55 start
  (← getMainGoal).assign e

end LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds
