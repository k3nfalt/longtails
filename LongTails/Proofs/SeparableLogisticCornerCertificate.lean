import LongTails.Proofs.SeparableLogisticGridTree
import Lean.Elab.Command

open Lean Elab Command

namespace LongTails.Proofs.SeparableLogisticCornerCertificate

open SeparableLogisticCornerGrid SeparableLogisticGridTree

private def spanSyntax (s : Span) : CommandElabM (TSyntax `term) := do
  let a := Syntax.mkNumLit (toString s.l.toNat)
  let b := Syntax.mkNumLit (toString s.h.toNat)
  `(⟨$a,$b⟩)

private def gridSyntax (g : Grid) : CommandElabM (TSyntax `term) := do
  `(⟨$(←spanSyntax g.x),$(←spanSyntax g.y),$(←spanSyntax g.t),$(←spanSyntax g.a),$(←spanSyntax g.b)⟩)

private def size (mode : Bool) : Nat → Grid → Nat × Nat
  | 0,_ => (1,0)
  | n+1,g =>
    if classify g mode then (1,0)
    else
      let (l,h) := size mode n (cut g false)
      let (r,j) := size mode n (cut g true)
      (l+r+1,max h j+1)

private def certificate (mode : Bool) (m : TSyntax `term) (name : String) (n : Nat) (g : Grid) :
    CommandElabM (TSyntax `ident) := do
  let id := mkIdent (.mkSimple name)
  let grid ← gridSyntax g
  let (nodes,height) := size mode n g
  if nodes≤192 then
    let d := Syntax.mkNumLit (toString height)
    elabCommand (← `(theorem $id : Covered $m $grid :=
      Covered.leaf _ $d (by decide +kernel)))
  else
    match n with
    | 0 => throwError "subdivision depth exhausted"
    | k+1 =>
      let l ← certificate mode m (name++"L") k (cut g false)
      let r ← certificate mode m (name++"R") k (cut g true)
      elabCommand (← `(theorem $id : Covered $m $grid :=
        Covered.split _ $l $r))
  return id
termination_by n

set_option maxHeartbeats 0
set_option maxRecDepth 100000

elab "certifyInitialCorner" : command => do
  let _ ← certificate false (← `(false)) "initial" 26 start

elab "certifyAuxiliaryCorner" : command => do
  let _ ← certificate true (← `(true)) "auxiliary" 49 start

certifyInitialCorner
certifyAuxiliaryCorner

end LongTails.Proofs.SeparableLogisticCornerCertificate
