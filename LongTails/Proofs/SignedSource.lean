import Mathlib
import Lean.Elab.Frontend

alias Real.exp_natCast_mul := Real.exp_nat_mul
alias Complex.exp_natCast_mul := Complex.exp_nat_mul

namespace LongTails.Proofs.SignedSource
open Lean Elab Command

private def wrappers : List (Name × String) := [
  (`LongTails.Proofs.SignedQSQuad, "Quad"),
  (`LongTails.Proofs.SignedQSReduction, "Reduction"),
  (`LongTails.Proofs.SignedQSLocal, "Local"),
  (`LongTails.Proofs.SignedQSChains, "Chains"),
  (`LongTails.Proofs.SignedQSAtoms, "Atoms"),
  (`LongTails.Proofs.SignedQSRates, "Rates"),
  (`LongTails.Proofs.SignedQSParams, "Params"),
  (`LongTails.Proofs.SignedQSMasses, "Masses"),
  (`LongTails.Proofs.SignedQSRestart, "Restart"),
  (`LongTails.Proofs.SignedQSCross, "Cross"),
  (`LongTails.Proofs.SignedQSWindow, "Window"),
  (`LongTails.Proofs.SignedQSGain, "Gain"),
  (`LongTails.Proofs.SignedQSStep, "Step"),
  (`LongTails.Proofs.SignedQSLarge, "Large"),
  (`LongTails.Proofs.SignedQSClock, "Clock"),
  (`LongTails.Proofs.SignedQSTurn, "Turn"),
  (`LongTails.Proofs.SignedQSTimer, "Timer"),
  (`LongTails.Proofs.SignedQSTurning, "Turning"),
  (`LongTails.Proofs.SignedQSRealize, "Realize"),
  (`LongTails.Proofs.SignedQSMain, "Main"),
  (`LongTails.Proofs.SignedQSLaw, "Law")]

private def mappedImport (n : Name) : Name :=
  match wrappers.find? (fun p => n == Name.str `LeanCertificates.Lower p.2) with
  | none => n
  | some p => p.1

private partial def replay (input : Parser.InputContext) (state : Parser.ModuleParserState) :
    CommandElabM Unit := do
  let scope ← getScope
  let ctx : Parser.ParserModuleContext := {
    env := ← getEnv
    options := scope.opts
    currNamespace := scope.currNamespace
    openDecls := scope.openDecls }
  let (cmd, next, msgs) := Parser.parseCommand input ctx state {}
  unless msgs.toList.isEmpty do
    for msg in msgs.toList do
      logError (← msg.toString)
    throwError "Quicksilver parse failed"
  unless Parser.isTerminalCommand cmd do
    withReader (fun c => { c with cmdPos := state.pos }) do
      elabCommand cmd
    replay input next

elab (name := replayQuicksilver) "replay_quicksilver" : command => do
  let env ← getEnv
  let some file := wrappers.lookup env.mainModule
    | throwError "Only designated proof wrappers may load this dependency"
  let path := ".lake/packages/LeanCertificates/LeanCertificates/Lower/" ++ file ++ ".lean"
  let input := Parser.mkInputContext (← IO.FS.readFile path) path
  let (header, state, msgs) ← Parser.parseHeader input
  unless msgs.toList.isEmpty do
    for msg in msgs.toList do
      logError (← msg.toString)
    throwError "Quicksilver header failed"
  for i in HeaderSyntax.imports header false do
    unless (env.getModuleIdx? (mappedImport i.module)).isSome do
      throwError "Missing import {i.module}"
  withReader (fun c => { c with fileName := path, fileMap := input.fileMap }) do
    replay input state

end LongTails.Proofs.SignedSource
