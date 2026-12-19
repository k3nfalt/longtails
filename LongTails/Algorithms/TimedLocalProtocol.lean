import LongTails.Algorithms.TimedLocal

open MeasureTheory DistributedTemplate LongTails.Setups.TimedPairedGradients

namespace LongTails.Algorithms.TimedLocal

noncomputable section

abbrev Data (p : Params) := Value p × Point p

structure Protocol (p : Params) where
  stages : ℕ
  limit : Time
  first : Node p → Data p
  job : ℕ → Node p → Data p → Job p
  packet : ℕ → Node p → Data p → Value p → List Bool
  receive : ℕ → Node p → Data p → Value p → Inbox p → Data p

inductive State (p : Params)
  | start (k : ℕ) (data : Data p)
  | working (k : ℕ) (data : Data p)
  | submit (k : ℕ) (data : Data p) (value : Value p)
  | sent (k : ℕ) (data : Data p) (value : Value p)
  | done (data : Data p)

def algorithm {p : Params} (a : Protocol p) :
    Algorithm (Job p) (Value p) (Inbox p) (Point p) (p.m+1) where
  clock _ := 0
  timer _ := a.limit + 1
  State := State p
  root := 0
  initial v _ := .start 0 (a.first v)
  update v s _ e :=
    match s,e with
    | .working k w, .computed y => .submit k w y
    | .sent k w y, .received box => .start (k+1) (a.receive k v w y box)
    | _, _ => s
  query v s _ :=
    match s with
    | .start k w =>
      if k < a.stages then (.compute (a.job k v w), .working k w)
      else (.advance 0, .done w)
    | .submit k w y => (.communicate (0, a.packet k v w y), .sent k w y)
    | _ => (.advance 0, s)
  output s :=
    match s with
    | .done w => w.1.1
    | _ => 0

def duration (p : Params) (K : ℕ) : Time := 3 * K * p.h + 2 * p.b * payload p

def gather (p : Params) (box : Inbox p) : Point p :=
  pool p fun i => if hi : i < p.m then read p (spacing p) (box (Fin.succ ⟨i,hi⟩)) else 0

def schedule (p : Params) (K R : ℕ) (q : ℝ) : Protocol p where
  stages := 2*R
  limit := R * duration p K
  first v := if v = 0 then ((0,0),0) else ((0,0),center p 0)
  job k v w :=
    if k % 2 = 0 then
      if v = 0 then .batch 0 0 else .batch K w.2
    else
      if v = 0 then
        let t := k / 2
        let c := center p (mix t w.1.1 w.1.2)
        .pairs K (plan p.D q K t w.1.1 w.1.2 c w.2 K 0 (w.1.2,w.1.2))
      else .batch 0 0
  packet k v _ y :=
    if k % 2 = 0 then
      if v = 0 then [] else encodeMean p y.1
    else if v = 0 then send p (down p) (mix (k/2+1) y.1 y.2) else []
  receive k v w y box :=
    if k % 2 = 0 then
      if v = 0 then (w.1,gather p box) else ((0,0),0)
    else
      if v = 0 then (y,0)
      else ((0,0),OracleTemplate.clip p.D (read p (down p) (box 0)))

def method (p : Params) :=
  let K := depth p
  let R := epochs p K
  algorithm (schedule p K R (factor p R))

end

end LongTails.Algorithms.TimedLocal
