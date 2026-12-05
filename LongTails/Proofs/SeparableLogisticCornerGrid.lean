import LongTails.Proofs.SeparableLogisticCornerBoxes

namespace LongTails.Proofs.SeparableLogisticCornerGrid

open SeparableLogisticCornerBoxes

def M : ℤ := 900000*1048576
def E : ℤ := 9*1048576

structure Span where
  l : ℤ
  h : ℤ

structure Grid where
  x : Span
  y : Span
  t : Span
  a : Span
  b : Span

def start : Grid := ⟨⟨M/9,M⟩,⟨M/9,M⟩,⟨0,M⟩,⟨0,2*M⟩,⟨0,2*M⟩⟩

def actual (s : Span) : Interval := ⟨(s.l:ℚ)/M,(s.h:ℚ)/M⟩

def box (g : Grid) : Box := ⟨actual g.x,actual g.y,actual g.t,actual g.a,actual g.b⟩

def halve (s : Span) (right : Bool) : Span :=
  if right then ⟨(s.l+s.h)/2,s.h⟩ else ⟨s.l,(s.l+s.h)/2⟩

def cut (g : Grid) (right : Bool) : Grid :=
  let x := 2*(g.x.h-g.x.l)
  let y := 2*(g.y.h-g.y.l)
  let t := 3*(g.t.h-g.t.l)
  let a := 3*(g.a.h-g.a.l)
  let b := 3*(g.b.h-g.b.l)
  if max (max y t) (max a b)≤x then {g with x:=halve g.x right}
  else if max t (max a b)≤y then {g with y:=halve g.y right}
  else if max a b≤t then {g with t:=halve g.t right}
  else if b≤a then {g with a:=halve g.a right}
  else {g with b:=halve g.b right}

def reject (X Y t s K v Z d : ℤ) : Bool :=
  let P := M^3*Z-v*d+32*E*M^2*d
  let S := M^3*d
  decide (P≤0 ∨ 33*K*M^2*P<4*(X+Y+2*t)*M^3*P+4*(M+s)^2*K*S)

def classify (g : Grid) (badZ : Bool) : Bool :=
  let s := g.a.l+g.b.l
  let X := g.x.h+5*E
  let Y := g.y.h+5*E
  let t := g.t.l
  let K := X*Y-t^2
  let v := max 0 (g.a.l^2*g.x.l+g.b.l^2*g.y.l-2*g.a.h*g.b.h*g.t.h)
  let D := M-2*min g.a.h g.b.h
  let Z := g.a.h*max 0 (g.a.h*g.x.h-g.b.l*g.t.l)+g.b.h*max 0 (g.b.h*g.y.h-g.a.l*g.t.l)+100*E*M^2
  let Zi := g.a.h*g.x.h+g.b.h*g.y.h-s*t+100*E*M
  decide (2*M<s ∨ (badZ=true ∧ 19*M≤20*g.x.l ∧ 19*M≤20*g.y.l ∧ 40*g.t.h≤M ∧
      3*M≤10*g.a.l ∧ 3*M≤10*g.b.l ∧ 30*g.a.h≤11*M ∧ 30*g.b.h≤11*M) ∨
    (badZ=false ∧ 100*E*M<g.x.l*M-g.a.h*g.x.h-g.t.h*M+g.b.l*g.t.l) ∨ K≤0) ||
    reject X Y t s K v 1 1 || (badZ && reject X Y t s K v Zi (M^2)) ||
    (decide (0<D) && reject X Y t s K v Z (D*M^2))

def check (badZ : Bool) : ℕ → Grid → Bool
  | 0,g => classify g badZ
  | n+1,g => classify g badZ || (check badZ n (cut g false) && check badZ n (cut g true))

end LongTails.Proofs.SeparableLogisticCornerGrid
