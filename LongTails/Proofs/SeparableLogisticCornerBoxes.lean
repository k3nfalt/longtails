import LongTails.Proofs.SeparableLogisticCornerTest

namespace LongTails.Proofs.SeparableLogisticCornerBoxes

structure Interval where
  lo : ℚ
  hi : ℚ

structure Box where
  x : Interval
  y : Interval
  t : Interval
  a : Interval
  b : Interval

structure Values where
  x : ℝ
  y : ℝ
  t : ℝ
  a : ℝ
  b : ℝ
  z : ℝ

def fits (v : ℝ) (I : Interval) := (I.lo:ℝ)≤v ∧ v≤I.hi

def Fits (v : Values) (B : Box) := fits v.x B.x ∧ fits v.y B.y ∧ fits v.t B.t ∧ fits v.a B.a ∧ fits v.b B.b

def root : Box := ⟨⟨1/9,1⟩,⟨1/9,1⟩,⟨0,1⟩,⟨0,2⟩,⟨0,2⟩⟩

def tol : ℚ := 1/10^5

def width (I : Interval) := I.hi-I.lo

def half (I : Interval) (right : Bool) : Interval :=
  if right then ⟨(I.lo+I.hi)/2,I.hi⟩ else ⟨I.lo,(I.lo+I.hi)/2⟩

def branch (B : Box) (right : Bool) : Box :=
  let x := 2*width B.x
  let y := 2*width B.y
  let t := 3*width B.t
  let a := 3*width B.a
  let b := 3*width B.b
  if max (max y t) (max a b)≤x then {B with x:=half B.x right}
  else if max t (max a b)≤y then {B with y:=half B.y right}
  else if max a b≤t then {B with t:=half B.t right}
  else if b≤a then {B with a:=half B.a right}
  else {B with b:=half B.b right}

lemma cover {v : ℝ} {I : Interval} (h : fits v I) : ∃ o,fits v (half I o) := by
  by_cases hc : v≤((I.lo+I.hi)/2:ℚ)
  · exact ⟨false,h.1,hc⟩
  · exact ⟨true,le_of_not_ge hc,h.2⟩

lemma subdivide {v : Values} {B : Box} (h : Fits v B) : ∃ o,Fits v (branch B o) := by
  unfold branch
  dsimp only
  obtain ⟨hx,hy,ht,ha,hb⟩ := h
  split
  · obtain ⟨o,ho⟩ := cover hx
    exact ⟨o,ho,hy,ht,ha,hb⟩
  split
  · obtain ⟨o,ho⟩ := cover hy
    exact ⟨o,hx,ho,ht,ha,hb⟩
  split
  · obtain ⟨o,ho⟩ := cover ht
    exact ⟨o,hx,hy,ho,ha,hb⟩
  split
  · obtain ⟨o,ho⟩ := cover ha
    exact ⟨o,hx,hy,ht,ho,hb⟩
  · obtain ⟨o,ho⟩ := cover hb
    exact ⟨o,hx,hy,ht,ha,ho⟩

def zmax (B : Box) (badZ : Bool) : ℚ :=
  let zi := if badZ then min 1 (B.a.hi*B.x.hi+B.b.hi*B.y.hi-(B.a.lo+B.b.lo)*B.t.lo+100*tol) else 1
  let den := 1-2*min B.a.hi B.b.hi
  let m := B.a.hi*max 0 (B.a.hi*B.x.hi-B.b.lo*B.t.lo)+B.b.hi*max 0 (B.b.hi*B.y.hi-B.a.lo*B.t.lo)
  if 0<den then min zi ((m+100*tol)/den) else zi

def dmax (B : Box) (badZ : Bool) : ℚ :=
  zmax B badZ-max 0 (B.a.lo^2*B.x.lo+B.b.lo^2*B.y.lo-2*B.a.hi*B.b.hi*B.t.hi)+32*tol

def localBox (B : Box) : Prop :=
  19/20≤B.x.lo ∧ 19/20≤B.y.lo ∧ B.t.hi≤1/40 ∧ 3/10≤B.a.lo ∧ 3/10≤B.b.lo ∧ B.a.hi≤11/30 ∧ B.b.hi≤11/30

instance (B : Box) : Decidable (localBox B) := by unfold localBox; infer_instance

def closed (B : Box) (badZ : Bool) : Bool :=
  let S := B.a.lo+B.b.lo
  let X := B.x.hi+5*tol
  let Y := B.y.hi+5*tol
  let t := B.t.lo
  let K := X*Y-t^2
  let D := dmax B badZ
  decide (2<S ∨ (badZ=true ∧ localBox B) ∨
    (badZ=false ∧ B.x.lo-B.a.hi*B.x.hi-B.t.hi+B.b.lo*B.t.lo>100*tol) ∨
    K≤0 ∨ D≤0 ∨ (33/4)*K*D<(X+Y+2*t)*D+(1+S)^2*K)

def verify (badZ : Bool) : ℕ → Box → Bool
  | 0,B => closed B badZ
  | n+1,B => closed B badZ || (verify badZ n (branch B false) && verify badZ n (branch B true))

end LongTails.Proofs.SeparableLogisticCornerBoxes
