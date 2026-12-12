import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticMixedEpoch

structure Frame where
  a : ℝ
  b : ℝ
  k : ℝ
  s : ℝ

structure State where
  x : ℝ
  y : ℝ
  h : ℝ

@[ext] lemma State.extensionality {p q : State} (hx : p.x = q.x) (hy : p.y = q.y)
    (hh : p.h = q.h) : p = q := by cases p; cases q; congr

namespace Frame

def m (f : Frame) := 1-f.a^2
def d (f : Frame) := f.a*f.b-f.k*f.m
def z (f : Frame) := f.b^2+f.k^2*f.m+f.s

def score₂ (f : Frame) (p : State) := p.y-f.a*p.x
def score₃ (f : Frame) (p : State) := p.h-f.b*p.x-f.k*p.y

def advance (f : Frame) (p : State) (u v w : ℝ) : State :=
  ⟨p.x+u-f.a*v-f.b*w, p.y+f.m*(v-f.k*w), p.h+f.s*w⟩

lemma observed (f : Frame) (p : State) (u v w : ℝ) :
    (f.advance p u v w).x = p.x+u-f.a*v-f.b*w ∧
    f.score₂ (f.advance p u v w) = f.score₂ p-f.a*u+v+f.d*w ∧
    f.score₃ (f.advance p u v w) = f.score₃ p-f.b*u+f.d*v+f.z*w := by
  refine ⟨rfl, ?_, ?_⟩ <;> dsimp only [advance,score₂,score₃,m,d,z] <;> ring

end Frame
end LongTails.Proofs.SeparableLogisticMixedEpoch
