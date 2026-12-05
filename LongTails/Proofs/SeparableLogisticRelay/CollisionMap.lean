import Mathlib.Tactic
namespace LogisticUniformCollision
structure Frame where
  δ : ℝ
  θ : ℝ
  k : ℝ
  s : ℝ
namespace Frame
def a (f:Frame) := 1-f.δ
def b (f:Frame) := f.θ+f.k*f.δ
def K (f:Frame) := f.θ+2*f.k
def d (f:Frame) := f.a*f.θ-f.k*f.δ
def z (f:Frame) := f.b^2+f.k^2*(1-f.a^2)+f.s
lemma algebra (f:Frame) : f.b-f.K*f.δ=f.d ∧ f.b*f.θ+f.K*f.k*f.δ+f.s=f.z ∧
    f.z-f.d^2=f.s+(1-f.a^2)*(f.θ+f.k)^2 := by
  dsimp only [a,b,K,d,z]
  refine ⟨?_,?_,?_⟩ <;> ring
end Frame
structure State where
  lam : ℝ
  E : ℝ
  h : ℝ
namespace State
def add (w:State) (f:Frame) (x y z:ℝ) : State :=
  ⟨w.lam+x-y-f.θ*z,w.E+f.δ*(y-f.k*z),w.h+f.s*z⟩
def first (w:State) := w.lam+w.E
def second (w:State) (f:Frame) := -f.a*w.lam+w.E
def third (w:State) (f:Frame) := w.h-f.b*w.lam-f.K*w.E
def X (w:State) (f:Frame) (B:ℝ) := -(B*w.second f)
def Z (w:State) (f:Frame) (B:ℝ) := B*((w.add f 2 1 1).third f)
def S (w:State) (f:Frame) (B:ℝ) := w.Z f B+f.d*w.X f B
def oldReturn (w:State) (f:Frame) (x d:ℝ) := w.add f 7 (4+x) (4-d)
def firstD (w:State) (f:Frame) (x:ℝ) := w.add f 2 (x+1) 1
def A (f:Frame) (B:ℝ) := B*(f.a*(3-4*f.θ)+4*f.δ*(f.k-1))
def C (f:Frame) (B:ℝ) := B*(4*f.s-f.b*(3-4*f.θ)+4*f.K*f.δ*(f.k-1))
lemma first_pivot (w:State) (f:Frame) (B x:ℝ) :
    B*(firstD w f x).third f=w.Z f B+B*f.d*x := by
  unfold firstD Z third add Frame.b Frame.d Frame.a Frame.K;ring
lemma return_logits (w:State) (f:Frame) (B x z:ℝ) :
    (oldReturn w f x z).X f B=w.X f B+A f B-B*x+B*f.d*z ∧
    (oldReturn w f x z).Z f B=w.Z f B+C f B+B*f.d*x-B*f.z*z := by
  unfold oldReturn X Z A C second third add Frame.a Frame.b Frame.K Frame.z Frame.d Frame.a Frame.b
  constructor <;> ring
lemma axial (w:State) (f:Frame) (B x z:ℝ) :
    (oldReturn w f x z).S f B=w.S f B+C f B+f.d*A f B-B*(f.z-f.d^2)*z := by
  dsimp only [S];rw [(return_logits w f B x z).1,(return_logits w f B x z).2];ring
lemma drift (f:Frame) (B:ℝ) :
    C f B+f.d*A f B = B*(4*f.s+f.δ*((f.θ+f.k)*(1+f.a)*(4*f.θ-3)+
      4*(f.k-1)*(f.K+f.d))) := by
  dsimp [C,A,Frame.a,Frame.b,Frame.K,Frame.d,Frame.a];ring
noncomputable def start (f:Frame) : State := ⟨-f.θ/2,f.δ*(1-f.k)/2,f.s/2⟩
noncomputable def origin (f:Frame) := (start f).add f 2 1 1
noncomputable def nominal (f:Frame) (j:ℕ) : State := (origin f).add f (7*j) (4*j) (4*j)
lemma position (f:Frame) (j:ℕ) :
    let v:ℝ:=1.5+4*j
    (nominal f j).lam=(3/4-f.θ)*v-1/8 ∧ (nominal f j).E=v*f.δ*(1-f.k) ∧ (nominal f j).h=v*f.s := by
  dsimp [nominal,origin,start,add];refine ⟨?_,?_,?_⟩ <;> ring
end State
end LogisticUniformCollision
