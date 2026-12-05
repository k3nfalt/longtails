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

lemma undo (f : Frame) (p : State) (u v w : ℝ) :
    f.advance (f.advance p (-u) (-v) (-w)) u v w = p := by
  ext <;> dsimp only [advance] <;> ring

def pair (f : Frame) (p : State) (l₂ l₁ : ℝ) : State :=
  ⟨l₁, f.a^2*p.y+f.m*(f.a*p.x+l₂), p.h⟩

lemma pair_replay (f : Frame) (p : State) (l₂ l₁ : ℝ) :
    let v := f.score₂ p-l₂
    let u := p.x+f.a*v-l₁
    let q := f.pair p l₂ l₁
    q.x=l₁ ∧ f.score₂ (f.advance q u 0 0)=l₂ ∧
      f.advance (f.advance q u 0 0) 0 v 0=p := by
  intro v u q
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [q,pair,advance,score₂,u,v,m]
    ring
  · ext <;> dsimp only [q,pair,advance,score₂,u,v,m] <;> ring

noncomputable def pulse (f : Frame) (p : State) (l₃ : ℝ) :=
  (f.score₃ p + f.b - f.d - l₃)/f.z

noncomputable def reset (f : Frame) (p : State) (l₃ l₁ : ℝ) : State :=
  let t := f.pulse p l₃
  ⟨l₁, p.y - f.m + f.k*f.m*t, p.h-f.s*t⟩

lemma reset_replay (f : Frame) (hz : f.z ≠ 0) (p : State) (l₃ l₁ : ℝ) :
    let t := f.pulse p l₃
    let u := p.x-1+f.a+f.b*t-l₁
    let q := f.reset p l₃ l₁
    q.x=l₁ ∧ f.score₃ (f.advance q u 0 0)=l₃ ∧
      f.advance (f.advance (f.advance q u 0 0) 0 1 t) 1 0 0=p := by
  intro t u q
  have gate : f.z*t = f.score₃ p+f.b-f.d-l₃ := by
    dsimp only [t,pulse]
    field_simp
  refine ⟨rfl, ?_, ?_⟩
  · change f.score₃ (f.advance ⟨l₁,p.y-f.m+f.k*f.m*t,p.h-f.s*t⟩ u 0 0)=l₃
    dsimp only [score₃,advance,u]
    dsimp only [z,score₃,d] at gate
    linear_combination -gate
  · ext <;> dsimp only [q,reset,pulse,u,t,advance] <;> ring

def follow (f : Frame) (p : State) (v u : ℕ → ℝ) : ℕ → State
  | 0 => p
  | i+1 => f.pair (f.follow p v u i) (v i) (u i)

lemma follow_y (f : Frame) (p : State) (v u : ℕ → ℝ) {A : ℝ} (ha : |f.a| ≤ 1)
    (hp : |p.x| ≤ A) (hv : ∀ j, |v j| ≤ A) (hu : ∀ j, |u j| ≤ A) (i : ℕ) :
    |(f.follow p v u i).y - (f.a^2)^i*p.y| ≤ 2*A*(1-(f.a^2)^i) := by
  have aa := abs_le.mp ha
  have ma : 0 ≤ f.m := by dsimp only [m]; nlinarith only [mul_nonneg (by linarith only [aa.1] : 0 ≤ 1+f.a) (by linarith only [aa.2] : 0 ≤ 1-f.a)]
  have X (j : ℕ) : |(f.follow p v u j).x| ≤ A := by cases j with
    | zero => exact hp
    | succ j => exact hu j
  induction i with
  | zero => simp [follow]
  | succ i ih =>
    let r := f.follow p v u i
    have drive : |f.a*r.x+v i| ≤ 2*A := by
      apply (abs_add_le ..).trans
      rw [abs_mul]
      have q := (mul_le_mul_of_nonneg_right ha (abs_nonneg r.x)).trans_eq (one_mul _)
      linarith only [q,X i,hv i]
    have de : (f.follow p v u (i+1)).y - (f.a^2)^(i+1)*p.y =
        f.a^2*(r.y-(f.a^2)^i*p.y) + f.m*(f.a*r.x+v i) := by
      dsimp only [follow,pair,r];rw [pow_succ];ring
    rw [de]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg ma]
    have est := add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg f.a))
      (mul_le_mul_of_nonneg_left drive ma)
    apply est.trans_eq
    rw [pow_succ];dsimp only [m];ring

lemma junction (f : Frame) (v : ℝ) :
    let p := f.advance ⟨0,0,0⟩ (8*v-1/2) (7*v) v
    p.x=(8-7*f.a-f.b)*v-1/2 ∧ p.y=f.m*(7-f.k)*v ∧ p.h=f.s*v := by
  dsimp only [advance]; constructor
  · ring
  · constructor <;> ring

end Frame
end LongTails.Proofs.SeparableLogisticMixedEpoch
