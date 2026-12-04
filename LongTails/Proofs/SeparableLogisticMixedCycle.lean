import LongTails.Proofs.SeparableLogisticMixedEpoch

namespace LongTails.Proofs.SeparableLogisticMixedCycle

open SeparableLogisticMixedEpoch

structure Tape where
  pivot₃ : ℝ
  pivot₁ : ℝ
  pair₂ : ℕ → ℝ
  pair₁ : ℕ → ℝ

def Tape.small (l : Tape) (τ : ℝ) : Prop :=
  |l.pivot₃| ≤ τ ∧ |l.pivot₁| ≤ τ ∧ (∀ i, |l.pair₂ i| ≤ τ) ∧ ∀ i, |l.pair₁ i| ≤ τ

def Tape.distLe (l l' : Tape) (τ : ℝ) : Prop :=
  |l.pivot₃-l'.pivot₃| ≤ τ ∧ |l.pivot₁-l'.pivot₁| ≤ τ ∧
    (∀ i, |l.pair₂ i-l'.pair₂ i| ≤ τ) ∧ ∀ i, |l.pair₁ i-l'.pair₁ i| ≤ τ

noncomputable def after (f : Frame) (p : State) (l : Tape) (j : ℕ) :=
  f.follow (f.reset p l.pivot₃ l.pivot₁) l.pair₂ l.pair₁ j

lemma height (f : Frame) (p : State) (l : Tape) (j : ℕ) :
    (after f p l j).h = p.h-f.s*(f.pulse p l.pivot₃) := by
  induction j with
  | zero => rfl
  | succ i ih => exact ih

lemma x_bound (f : Frame) (p : State) (l : Tape) {τ : ℝ} (hl : l.small τ) (j : ℕ) :
    |(after f p l j).x| ≤ τ := by
  cases j with
  | zero => exact hl.2.1
  | succ i => exact hl.2.2.2 i

lemma x_dist (f g : Frame) (p q : State) (l l' : Tape) {τ : ℝ}
    (hl : l.distLe l' τ) (j : ℕ) :
    |(after f p l j).x-(after g q l' j).x| ≤ τ := by
  cases j with
  | zero => exact hl.2.1
  | succ i => exact hl.2.2.2 i

lemma decay (f : Frame) (p : State) (l : Tape) {τ : ℝ} (hl : l.small τ)
    (ha : |f.a| ≤ 1) (j : ℕ) :
    |(after f p l j).y-(f.a^2)^j*(p.y-f.m+f.k*f.m*f.pulse p l.pivot₃)| ≤
      2*τ*(1-(f.a^2)^j) :=
  f.follow_y _ _ _ ha hl.2.1 hl.2.2.1 hl.2.2.2 j

lemma decay_dist (f g : Frame) (p q : State) (l l' : Tape) {τ : ℝ}
    (hl : l.distLe l' τ) (ha : |f.a| ≤ 1) (he : f.a=g.a) (j : ℕ) :
    let r := f.reset p l.pivot₃ l.pivot₁
    let s := g.reset q l'.pivot₃ l'.pivot₁
    |((after f p l j).y-(after g q l' j).y) - (f.a^2)^j*(r.y-s.y)| ≤
      2*τ*(1-(f.a^2)^j) := by
  intro r s
  let d : State := ⟨r.x-s.x,r.y-s.y,r.h-s.h⟩
  let v (t : ℕ) := l.pair₂ t-l'.pair₂ t
  let u (t : ℕ) := l.pair₁ t-l'.pair₁ t
  have rep (i : ℕ) :
      (f.follow d v u i).x=(after f p l i).x-(after g q l' i).x ∧
      (f.follow d v u i).y=(after f p l i).y-(after g q l' i).y := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      constructor
      · rfl
      · change f.a^2* _+f.m*(f.a*_+_) = (f.a^2*(after f p l i).y+
          f.m*(f.a*(after f p l i).x+l.pair₂ i))-(g.a^2*(after g q l' i).y+
          g.m*(g.a*(after g q l' i).x+l'.pair₂ i))
        rw [ih.1, ih.2]
        dsimp only [Frame.m,v]
        rw [he]; ring
  rw [← (rep j).2]
  exact f.follow_y d v u ha hl.2.1 hl.2.2.1 hl.2.2.2 j

end LongTails.Proofs.SeparableLogisticMixedCycle
