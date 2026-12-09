import LongTails.Proofs.SeparableLogisticFourPoint.FourBox

namespace LongTails.Proofs.SeparableLogisticBlockShooting

open Set

abbrev Index (E A B : Type*) (N : ℕ) := E ⊕ ((Fin N × A) ⊕ (Fin N × B))
abbrev Box (I : Type*) := Icc (0 : I → ℝ) 1

def elapsed (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => elapsed d n + d n

lemma chain {S : Type*} (f : S → S) (w : ℕ → S) (good : S → Prop) (d : ℕ → ℕ) (N : ℕ)
    (block : ∀ i<N, f^[d i] (w i)=w (i+1) ∧ ∀ j<d i, good (f^[j] (w i))) :
    f^[elapsed d N] (w 0)=w N ∧ ∀ t<elapsed d N, good (f^[t] (w 0)) := by
  induction N with
  | zero => simp [elapsed]
  | succ N ih =>
    have ⟨end',safe⟩ := ih (fun i h=>block i (by omega))
    obtain ⟨last,inside⟩ := block N (by omega)
    constructor
    · rw [elapsed,Nat.add_comm,Function.iterate_add_apply,end',last]
    · intro t ht
      by_cases early : t < elapsed d N
      · exact safe t early
      let i := t-elapsed d N
      have eq : t=i+elapsed d N := by dsimp only [i];omega
      have il : i<d N := by change t<elapsed d N+d N at ht;omega
      rw [eq,Function.iterate_add_apply,end'];exact inside i il

def faces {I : Type*} (i : I) (g : Box I → ℝ) : Prop :=
  Continuous g ∧ (∀ x, x.val i=0 → 0 ≤ g x) ∧ (∀ x, x.val i=1 → g x ≤ 0)

lemma shoot {E A B S : Type*} [Fintype E] [Fintype A] [Fintype B] {N : ℕ}
    (aux : Box (Index E A B N) → E → ℝ)
    (outgoing : Box (Index E A B N) → Fin N → A → ℝ)
    (incoming : Box (Index E A B N) → Fin N → B → ℝ)
    (aFaces : ∀ e, faces (.inl e) (fun x=>aux x e))
    (oFaces : ∀ i a, faces (.inr (.inl (i,a))) (fun x=>outgoing x i a))
    (iFaces : ∀ i b, faces (.inr (.inr (i,b))) (fun x=>incoming x i b))
    (d : ℕ → ℕ) (step : Box (Index E A B N) → S → S)
    (node : Box (Index E A B N) → ℕ → S) (good : Box (Index E A B N) → S → Prop)
    (localStep : ∀ x, (∀ e, aux x e=0) → ∀ i : Fin N,
      (∀ a, outgoing x i a=0) → (∀ b, incoming x i b=0) →
      (step x)^[d i] (node x i) = node x (i.val+1) ∧ ∀ j<d i, good x ((step x)^[j] (node x i))) :
    ∃ x, (∀ e, aux x e=0) ∧ (∀ i a, outgoing x i a=0) ∧ (∀ i b, incoming x i b=0) ∧
      (step x)^[elapsed d N] (node x 0)=node x N ∧
      ∀ t<elapsed d N, good x ((step x)^[t] (node x 0)) := by
  let F (x : Box (Index E A B N)) : Index E A B N → ℝ :=
    Sum.elim (aux x) (Sum.elim (fun z=>outgoing x z.1 z.2) (fun z=>incoming x z.1 z.2))
  have all (i : Index E A B N) : faces i (fun x=>F x i) := by
    rcases i with e | (⟨i,a⟩ | ⟨i,b⟩)
    · exact aFaces e
    · exact oFaces i a
    · exact iFaces i b
  obtain ⟨x,zero⟩ := SeparableLogisticBoxShooting.zero F (continuous_pi (fun i=>(all i).1))
    (fun x i=>(all i).2.1 x) (fun x i=>(all i).2.2 x)
  have a (e) : aux x e=0 := zero (.inl e)
  have o (i) (j) : outgoing x i j=0 := zero (.inr (.inl (i,j)))
  have h (i) (j) : incoming x i j=0 := zero (.inr (.inr (i,j)))
  refine ⟨x,a,o,h,chain (step x) (node x) (good x) d N ?_⟩
  intro i hi
  exact localStep x a ⟨i,hi⟩ (o _) (h _)

end LongTails.Proofs.SeparableLogisticBlockShooting
