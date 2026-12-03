import LongTails.Algorithms.BatchedOrderFrame
import LongTails.Proofs.SampledQueryPlan

open OracleTemplate

namespace LongTails.Proofs.BatchedOrderPlan

open QueryPlan

inductive Follows {Q R U : Type*} (valid : Q → R → Prop) :
    {k : ℕ} → QueryPlan Q R U k → U → Prop where
  | done (u : U) : Follows valid (.done u) u
  | ask {k : ℕ} {q : Q} {f : R → QueryPlan Q R U k} {r : R} {u : U} :
    valid q r → Follows valid (f r) u → Follows valid (.ask q f) u

lemma follows_bind {Q R U V : Type*} {valid : Q → R → Prop} {k m : ℕ}
    (p : QueryPlan Q R U k) (f : U → QueryPlan Q R V m) {v : V} :
    Follows valid (bind p f) v ↔ ∃ u, Follows valid p u ∧ Follows valid (f u) v := by
  induction p with
  | done u =>
    constructor
    · intro h; exact ⟨u, .done _, h⟩
    · rintro ⟨_, h, h'⟩
      cases h
      exact h'
  | ask q g ih =>
    constructor
    · intro h
      cases h with
      | @ask _ _ _ r _ hr ht =>
        obtain ⟨u, hu, hv⟩ := (ih r).mp ht
        exact ⟨u, .ask hr hu, hv⟩
    · rintro ⟨u, hu, hv⟩
      cases hu with
      | @ask _ _ _ r _ hr ht =>
        exact .ask hr ((ih r).mpr ⟨_, ht, hv⟩)

lemma follows_map {Q R U V : Type*} {valid : Q → R → Prop} {k : ℕ}
    (p : QueryPlan Q R U k) (f : U → V) {v : V} :
    Follows valid (map f p) v ↔ ∃ u, Follows valid p u ∧ f u = v := by
  induction p with
  | done u =>
    constructor
    · intro h; cases h; exact ⟨_, .done _, rfl⟩
    · rintro ⟨_, h, rfl⟩; cases h; exact .done _
  | ask q g ih =>
    constructor
    · intro h
      cases h with
      | @ask _ _ _ r _ hr ht =>
        obtain ⟨u, hu, he⟩ := (ih r).mp ht
        exact ⟨u, .ask hr hu, he⟩
    · rintro ⟨u, hu, rfl⟩
      cases hu with
      | @ask _ _ _ r _ hr ht =>
        exact .ask hr ((ih r).mpr ⟨_, ht, rfl⟩)

lemma follows_traverse {Q R U : Type*} {valid : Q → R → Prop} {b : ℕ}
    (k : ℕ) (p : Fin k → QueryPlan Q R U b) (u : List U) (h : Follows valid (traverse k p) u) :
    ∃ f : Fin k → U, u = List.ofFn f ∧ ∀ i, Follows valid (p i) (f i) := by
  induction k generalizing u with
  | zero =>
    cases h
    exact ⟨Fin.elim0, by simp, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨v, hv, ht⟩ := (follows_bind _ _).mp h
    obtain ⟨tl, htl, rfl⟩ := (follows_map _ _).mp ht
    obtain ⟨f, rfl, hf⟩ := ih _ _ htl
    refine ⟨Fin.cons v f, by simp [List.ofFn_succ], ?_⟩
    intro i
    exact Fin.cases hv (fun j => hf j) i

lemma single_ask {Q R : Type*} (valid : Q → R → Prop) (q : Q) (r : R)
    (h : Follows valid (.ask q .done : QueryPlan Q R R 1) r) : valid q r := by
  cases h with
  | ask hh ht => cases ht; exact hh

end LongTails.Proofs.BatchedOrderPlan
