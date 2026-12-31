import LongTails.Proofs.PowerMarginPanelRecords

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

variable {L α : ℝ} {G : Grid k d} {P Q : Memory k d}
    {x : Point d} {xs : List (Point d)}

structure Record (L α : ℝ) (G : Grid k d) (P : Memory k d) (xs : List (Point d)) where
  row : Fin xs.length → Entry k d
  ok : ∀ t, (row t).fits L α (xs.get t) G
  start : ∀ t, P ≤ (row t).P
  order : ∀ t u, t < u → (row t).nextMem (xs.get t) ≤ (row u).P

namespace Record

noncomputable def blank (L α : ℝ) (G : Grid k d) (P : Memory k d) (xs : List (Point d)) :
    Record L α G P xs where
  row _ := ⟨P,∅,0⟩
  ok _ := Or.inl rfl
  start _ := le_rfl
  order _ _ _ := by intro i; simp [Entry.nextMem,store]

noncomputable def cons {e : Entry k d} (he : e.fits L α x G) (hp : P ≤ e.P)
    (hq : e.nextMem x ≤ Q) (R : Record L α G Q xs) : Record L α G P (x::xs) where
  row := Fin.cons e R.row
  ok := by
    intro t
    refine Fin.cases ?_ (fun i => ?_) t
    · simpa using he
    simpa using R.ok i
  start := by
    intro t
    refine Fin.cases ?_ (fun i => ?_) t
    · simpa using hp
    have hh := hp.trans ((retained e.P x e.J).trans (hq.trans (R.start i)))
    simpa using hh
  order := by
    intro t u
    refine Fin.cases ?_ (fun j => ?_) u
    · simp
    refine Fin.cases ?_ (fun i => ?_) t
    · simpa using hq.trans (R.start j)
    simpa using R.order i j

noncomputable def count (R : Record L α G P xs) :=
  ∑ t, (R.row t).J.card

lemma bound (R : Record L α G P xs) : R.count ≤ xs.length*k := by
  refine (sum_le_sum (s:=univ) (fun t => fun _ => show (R.row t).J.card ≤ k from
    by simpa using (R.row t).J.card_le_univ)).trans_eq ?_
  simp

lemma first {e : Entry k d} (he : e.fits L α x G) (hp : P ≤ e.P)
    (hq : e.nextMem x ≤ Q) (R : Record L α G Q xs) :
    (R.cons he hp hq).count = e.J.card + R.count := by
  simp [count,cons,Fin.sum_univ_succ]

end Record

noncomputable def capacity (L α : ℝ) (G : Grid k d) (P : Memory k d) (xs : List (Point d)) :=
  sSup (Set.range (Record.count (L:=L) (α:=α) (G:=G) (P:=P) (xs:=xs)))

lemma cap_bdd :
    BddAbove (Set.range (Record.count (L:=L) (α:=α) (G:=G) (P:=P) (xs:=xs))) := by
  refine ⟨xs.length*k,?_⟩
  rintro _ ⟨R,rfl⟩
  exact R.bound

lemma cap_hit : ∃ R : Record L α G P xs, R.count = capacity L α G P xs :=
  Nat.sSup_mem ⟨_,Set.mem_range_self (Record.blank L α G P xs)⟩ cap_bdd

lemma cap_step {e : Entry k d} (he : e.fits L α x G) (hp : P ≤ e.P)
    (hq : e.nextMem x ≤ Q) :
    e.J.card + capacity L α G Q xs ≤ capacity L α G P (x::xs) := by
  obtain ⟨R,h⟩ := cap_hit (L:=L) (α:=α) (G:=G) (P:=Q) (xs:=xs)
  rw [←h,←R.first he hp hq]
  exact le_csSup cap_bdd (Set.mem_range_self _)

lemma cap_bound (hL : 2^10 ≤ L) (ha : exp (-(2*L)) ≤ α)
    (hx : ∀ t, ‖xs.get t‖ ≤ 1) :
    (capacity L α G P xs : ℝ) ≤ 2^21*(8*L)^2*log (bank L α xs.get G) := by
  obtain ⟨R,h⟩ := cap_hit (L:=L) (α:=α) (G:=G) (P:=P) (xs:=xs)
  rw [←h,Record.count,Nat.cast_sum]
  exact record_bound hL ha hx R.ok R.order

end LongTails.Proofs.PowerMarginPanel
