import LongTails.Algorithms.FeedbackPackets
import Mathlib.Tactic

namespace LongTails.Proofs.FeedbackColoring

open LongTails.Algorithms.FeedbackPackets

variable {d : ℕ}

lemma cut {n m : ℕ} {l r : List Bool}
    (h : List.replicate n true ++ false :: l = List.replicate m true ++ false :: r) :
    n = m ∧ l = r := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg Nat.succ (ih h).1, (ih h).2⟩

lemma unique {x y : Code d} {l r : List Bool} (h : unary x ++ l = unary y ++ r) : x = y := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    simp only [unary, List.cons_append, List.append_assoc, List.cons.injEq, decide_eq_decide] at h
    obtain ⟨he,ht⟩ := cut h.2
    have hh : x 0 = y 0 := by have := h.1; omega
    have ha : Fin.tail x = Fin.tail y := ih ht
    exact (Fin.cons_self_tail x).symm.trans (by rw [hh, ha, Fin.cons_self_tail])

lemma length (z : Code d) : (unary z).length = 2 * d + size z := by
  induction d with
  | zero => simp [unary, size]
  | succ d ih =>
    simp only [unary, List.length_cons, List.length_append, List.length_replicate, ih, size]
    rw [Fin.sum_univ_succ (n := d) (fun i => (z i).natAbs)]
    simp only [Fin.tail]
    omega

lemma small {B : ℕ} (z : Code d) (h : size z ≤ 2 * B) :
    ∃ bits : Fin (width d B) → Bool, ∃ suffix, List.ofFn bits = unary z ++ suffix := by
  let l := unary z ++ List.replicate (width d B - (unary z).length) false
  have hl : l.length = width d B := by
    simp only [l, List.length_append, List.length_replicate, length, width]
    omega
  suffices ∃ bits : Fin (width d B) → Bool, List.ofFn bits = l by
    obtain ⟨bits,hb⟩ := this
    exact ⟨bits, _, hb⟩
  rw [← hl]
  exact ⟨l.get, List.ofFn_get l⟩

lemma size_sub (x y : Code d) : size (x-y) ≤ size x + size y := by
  unfold size
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simp only [Pi.sub_apply]; omega

lemma size_rev (x y : Code d) : size (x-y) = size (y-x) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  omega

lemma spare (d B : ℕ) (f : (Fin (width d B) → Bool) → Ink d B) :
    ∃ c, ∀ t, c ≠ f t := by
  by_contra! h
  have hs : Function.Surjective f := fun c => by obtain ⟨t,ht⟩ := h c; exact ⟨t,ht.symm⟩
  have hle := Fintype.card_le_of_surjective f hs
  simp [Ink, pow_succ] at hle

lemma paintable (d B : ℕ) : ∃ paint : Code d → Ink d B, admissible B paint := by
  classical
  obtain ⟨idx, hi⟩ := Countable.exists_injective_nat (Code d)
  let r := fun x y => idx x < idx y
  have wf : WellFounded r := (measure idx).wf
  let forbidden (x : Code d) (past : ∀ y, r y x → Ink d B)
      (bits : Fin (width d B) → Bool) : Ink d B :=
    if h : ∃ y, r y x ∧ ∃ l, List.ofFn bits = unary (x-y) ++ l then
      past h.choose h.choose_spec.1 else fun _ => false
  let F := fun x past => (spare d B (forbidden x past)).choose
  let c : Code d → Ink d B := wf.fix F
  have different (x y : Code d) (hy : r y x) (hs : size (x-y) ≤ 2*B) : c x ≠ c y := by
    obtain ⟨t,l,ht⟩ := small _ hs
    have h : ∃ z, r z x ∧ ∃ l, List.ofFn t = unary (x-z) ++ l := ⟨y,hy,l,ht⟩
    obtain ⟨_,l',ht'⟩ := h.choose_spec
    have eq : h.choose = y := sub_right_inj.mp (unique (ht'.symm.trans ht))
    have hh := (spare d B (forbidden x (fun z _ => c z))).choose_spec t
    unfold forbidden at hh
    rw [dite_eq_left h] at hh
    change _ ≠ c h.choose at hh
    rw [eq] at hh
    change wf.fix F x ≠ _
    rw [wf.fix_eq]
    exact hh
  refine ⟨c, ?_⟩
  intro x y hs he
  rcases lt_trichotomy (idx x) (idx y) with h|h|h
  · exact (different y x h ((size_rev y x).le.trans hs) he.symm).elim
  · exact hi h
  · exact (different x y h hs he).elim

lemma recover {k B : ℕ} (own z : Code d) (h : k = 0 → size (z + own) ≤ B) :
    unpack B k own (wire B k z) = z := by
  have hx : ∃ w, wire B k w = wire B k z ∧ (k = 0 → size (w + own) ≤ B) := ⟨z,rfl,h⟩
  unfold unpack
  rw [dite_eq_left hx]
  have he := List.append_cancel_right hx.choose_spec.1
  by_cases hk : k = 0
  · simp only [pack, ite_eq_left hk] at he
    have ha : admissible B (color d B) := by
      unfold color
      rw [dite_eq_left (paintable d B)]
      exact (paintable d B).choose_spec
    have hh := size_sub (hx.choose + own) (z + own)
    rw [add_sub_add_right_eq_sub] at hh
    exact ha _ _ (hh.trans (by linarith [hx.choose_spec.2 hk, h hk])) (List.ofFn_injective he)
  · simp only [pack, ite_eq_right hk] at he
    exact unique (congrArg (fun l => l ++ []) he)

end LongTails.Proofs.FeedbackColoring
