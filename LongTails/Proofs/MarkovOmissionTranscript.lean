import LongTails.Proofs.MarkovOmissionCounting

open scoped Classical
open Finset

namespace LongTails.Proofs.MarkovOmission

open AbcHardFunction AbcHardOracle

variable {d n M D s : ℕ} {St : Type*}

def changes {Z : Type} [DecidableEq Z] (z : ℕ → Z) : ℕ → ℕ
  | 0 => 0
  | t+1 => changes z t + if z t = z (t+1) then 0 else 1

lemma hidden_antitone (z : ℕ → Fin s → Fin M) {t u : ℕ} (htu : t ≤ u)
    (ia : Fin (n+1) × Fin M) (h : hidden (changes z u) (z u) ia) :
    hidden (changes z t) (z t) ia := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    apply ih
    rw [changes] at h
    by_cases e : z u = z (u+1)
    · simpa only [e, ite_true, Nat.add_zero] using h
    · rw [ite_eq_right e] at h
      exact Or.inl (by unfold hidden at h; omega)

variable (A : Layout d (n+1) M D) (c : Fin D)
  (z : ℕ → Fin s → Fin M) (Q : St → Space d) (U : St → Space d → St) (a : St)

noncomputable def traceState (w : Word (n+1) M D) : ℕ → St
  | 0 => a
  | t+1 =>
    let b := traceState w t
    U b (masked A w c (Q b) (z t))

noncomputable def observe (N : ℕ) (P : St → Space d) (w : Word (n+1) M D) (t : ℕ) :=
  (if t = N then P else Q) (traceState A c z Q U a w t)

def safe (N : ℕ) (P : St → Space d) (w : Word (n+1) M D) (t : ℕ) :=
  let x := observe A c z Q U a N P w t
  ‖x‖ ≤ 2 * radius n → quiet A w (changes z t) (z t) x

variable (hM : 0 < M)
  (ht : (Real.sqrt M)⁻¹ * (s * 2) * (2 * radius n) ≤ 1/16)
include hM ht

lemma trace_eq (N : ℕ) (P : St → Space d) (w v : Word (n+1) M D)
    (t : ℕ) (h : t ≤ N)
    (he : ∀ j, ¬hidden (n := n) (changes z t) (z t) j → w j = v j)
    (hw : ∀ k < t, safe A c z Q U a N P w k)
    (hv : ∀ k < t, safe A c z Q U a N P v k) :
    traceState A c z Q U a w t = traceState A c z Q U a v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hj : ∀ j, ¬hidden (n := n) (changes z t) (z t) j → w j = v j :=
      fun j hn => he j (fun e => hn (hidden_antitone z (Nat.le_succ t) j e))
    have hi := ih (by omega) hj (fun k hk => hw k (by omega)) (fun k hk => hv k (by omega))
    have h1 := hw t (by omega)
    have h2 := hv t (by omega)
    simp only [safe, observe, ite_eq_right (show t ≠ N by omega), hi] at h1 h2
    simp only [traceState, hi]
    congr 1
    by_cases hx : ‖Q (traceState A c z Q U a v t)‖ ≤ 2 * radius n
    · exact masked_congr A w hM c _ _ _ ht v hj (h1 hx) (h2 hx)
    · simp [masked, hx, force_outside A _ _ (le_of_not_ge hx)]

lemma bad_count (N : ℕ) (P : St → Space d) :
    ((D : ℝ) * (cutoff M)^2) * (∑ w, if ∃ t : Fin (N+1), ¬safe A c z Q U a N P w t
      then (1 : ℝ) else 0) ≤
      Fintype.card (Fin (N+1)) * (Fintype.card (Fin (n+1) × Fin M) *
        (Fintype.card (Word (n+1) M D) * (2 * radius n)^2 : ℝ)) := by
  let F := fun (t : Fin (N+1)) (j : Fin (n+1) × Fin M) (w : Word (n+1) M D) =>
    (∀ k < t.val, safe A c z Q U a N P w k) ∧ hidden (changes z t) (z t) j ∧
    ‖observe A c z Q U a N P w t‖ ≤ 2 * radius n ∧
    cutoff M < |slots A w (observe A c z Q U a N P w t) j.1 j.2|
  have he (w : Word (n+1) M D) :
      (∃ t : Fin (N+1), ¬safe A c z Q U a N P w t) ↔ ∃ t, ∃ j, F t j w := by
    constructor
    · rintro ⟨t,hw⟩
      have hex : ∃ k, ¬safe A c z Q U a N P w k := ⟨_,hw⟩
      let k0 := Nat.find hex
      have hk : ¬safe A c z Q U a N P w k0 := Nat.find_spec hex
      simp only [safe, quiet] at hk
      push Not at hk
      obtain ⟨hb,j,hj,hc⟩ := hk
      exact ⟨⟨Nat.find hex,lt_of_le_of_lt (Nat.find_min' hex hw) t.isLt⟩,j,
        fun k h => of_not_not (Nat.find_min hex h),hj,hb,hc⟩
    · rintro ⟨t,j,_,hj,hb,hc⟩
      exact ⟨t, fun hw => not_lt.mpr (hw hb j hj) hc⟩
  simp_rw [he]
  refine any_count (fun t w => ∃ j, F t j w) ((D : ℝ) * (cutoff M)^2) _ (by positivity) ?_
  intro t
  refine any_count (F t) ((D : ℝ) * (cutoff M)^2) _ (by positivity) ?_
  intro j
  rw [mul_right_comm]
  apply fiber_count A j (F t j) (fun w => observe A c z Q U a N P w t)
  · exact fun _ h => h.2.2.1
  · exact fun _ h => h.2.2.2
  intro w v hw hv heq
  unfold observe
  rw [trace_eq A c z Q U a hM ht N P w v t (by omega)
    (fun k hk => heq k (by rintro rfl; exact hk hw.2.1)) hw.1 hv.1]

end LongTails.Proofs.MarkovOmission
