import LongTails.Proofs.PowerMarginPrefix

open Finset

namespace LongTails.Proofs.PowerMarginPanel

open PowerMarginPrefix

variable {n : ℕ} (T : Trial n)

def put (i : Fin n) (t : Tape n) (o : Bool) := Function.update t i o

lemma put_past (i : Fin n) (t : Tape n) (o : Bool) : Same i t (put i t o) := by
  intro j hj
  simp [put,show j ≠ i by omega]

noncomputable def suffixProb : ℕ → Tape n → Tape n → ℝ
  | 0 => fun t u => if t=u then 1 else 0
  | j+1 => fun t u =>
    if hj : j < n then
      let i : Fin n := ⟨n-(j+1),by omega⟩
      T.p i t true * suffixProb j (put i t true) u + T.p i t false * suffixProb j (put i t false) u
    else 0

lemma visit_pos (j : ℕ) (t u : Tape n) : 0 ≤ suffixProb T j t u := by
  induction j generalizing t with
  | zero => simp only [suffixProb]; split <;> norm_num
  | succ j ih =>
    rw [suffixProb]
    split
    · exact add_nonneg (mul_nonneg (T.nonneg _ _ _) (ih _)) (mul_nonneg (T.nonneg _ _ _) (ih _))
    exact le_rfl

lemma suffix_total (j : ℕ) (h : j ≤ n) (t : Tape n) : ∑ u, suffixProb T j t u = 1 := by
  induction j generalizing t with
  | zero => simp [suffixProb]
  | succ j ih =>
    simp only [suffixProb,dite_eq_left (show j < n by omega),sum_add_distrib,←mul_sum,
      ih (by omega),mul_one,T.sum]

lemma visit_past (j : ℕ) (hj : j ≤ n) : Past (n-j) (suffixProb T j) := by
  induction j with
  | zero => simpa using finish (suffixProb T 0)
  | succ j ih =>
    intro t u h
    let i : Fin n := ⟨n-(j+1),by omega⟩
    have he (o : Bool) : suffixProb T j (put i t o) = suffixProb T j (put i u o) := by
      apply ih (by omega)
      intro l hl
      by_cases hh : l = i
      · simp [put,hh]
      have hv : l.val ≠ n-(j+1) := fun eq => hh (Fin.ext eq)
      simp [put,hh,h l (by omega)]
    funext y
    have hg := T.known i t u h
    unfold i at he hg
    simp only [suffixProb,dite_eq_left (show j < n by omega),hg,he]

lemma visit_same (j : ℕ) {t u : Tape n} (h : suffixProb T j t u ≠ 0) : Same (n-j) t u := by
  induction j generalizing t with
  | zero =>
    have he : t=u := by simpa [suffixProb] using h
    exact fun _ _ => by rw [he]
  | succ j ih =>
    by_cases hj : j < n
    · let i : Fin n := ⟨n-(j+1),by omega⟩
      obtain ⟨o,ho⟩ : ∃ o, suffixProb T j (put i t o) u ≠ 0 := by
        by_contra! he
        unfold i at he
        simp [suffixProb,hj,he] at h
      intro l hl
      exact (put_past i t o l hl).trans (ih ho l (by omega))
    simp [suffixProb,hj] at h

end LongTails.Proofs.PowerMarginPanel
