import LongTails.Proofs.PowerMarginPanelPath

open Finset

namespace LongTails.Proofs.PowerMarginPanel

open PowerMarginPrefix

variable {n : ℕ} (T : Trial n)

lemma visit_avg (j : ℕ) (hj : j ≤ n) (u : Tape n) :
    ∑ t, T.mass (n-j) t * suffixProb T j t u = T.mass n u := by
  induction j with
  | zero => simp [suffixProb]
  | succ j ih =>
    let i : Fin n := ⟨n-(j+1),by omega⟩
    let f (t : Tape n) (o : Bool) := suffixProb T j (put i t o) u
    have hf : Past i f := by
      intro t v he
      funext o
      refine congrFun (visit_past T j (by omega) (put i t o) (put i v o) ?_) u
      intro l hl
      by_cases hh : l = i
      · simp [put,hh]
      have hu : l.val ≠ n-(j+1) := fun eq => hh (Fin.ext eq)
      simp [put,hh,he l (show l.val < n-(j+1) by omega)]
    have ht := T.mean i f hf
    have hp (t : Tape n) : f t (t i) = suffixProb T j t u := by simp [f,put]
    simp only [hp,show i.val+1 = n-j by dsimp [i]; omega,ih (by omega)] at ht
    rw [ht]
    simp only [suffixProb,dite_eq_left (show j < n by omega),f,i]

lemma visit_root (t u : Tape n) : suffixProb T n t u = T.mass n u := by
  have he (v : Tape n) : suffixProb T n v = suffixProb T n t :=
    visit_past T n le_rfl v t (by intro; simp)
  have hh := visit_avg T n le_rfl u
  conv at hh =>
    lhs
    arg 2
    ext v
    rw [he v]
  rwa [←sum_mul,T.total _ (by omega),one_mul] at hh

end LongTails.Proofs.PowerMarginPanel
