import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ObtuseExecution

namespace LongTails.Proofs.SeparableLogisticObtuse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def next (G : ι→ι→ℝ) (i : ι) (v : ι→ℝ) := drop G i (v i) v

def endState (G : ι→ι→ℝ) : List ι → (ι→ℝ) → (ι→ℝ)
  | [], v => v
  | i::l, v => endState G l (next G i v)

lemma nextPos {G : ι→ι→ℝ} {f s : ℝ} (net : Network G f s) (i : ι)
    {v : ι→ℝ} (hv : ∀ j,0≤v j) : ∀j,0≤next G i v j :=
  drop_nonneg net.unit (fun i j ne=>(net.floor i j ne).trans (neg_nonpos.mpr net.angle)) hv i (hv i) le_rfl

lemma survives {G : ι→ι→ℝ} {f s : ℝ} (net : Network G f s) (l : List ι)
    {v : ι→ℝ} (hv : ∀ j,0≤v j) (j : ι) (outside : j∉l) : v j≤endState G l v j := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    have neq : j≠i := fun h => outside (List.mem_cons.mpr (Or.inl h))
    have t := ih (nextPos net i hv) (fun h=>outside (List.mem_cons_of_mem _ h))
    apply le_trans _ t
    change v j≤v j-v i*G i j
    linarith only [mul_nonpos_of_nonneg_of_nonpos (hv i)
      ((net.floor i j neq).trans (neg_nonpos.mpr net.angle))]

lemma finalPos {G : ι→ι→ℝ} {f s : ℝ} (net : Network G f s) (l : List ι)
    {v : ι→ℝ} (hv : ∀ j,0≤v j) : ∀j,0≤endState G l v j := by
  induction l generalizing v with
  | nil => exact hv
  | cons i l ih => exact ih (nextPos net i hv)

omit [Fintype ι] [DecidableEq ι] in
lemma pivots_mono (G : ι→ι→ℝ) {a b : ℝ} (hab : a≤b) (l : List ι) (v : ι→ℝ)
    (valid : pivots G b l v) : pivots G a l v := by
  induction l generalizing v with
  | nil => trivial
  | cons i l ih => exact ⟨hab.trans valid.1,ih _ valid.2⟩

omit [Fintype ι] [DecidableEq ι] in
lemma pivots_append (G : ι→ι→ℝ) (d : ℝ) (l k : List ι) (v : ι→ℝ) :
    pivots G d (l++k) v ↔ pivots G d l v ∧ pivots G d k (endState G l v) := by
  induction l generalizing v with
  | nil => simp [pivots,endState]
  | cons i l ih =>
    change (_ ∧ pivots G d (l++k) (next G i v)) ↔ (_ ∧ _) ∧ _
    rw [ih];simp only [and_assoc];rfl

omit [Fintype ι] [DecidableEq ι] in
lemma pivots_take {G : ι→ι→ℝ} {d : ℝ} (n : ℕ) {l : List ι} {v : ι→ℝ}
    (valid : pivots G d l v) : pivots G d (l.take n) v := by
  have span : pivots G d (l.take n++l.drop n) v := by simpa using valid
  exact ((pivots_append ..).mp span).1

omit [Fintype ι] [DecidableEq ι] in
lemma transfer {G : ι → ι → ℝ} {a : ℝ} {i j : ι} {v : ι → ℝ}
    (hv : ∀ k, 0 ≤ v k) (edge : G i j ≤ -a) : a*v i ≤ next G i v j := by
  change a*v i ≤ v j - v i * G i j
  linarith [mul_le_mul_of_nonneg_right edge (hv i),hv j]

end LongTails.Proofs.SeparableLogisticObtuse
