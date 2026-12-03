import LongTails.Proofs.SeparableLogisticFiring

open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticSchedule

variable {ι : Type*} [DecidableEq ι]

def run (a : ℝ) : List ι → (ι → ℝ) → (ι → ℝ)
  | [], v => v
  | i :: l, v => run a l (fire a i v)

def above (a δ : ℝ) : List ι → (ι → ℝ) → Prop
  | [], _ => True
  | i :: l, v => δ ≤ v i ∧ above a δ l (fire a i v)

def repeats (m : ℕ) (l : List ι) : List ι := (List.replicate m l).flatten

def schedule (m : ℕ) : ι → List ι → List ι
  | i, [] => [i]
  | i, j :: tail => repeats m (i :: schedule m j tail)

lemma run_append (a : ℝ) (l k : List ι) (v : ι → ℝ) :
    run a (l ++ k) v = run a k (run a l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => exact ih (fire a i v)

lemma above_append (a δ : ℝ) (l k : List ι) (v : ι → ℝ) :
    above a δ (l ++ k) v ↔ above a δ l v ∧ above a δ k (run a l v) := by
  induction l generalizing v with
  | nil => simp [above, run]
  | cons i l ih => simp [above, run, ih, and_assoc]

lemma above_mono (a : ℝ) {δ δ' : ℝ} (h : δ ≤ δ') (l : List ι) (v : ι → ℝ)
    (hv : above a δ' l v) : above a δ l v := by
  induction l generalizing v with
  | nil => trivial
  | cons i l ih => exact ⟨h.trans hv.1, ih _ hv.2⟩

lemma run_nonneg {a : ℝ} (ha : 0 ≤ a) (l : List ι) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) : ∀ i, 0 ≤ run a l v i := by
  induction l generalizing v with
  | nil => exact hv
  | cons i l ih => exact ih (fire_nonneg ha i hv)

lemma preserved {a : ℝ} (ha : 0 ≤ a) (l : List ι) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (i : ι) (hi : i ∉ l) : v i ≤ run a l v i := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    have h : i ≠ j ∧ i ∉ l := by simpa using hi
    calc
      v i ≤ fire a j v i := by rw [fire_other _ h.1]; linarith [mul_nonneg ha (hv j)]
      _ ≤ _ := ih (fire_nonneg ha j hv) h.2

omit [DecidableEq ι] in
lemma repeats_succ (m : ℕ) (l : List ι) : repeats (m + 1) l = l ++ repeats m l := by
  simp [repeats, List.replicate_succ]

omit [DecidableEq ι] in
lemma length_repeats (m : ℕ) (l : List ι) : (repeats m l).length = m * l.length := by
  induction m with
  | zero => simp [repeats]
  | succ m ih => rw [repeats_succ, List.length_append, ih, Nat.succ_mul]; omega

omit [DecidableEq ι] in
lemma schedule_length (m : ℕ) (i : ι) (tail : List ι) :
    m ^ tail.length ≤ (schedule m i tail).length := by
  induction tail generalizing i with
  | nil => simp [schedule]
  | cons j t ih =>
    simp only [schedule, length_repeats, List.length_cons, pow_succ]
    have h := Nat.mul_le_mul_left m (ih j)
    nlinarith


omit [DecidableEq ι] in
lemma schedule_head (m : ℕ) (hm : 0 < m) (i : ι) (t : List ι) :
    ∃ k, schedule m i t = i :: k := by
  cases t with
  | nil => exact ⟨[], rfl⟩
  | cons j t =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    unfold schedule
    rw [repeats_succ]
    exact ⟨_, rfl⟩

omit [DecidableEq ι] in
lemma schedule_from (m : ℕ) (i : ι) (t : List ι) {j : ι} (hj : j ∈ schedule m i t) :
    j ∈ i :: t := by
  induction t generalizing i with
  | nil => simpa [schedule] using hj
  | cons k t ih =>
    unfold schedule repeats at hj
    obtain ⟨l, hl, hj⟩ := List.mem_flatten.mp hj
    have he := List.eq_of_mem_replicate hl
    subst l
    rcases List.mem_cons.mp hj with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (ih k h))

lemma repeat_above {a C d : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (l : List ι) (i : ι) (m : ℕ)
    (hb : ∀ v : ι → ℝ, (∀ j, 0 ≤ v j) →
      above a (C * v i) l v ∧ d * v i ≤ run a l v i)
    (v : ι → ℝ) (hv : ∀ j, 0 ≤ v j) :
    above a (C * d ^ m * v i) (repeats m l) v := by
  induction m generalizing v with
  | zero => trivial
  | succ m ih =>
    rw [repeats_succ, above_append]
    obtain ⟨h₁, h₂⟩ := hb v hv
    constructor
    · apply above_mono a _ l v h₁
      calc
        _ ≤ C * 1 * v i := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hd hd') hC) (hv i)
        _ = _ := by ring
    · apply above_mono a _ _ _ (ih (run a l v) (run_nonneg ha l hv))
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hC (pow_nonneg hd m))]

lemma schedule_above {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (m : ℕ) (hm : 0 < m)
    (i : ι) (t : List ι) (hn : (i :: t).Nodup) (v : ι → ℝ) (hv : ∀ j, 0 ≤ v j) :
    above a (a ^ ((2 * m + 1) * t.length) * v i) (schedule m i t) v := by
  induction t generalizing i v with
  | nil => simp [above, schedule]
  | cons j t ih =>
    let b := a ^ ((2*m+1)*t.length)
    have hb : 0 ≤ b := pow_nonneg ha _
    have hb' : b ≤ 1 := pow_le_one₀ ha ha'
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    have hij : i ≠ j := by intro h; exact hi (List.mem_cons.mpr (Or.inl h))
    have hblock (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) :
        above a ((b*a) * w i) (i :: schedule m j t) w ∧
          a^2 * w i ≤ run a (i :: schedule m j t) w i := by
      have hnew := fire_nonneg ha i hw
      have hinc : a*w i ≤ fire a i w j := by
        rw [fire_other a hij.symm]; linarith [hw j]
      constructor
      · constructor
        · have hc := mul_le_mul_of_nonneg_right hb' ha
          nlinarith [mul_le_mul_of_nonneg_right (show b*a ≤ 1 by linarith) (hw i)]
        · exact above_mono a (by
            change (b*a)*w i ≤ b*fire a i w j
            nlinarith [mul_le_mul_of_nonneg_left hinc hb]) _ _
            (ih j hn' _ hnew)
      · obtain ⟨k, hk⟩ := schedule_head m hm j t
        have hnot : i ∉ k := by
          intro him
          apply hi
          apply schedule_from m j t
          rw [hk]
          exact List.mem_cons.mpr (Or.inr him)
        rw [hk]
        change a^2*w i ≤ run a k (fire a j (fire a i w)) i
        apply le_trans _ (preserved ha k (fire_nonneg ha j hnew) i hnot)
        rw [fire_other a hij, fire_self]
        nlinarith [mul_le_mul_of_nonneg_left hinc ha]
    unfold schedule
    have hr := repeat_above ha (mul_nonneg hb ha) (sq_nonneg a)
      (show a^2 ≤ 1 by exact pow_le_one₀ ha ha') _ i m hblock v hv
    convert hr using 1
    simp only [List.length_cons, b, ← pow_mul, Nat.mul_add, Nat.mul_one, pow_add]
    ring

end LongTails.Proofs.SeparableLogisticSchedule
