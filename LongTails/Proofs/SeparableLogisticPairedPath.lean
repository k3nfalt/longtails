import LongTails.Proofs.SeparableLogisticRingPath

open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticRingPath
open LongTails.Proofs.SeparableLogisticSchedule (repeats repeats_succ length_repeats)

namespace LongTails.Proofs.SeparableLogisticPairedPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def nest : ι → List (ℝ × ℕ × ι) → List ι
  | i, [] => [i]
  | i, (_, m, j) :: t => repeats m (i :: nest j t)

def gain : List (ℝ × ℕ × ι) → ℝ
  | [] => 1
  | (a, m, _) :: t => a^(2*m+1)*gain t

def size : List (ℝ × ℕ × ι) → ℕ
  | [] => 1
  | (_, m, _) :: t => m*size t

def chained (G : ι → ι → ℝ) : ι → List (ℝ × ℕ × ι) → Prop
  | _, [] => True
  | i, (a, m, j) :: t => G j i ≤ -a ∧ 0 ≤ a ∧ a ≤ 1 ∧ 0 < m ∧ chained G j t

def rows : List (ℝ × ℕ × ι) → List ι
  | [] => []
  | (_, _, j) :: t => j :: rows t

omit [Fintype ι] [DecidableEq ι] in
lemma gain_bounds {G : ι → ι → ℝ} : ∀ (i : ι) (t : List (ℝ × ℕ × ι)), chained G i t →
    0 ≤ gain t ∧ gain t ≤ 1
  | _, [], _ => by simp [gain]
  | _, (a, m, j) :: t, h => by
    obtain ⟨_,h0,h1,_,ht⟩ := h
    obtain ⟨g0,g1⟩ := gain_bounds j t ht
    have e0 := pow_nonneg h0 (2*m+1)
    have e1 := pow_le_one₀ (n := 2*m+1) h0 h1
    exact ⟨mul_nonneg e0 g0,by change a^(2*m+1)*gain t ≤ 1; nlinarith only [e0,e1,g0,g1]⟩

omit [Fintype ι] [DecidableEq ι] in
lemma size_le : ∀ (i : ι) (t : List (ℝ × ℕ × ι)), size t ≤ (nest i t).length
  | _, [] => by simp [size, nest]
  | i, (_, m, j) :: t => by
    simp only [size, nest, length_repeats, List.length_cons]
    have := size_le j t
    exact Nat.mul_le_mul_left m (by omega)

omit [Fintype ι] [DecidableEq ι] in
lemma nest_head {G : ι → ι → ℝ} : ∀ (i : ι) (t : List (ℝ × ℕ × ι)), chained G i t →
    ∃ k, nest i t = i :: k
  | i, [], _ => ⟨[], rfl⟩
  | i, (a, m, j) :: t, h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.2.2.2.1.ne'
    unfold nest
    rw [repeats_succ]
    exact ⟨_, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
lemma nest_from : ∀ (i : ι) (t : List (ℝ × ℕ × ι)) {j : ι}, j ∈ nest i t → j ∈ i :: rows t
  | i, [], j, hj => by simpa [nest, rows] using hj
  | i, (a, m, k) :: t, j, hj => by
    unfold nest repeats at hj
    obtain ⟨l, hl, hj⟩ := List.mem_flatten.mp hj
    have he := List.eq_of_mem_replicate hl
    subst l
    rcases List.mem_cons.mp hj with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (by simpa [rows] using nest_from k t h))

omit [Fintype ι] [DecidableEq ι] in
lemma nest_length_le {G : ι → ι → ℝ} : ∀ (i : ι) (t : List (ℝ × ℕ × ι)), chained G i t →
    (nest i t).length ≤ 2^t.length*size t
  | _, [], _ => by simp [nest, size]
  | i, (a, m, j) :: t, h => by
    have ih := nest_length_le j t h.2.2.2.2
    obtain ⟨k, hk⟩ := nest_head j t h.2.2.2.2
    have hpos : 1 ≤ (nest j t).length := by rw [hk]; simp
    simp only [nest, length_repeats, List.length_cons, size, pow_succ]
    calc m*((nest j t).length+1) ≤ m*(2*(2^t.length*size t)) :=
          Nat.mul_le_mul_left m (by omega)
      _ = _ := by ring

lemma nest_above {G : ι → ι → ℝ} {f σ : ℝ} (hG : Coupled G f σ) :
    ∀ (i : ι) (t : List (ℝ × ℕ × ι)), (i :: rows t).Nodup → chained G i t →
    ∀ v : ι → ℝ, (∀ j, 0 ≤ v j) → above G (gain t*v i) (nest i t) v
  | i, [], _, _, v, _ => by simp [above, nest, gain]
  | i, (a, m, j) :: t, hn, hl, v, hv => by
    obtain ⟨hij', ha, ha', hm, hl'⟩ := hl
    obtain ⟨hb, hb'⟩ := gain_bounds j t hl'
    have hn2 : (i :: j :: rows t).Nodup := by simpa [rows] using hn
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn2
    have hij : i ≠ j := by intro h; exact hi (List.mem_cons.mpr (Or.inl h))
    have hblock (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) :
        above G ((gain t*a)*w i) (i :: nest j t) w ∧ a^2*w i ≤ run G (i :: nest j t) w i := by
      have hnew := fire_nonneg hG i hw
      have hinc : a*w i ≤ fire G i w j := by
        have := mul_le_mul_of_nonneg_left hij' (hw i)
        dsimp only [fire]
        rw [hG.symm i j]
        linarith [hw j]
      constructor
      · constructor
        · have hc := mul_le_mul_of_nonneg_right hb' ha
          nlinarith [mul_le_mul_of_nonneg_right (show gain t*a ≤ 1 by linarith) (hw i)]
        · exact above_mono G (by nlinarith [mul_le_mul_of_nonneg_left hinc hb]) _ _
            (nest_above hG j t hn' hl' _ hnew)
      · obtain ⟨k, hk⟩ := nest_head j t hl'
        have hnot : i ∉ k := by
          intro him
          apply hi
          apply nest_from j t
          rw [hk]
          exact List.mem_cons.mpr (Or.inr him)
        rw [hk]
        change a^2*w i ≤ run G k (fire G j (fire G i w)) i
        apply le_trans _ (preserved hG k (fire_nonneg hG j hnew) i hnot)
        have hback := mul_le_mul_of_nonneg_left hij' (hnew j)
        have h0 : fire G i w i = 0 := fire_self hG i w
        have hexp : fire G j (fire G i w) i = fire G i w i - fire G i w j * G j i := rfl
        rw [hexp, h0]
        nlinarith [mul_le_mul_of_nonneg_left hinc ha]
    unfold nest
    have hr := repeat_above hG (mul_nonneg hb ha) (sq_nonneg a)
      (show a^2 ≤ 1 by exact pow_le_one₀ ha ha') _ i m hblock v hv
    convert hr using 1
    simp only [gain, pow_succ]
    ring

end LongTails.Proofs.SeparableLogisticPairedPath
