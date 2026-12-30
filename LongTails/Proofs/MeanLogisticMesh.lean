import LongTails.Proofs.MeanLogisticOscillation

namespace LongTails.Proofs.MeanLogistic

noncomputable section

def Away (y : ℝ) := ∃ j : ℕ, j+1/64 ≤ |y| ∧ |y| ≤ j+1-1/64

lemma near_integer {y : ℝ} (h : ¬ Away y) : ∃ i : ℤ, |y - i| ≤ 1/64 := by
  let j := ⌊|y|⌋₊
  have h1 : (j:ℝ) ≤ |y| := Nat.floor_le (abs_nonneg _)
  have h2 : |y| < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have approx : ∃ i : ℕ, abs (|y| - (i:ℝ)) ≤ 1/64 := by
    by_cases s : (j:ℝ)+1/64 ≤ |y|
    · have ht : ¬ |y| ≤ (j:ℝ)+1-1/64 := fun a => h ⟨j,s,a⟩
      exact ⟨j+1, by push_cast; rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨j, by rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨i, hi⟩ := approx
  rcases le_total 0 y with e|e
  · rw [abs_of_nonneg e] at hi
    exact ⟨i, by simpa using hi⟩
  · rw [abs_of_nonpos e, abs_le] at hi
    exact ⟨-(i:ℤ), by push_cast; rw [abs_le]; constructor <;> linarith⟩

lemma away_pair {x y : ℝ} (lo : 1/16 ≤ y-x) (hi : y-x ≤ 3/4) : Away x ∨ Away y := by
  by_contra! h
  obtain ⟨i,hi'⟩ := near_integer h.1
  obtain ⟨j,hj'⟩ := near_integer h.2
  rw [abs_le] at hi' hj'
  have a : (i:ℝ) < j := by linarith
  have b : (j:ℝ) < i+1 := by linarith
  have ai : i < j := by exact_mod_cast a
  have bj : j < i+1 := by exact_mod_cast b
  omega

lemma start_split {u b : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) :
    Away u ∨ Away (u + -(1/2*b)) :=
  (away_pair (x:=u + -(1/2*b)) (y:=u) (by linarith) (by linarith)).symm

lemma small_near {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1/4) (h : ¬ Away y) : y < 1/8 := by
  obtain ⟨i,hi⟩ := near_integer h
  rw [abs_le] at hi
  have a : (i:ℝ) < 1 := by linarith
  have b : (-1:ℝ) < i := by linarith
  have e : i = 0 := by
    have : i < 1 := by exact_mod_cast a
    have : -1 < i := by exact_mod_cast b
    omega
  rw [e, Int.cast_zero] at hi
  linarith

variable {N : ℕ}

def mesh (i : Fin (2*N)) : ℝ := 1 + (i.val:ℝ) / (2*N)
def pitch (i : Fin (2*N)) : ℝ := 1/8 / mesh i

lemma mesh_range (i : Fin (2*N)) : 1 ≤ mesh i ∧ mesh i ≤ 2 := by
  have hn : 0 < N := by have := i.isLt; omega
  have he : (i.val:ℝ) < 2*N := by exact_mod_cast i.isLt
  unfold mesh
  exact ⟨le_add_of_nonneg_right (by positivity), by
    linarith [(div_lt_one (by positivity : 0 < (2:ℝ)*N)).mpr he]⟩

lemma pitch_range (i : Fin (2*N)) : 1/16 ≤ pitch i ∧ pitch i ≤ 1/8 := by
  obtain ⟨l,h⟩ := mesh_range i
  unfold pitch
  rw [le_div_iff₀ (by linarith : 0 < mesh i), div_le_iff₀ (by linarith : 0 < mesh i)]
  constructor <;> linarith

def leftIndex (i : Fin N) : Fin (2*N) := ⟨i.val, by omega⟩

def rightIndex (k : ℕ) (hk : k ≤ N) (i : Fin N) : Fin (2*N) :=
  ⟨i.val + k, by omega⟩

lemma paired {y : ℝ} (lo : 1/8 ≤ y) (hi : 4*y ≤ N) :
    ∃ k : ℕ, ∃ hk : k ≤ N, ∀ i : Fin N,
      Away (y * mesh (leftIndex i)) ∨ Away (y * mesh (rightIndex k hk i)) := by
  have np : 0 < (N:ℝ) := by linarith
  have yp : 0 < y := by linarith
  let k := min N ⌈(N:ℝ)/(2*y)⌉₊
  have hk : k ≤ N := min_le_left _ _
  have upper : (k:ℝ) < (N:ℝ)/(2*y)+1 :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans_lt (Nat.ceil_lt_add_one (by positivity))
  have low : (N:ℝ)/8 ≤ y*k := by
    rcases min_choice N ⌈(N:ℝ)/(2*y)⌉₊ with h|h
    · unfold k; rw [h]; linarith [mul_le_mul_of_nonneg_right lo np.le]
    · have hh : (N:ℝ)/(2*y) ≤ k := by unfold k; rw [h]; exact Nat.le_ceil _
      rw [div_le_iff₀ (by positivity)] at hh
      linarith
  have up := (lt_div_iff₀ (by positivity : 0 < 2*y)).mp
    (show (k:ℝ)-1 < (N:ℝ)/(2*y) by linarith)
  refine ⟨k,hk,fun i => away_pair ?_ ?_⟩ <;>
    simp only [mesh, leftIndex, rightIndex, Nat.cast_add] <;> field_simp <;> linarith

end

end LongTails.Proofs.MeanLogistic
