import LongTails.Proofs.TunedSeparatorOscillation

namespace LongTails.Proofs.TunedSeparatorDynamics

structure State where
  x : ℝ
  y : ℝ
  z : ℝ

noncomputable def axial (g c : ℝ) (s : State) : ℝ := 2 * g ^ 2 * s.x / c

def rareScore (g η : ℝ) (s : State) : ℝ := η * g ^ 2 * (-s.x + 3 * s.z)

noncomputable def advance (g c m α η : ℝ) (s : State) : State :=
  let k := η * c
  let H := axial g c s
  let p := Real.sigmoid (-(k * (H + 2 * s.y)))
  let q := Real.sigmoid (-(k * (H - s.y)))
  let r := Real.sigmoid (-rareScore g η s)
  ⟨s.x + (2 * m * (p + q) - α * r), s.y + 2 * p - q, s.z + α * r⟩

noncomputable def path (g c m α η : ℝ) (t : ℕ) : State :=
  (advance g c m α η)^[t] ⟨0, 0, 0⟩

lemma path_succ (g c m α η : ℝ) (t : ℕ) :
    path g c m α η (t+1) = advance g c m α η (path g c m α η t) :=
  Function.iterate_succ_apply' _ _ _

noncomputable def firstScore (g c η : ℝ) (s : State) : ℝ :=
  η*c * (axial g c s + 2*s.y)

noncomputable def secondScore (g c η : ℝ) (s : State) : ℝ :=
  η*c * (axial g c s - s.y)

lemma common_increment (g c m α η : ℝ) (s : State) :
    (advance g c m α η s).x + (advance g c m α η s).z = s.x+s.z +
      2*m*(Real.sigmoid (-firstScore g c η s) + Real.sigmoid (-secondScore g c η s)) := by
  unfold advance firstScore secondScore
  ring

lemma rare_mass {g c m α η : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    0 ≤ (path g c m α η j).z ∧ (path g c m α η j).z ≤ α*j := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    rw [path_succ, Nat.cast_succ, mul_add, mul_one]
    exact ⟨add_nonneg ih.1 (mul_nonneg hα (Real.sigmoid_nonneg _)),
      add_le_add ih.2 (mul_le_of_le_one_right hα (Real.sigmoid_le_one _))⟩

lemma common_failure_of_axial {g c m α η : ℝ} (hk : 8192 ≤ η*c) (t : ℕ)
    (hb : ∀ j ≤ t, |axial g c (path g c m α η j)| ≤ 1/32) :
    firstScore g c η (path g c m α η t) ≤ 0 ∨ secondScore g c η (path g c m α η t) ≤ 0 := by
  let s := path g c m α η
  exact TunedSeparatorOscillation.common_failure hk (fun j => axial g c (s j))
    (fun j => (s j).y) t (by simp [s, path, axial]) rfl hb
    (fun j => by dsimp only [s]; rw [path_succ]; rfl)

end LongTails.Proofs.TunedSeparatorDynamics
