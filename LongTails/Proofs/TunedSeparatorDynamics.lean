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

def commonMass (s : State) : ℝ := s.x + s.z

lemma common_increment (g c m α η : ℝ) (s : State) :
    commonMass (advance g c m α η s) = commonMass s +
      2*m*(Real.sigmoid (-firstScore g c η s) + Real.sigmoid (-secondScore g c η s)) := by
  unfold commonMass advance firstScore secondScore
  ring

lemma common_mono {g c m α η : ℝ} (hm : 0 ≤ m) :
    Monotone fun t => commonMass (path g c m α η t) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [path_succ, common_increment]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (add_nonneg (Real.sigmoid_nonneg _) (Real.sigmoid_nonneg _)))

lemma common_le {g c m α η : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/2) (t : ℕ) :
    commonMass (path g c m α η t) ≤ 2*t := by
  induction t with
  | zero => norm_num [path, commonMass]
  | succ t ih =>
    rw [path_succ, common_increment, Nat.cast_succ, mul_add 2, mul_one]
    exact add_le_add ih ((mul_le_mul_of_nonneg_left
      (add_le_add (Real.sigmoid_le_one _) (Real.sigmoid_le_one _)) (by positivity)).trans
        (by linarith))

lemma rare_mass {g c m α η : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    0 ≤ (path g c m α η j).z ∧ (path g c m α η j).z ≤ α*j := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    rw [path_succ, Nat.cast_succ, mul_add, mul_one]
    exact ⟨add_nonneg ih.1 (mul_nonneg hα (Real.sigmoid_nonneg _)),
      add_le_add ih.2 (mul_le_of_le_one_right hα (Real.sigmoid_le_one _))⟩

lemma prefix_bounds {g c m α η : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ α) {j t : ℕ} (hj : j ≤ t) :
    -(α*t) ≤ (path g c m α η j).x ∧ (path g c m α η j).x ≤ commonMass (path g c m α η t) := by
  have mono := common_mono (g := g) (c := c) (α := α) (η := η) hm
  have h₀ : 0 ≤ commonMass (path g c m α η j) := by
    simpa [commonMass, path] using mono (Nat.zero_le j)
  obtain ⟨hz,hz'⟩ := rare_mass (g := g) (c := c) (m := m) (η := η) ha j
  have hu := mono hj
  unfold commonMass at *
  constructor <;> linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ t) ha]

lemma common_drop {g c m α η : ℝ} (hk : 8192 ≤ η*c) (t : ℕ)
    (hb : ∀ j ≤ t+1, |axial g c (path g c m α η j)| ≤ 1/32) :
    firstScore g c η (path g c m α η (t+1)) ≤ -1024 ∨
      secondScore g c η (path g c m α η (t+1)) ≤ -1024 := by
  let s := path g c m α η
  have amp : 3/16 ≤ |(s (t+1)).y| := by
    apply TunedSeparatorOscillation.trace_at hk
      (fun j => axial g c (s (j+1))) (fun j => (s (j+1)).y) t
    · norm_num [s, path, advance, axial]
    · exact fun j hj => hb _ (by omega)
    · intro j _
      unfold s
      rw [path_succ _ _ _ _ _ (j+1)]
      rfl
  let v := s (t+1)
  have bound : axial g c v ≤ 1/32 := (abs_le.mp (hb _ le_rfl)).2
  change 3/16 ≤ |v.y| at amp
  change firstScore g c η v ≤ -1024 ∨ secondScore g c η v ≤ -1024
  rcases le_abs.mp amp with hp | hn
  · right
    unfold secondScore
    linarith only [hk, mul_le_mul_of_nonneg_left (show axial g c v-v.y ≤ -(1/8) by linarith)
      (show 0 ≤ η*c by linarith)]
  · left
    unfold firstScore
    linarith only [hk, mul_le_mul_of_nonneg_left (show axial g c v+2*v.y ≤ -(1/8) by linarith)
      (show 0 ≤ η*c by linarith)]

lemma common_ceiling {g c m α η L D : ℝ} (hc : 1/16 ≤ c) (hm : 0 ≤ m)
    (ha : 0 ≤ α) (hη : 0 < η) (hL : 1 ≤ L) (hD : 0 ≤ D) (t : ℕ)
    (hr : -D ≤ rareScore g η (path g c m α η t))
    (ht : 8*η*g^2*α*t+2*D ≤ max L (η/131072)) (j : ℕ) (hj : j ≤ t) :
    firstScore g c η (path g c m α η j) ≤ L ∨ secondScore g c η (path g c m α η j) ≤ L := by
  let s := path g c m α η
  let U := 8*η*g^2*α*t+2*D
  have hc' : 0 < c := by linarith
  have mass : 2*η*g^2*commonMass (s t) ≤ U := by
    have hz : (s t).z ≤ α*t := (rare_mass ha t).2
    change -D ≤ η*g^2*(-(s t).x + 3*(s t).z) at hr
    unfold U commonMass
    linarith only [hr, mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ η*g^2)]
  have bound (i : ℕ) (hi : i ≤ t) : |η*c*axial g c (s i)| ≤ U := by
    obtain ⟨h₁,h₂⟩ := prefix_bounds (g := g) (c := c) (η := η) hm ha hi
    rw [show η*c*axial g c (s i) = 2*η*g^2*(s i).x by unfold axial; field_simp,abs_le]
    constructor
    · unfold U s
      linarith only [hD, mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ η*g^2),
        (by positivity : 0 ≤ η*g^2*α*t)]
    · exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans mass
  by_cases small : U ≤ L
  · have avg := (abs_le.mp (bound j hj)).2.trans small
    change firstScore g c η (s j) ≤ L ∨ secondScore g c η (s j) ≤ L
    unfold firstScore secondScore
    by_contra! h
    linarith
  have large : U ≤ η/131072 := (le_max_iff.mp ht).resolve_left small
  have hk : 8192 ≤ η*c := by linarith [mul_le_mul_of_nonneg_left hc hη.le]
  have hb (i : ℕ) (hi : i ≤ j) : |axial g c (s i)| ≤ 1/32 := by
    have h := (bound i (hi.trans hj)).trans large
    rw [abs_mul, abs_of_pos (by positivity : 0 < η*c)] at h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < η*c)
    linarith [mul_le_mul_of_nonneg_left hc hη.le]
  cases j with
  | zero =>
    left
    simpa [firstScore,path,axial] using (show (0:ℝ) ≤ L by linarith)
  | succ j =>
    exact (common_drop hk j hb).imp (fun h => h.trans (by linarith))
      (fun h => h.trans (by linarith))

end LongTails.Proofs.TunedSeparatorDynamics
