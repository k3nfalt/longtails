import LongTails.Proofs.TunedSeparatorOscillation
import LongTails.Proofs.SeparableLogisticRareDynamics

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

private def coordinates (s : State) : SeparableLogisticRareDynamics.State := ⟨s.x, s.y, s.z⟩

private lemma path_coordinates (g c m α η : ℝ) (t : ℕ) :
    coordinates (path g c m α η t) = SeparableLogisticRareDynamics.path g c m α η t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [path_succ, SeparableLogisticRareDynamics.path_succ, ← ih]; rfl

lemma path_bounds {g c m α η : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (t : ℕ) :
    |(path g c m α η t).x| ≤ 2 * t ∧ (path g c m α η t).z ≤ α * t := by
  have h := SeparableLogisticRareDynamics.path_bounds (g := g) (c := c) (η := η) hm hm' hα hα' t
  rwa [← path_coordinates] at h

lemma rare_increment {g c m α η : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (hη : 0 ≤ η) (s : State) :
    rareScore g η (advance g c m α η s) ≤ rareScore g η s + 4 * η * g^2 * α := by
  exact SeparableLogisticRareDynamics.rare_increment (g := g) (c := c) hm hα hη (coordinates s)

lemma large_tangent {g c m α η : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : 0 < c) (hk : 8192 ≤ η*c)
    (K : ℕ) (hK : 128 * g^2 * (3*K : ℕ) ≤ c) :
    ∀ t, 1 ≤ t → t ≤ 3*K+1 → 3/16 ≤ |(path g c m α η t).y| := by
  intro t ht ht'
  have h := SeparableLogisticRareDynamics.large_tangent hm hm' hα hα' hc hk K hK t ht ht'
  rwa [← path_coordinates] at h

noncomputable def firstScore (g c η : ℝ) (s : State) : ℝ :=
  η*c * (axial g c s + 2*s.y)

noncomputable def secondScore (g c η : ℝ) (s : State) : ℝ :=
  η*c * (axial g c s - s.y)

lemma common_failure_of_rare {g c m α η : ℝ} (hg : 0 < g) (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : 0 < c) (hη : 0 < η) (hk : 8192 ≤ η*c)
    (t : ℕ) (ht : (t : ℝ)*α*g^2 ≤ c/512)
    (hr : -(η*c/128) ≤ rareScore g η (path g c m α η t)) :
    firstScore g c η (path g c m α η t) ≤ 0 ∨ secondScore g c η (path g c m α η t) ≤ 0 := by
  have h := SeparableLogisticRareDynamics.common_failure_of_rare hg hm hm' hα hα' hc hη hk t ht (by
    rw [← path_coordinates]; exact hr)
  rwa [← path_coordinates] at h

lemma prelude {g c m α η : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : 0 < c) (hη : 0 ≤ η) (hk : 8192 ≤ η*c)
    (K : ℕ) (hK : 128 * g^2 * (3*K : ℕ) ≤ c) :
    let T := 3*K+1
    let s := path g c m α η
    (∀ t < T, firstScore g c η (s t) ≤ 0 ∨ secondScore g c η (s t) ≤ 0) ∧
      rareScore g η (s T) ≤ -(η * g^2 * T * (m-4*α)) := by
  have h := SeparableLogisticRareDynamics.prelude hm hm' hα hα' hc hη hk K hK
  dsimp only at h
  simp_rw [← path_coordinates] at h
  exact h

end LongTails.Proofs.TunedSeparatorDynamics
