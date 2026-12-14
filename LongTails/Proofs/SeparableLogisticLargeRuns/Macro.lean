import LongTails.Proofs.SeparableLogisticLargeRuns.Stage

namespace LongTails.Proofs.SeparableLogisticLargeRuns.Par

open Real Set SeparableLogisticPairRuns

variable {F : Par} {θ θ' : ℝ} {w w' : St}

structure Row2 (F : Par) (θ : ℝ) (w : St) (P : ℝ) : Prop where
  first : (P = 1 ∧ F.On (F.x w)) ∨ (P = 0 ∧ F.Off (F.x w))
  third : F.Off (F.y θ w)

lemma Row2.value (hθ : θ ∈ F.Range) {P : ℝ} (s : Row2 F θ w P) :
    Value F θ w (F.next θ w) P (F.q w) 0 := by
  have z : |F.q w - F.q w| ≤ F.ν := by rw [sub_self, abs_zero]; exact F.ν_pos.le
  rcases s.first with ⟨rfl, a⟩ | ⟨rfl, a⟩
  · exact Par.value hθ (hot a) z (cold s.third)
  · exact Par.value hθ (cold a) z (cold s.third)

lemma Row2.diff {K P : ℝ} (hθ : θ ∈ F.Range) (hθ' : θ' ∈ F.Range) (C : Close K θ θ' w w')
    (small : |w'.v| ≤ 2) (s : Row2 F θ w P) (s' : Row2 F θ' w' P) :
    Diff F K θ θ' w w' (F.next θ w) (F.next θ' w') 0 (F.q w - F.q w') 0 := by
  obtain ⟨dx, dy⟩ := C.scores hθ small
  have K0 := (abs_nonneg _).trans C.v
  refine Par.diff hθ hθ' C ?_ (by rw [sub_self, abs_zero]; positivity)
    (same_small (Or.inl ⟨s.third, s'.third⟩) dy) (cold s'.third)
  rw [sub_zero]
  refine same_small ?_ (by linarith)
  rcases s.first with ⟨e, a⟩ | ⟨e, a⟩ <;> rcases s'.first with ⟨e', a'⟩ | ⟨e', a'⟩
  · exact Or.inr ⟨a, a'⟩
  · rw [e] at e'; norm_num at e'
  · rw [e] at e'; norm_num at e'
  · exact Or.inl ⟨a, a'⟩

structure Row1 (F : Par) (θ : ℝ) (w : St) : Prop where
  second : F.Off w.v
  third : F.Off (F.y θ w)

lemma Row1.value (hθ : θ ∈ F.Range) (s : Row1 F θ w) :
    Value F θ w (F.next θ w) (F.p w) 0 0 := by
  have z : |F.p w - F.p w| ≤ F.ν := by rw [sub_self, abs_zero]; exact F.ν_pos.le
  exact Par.value hθ z (cold s.second) (cold s.third)

lemma Row1.diff {K : ℝ} (hθ : θ ∈ F.Range) (hθ' : θ' ∈ F.Range) (C : Close K θ θ' w w')
    (small : |w'.v| ≤ 2) (s : Row1 F θ w) (s' : Row1 F θ' w') :
    Diff F K θ θ' w w' (F.next θ w) (F.next θ' w') (F.p w - F.p w') 0 0 := by
  obtain ⟨_, dy⟩ := C.scores hθ small
  have K0 := (abs_nonneg _).trans C.v
  refine Par.diff hθ hθ' C (by rw [sub_self, abs_zero]; positivity) ?_
    (same_small (Or.inl ⟨s.third, s'.third⟩) dy) (cold s'.third)
  rw [sub_zero]
  exact same_small (Or.inl ⟨s.second, s'.second⟩) (by linarith [C.v])

structure Phase (F : Par) (w : St) (zl zu hl hu : ℝ) : Prop where
  Z : w.Z ∈ Icc (zl * F.δ) (zu * F.δ)
  h : w.h ∈ Icc hl hu

lemma row2_low (hθ : θ ∈ F.Range) (hv : |w.v| ≤ F.δ / 10^5)
    (H : Phase F w (-(31/10)) (-(7/10)) 0 (15/100)) : Row2 F θ w 1 := by
  obtain ⟨a, b⟩ := θ_mem hθ
  have d0 := F.δ_pos
  have d1 := F.δ_le
  have m0 := F.μ_pos
  have m1 := F.μ_le
  norm_num at d1 m1
  obtain ⟨z0, z1⟩ := H.Z
  obtain ⟨v0, v1⟩ := abs_le.mp hv
  have e1 : |F.δ * w.Z| ≤ F.δ / 100 := by
    rw [abs_mul, abs_of_pos d0]
    have : |w.Z| ≤ 1/100 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have e2 : |F.δ * w.v| ≤ F.δ / 100 := by
    rw [abs_mul, abs_of_pos d0]
    nlinarith [abs_nonneg w.v]
  rw [abs_le] at e1 e2
  have X : F.x w ≤ -(135/100) * F.δ := by
    rw [show F.x w = 2 * w.Z - F.δ * w.Z - w.v + F.δ * w.v by unfold x; ring]
    linarith
  refine ⟨Or.inl ⟨rfl, by unfold On; linarith⟩, ?_⟩
  unfold Off y
  have t1 : (3 - F.μ) * F.x w ≤ 2 * (-(135/100) * F.δ) := by nlinarith
  have t2 : |(3 - F.μ - θ) * w.v| ≤ 3 * (F.δ / 10^5) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul (by linarith) hv (abs_nonneg _) (by norm_num)
  linarith [(abs_le.mp t2).2, H.h.1]

lemma x_high (hv : |w.v| ≤ F.δ / 10^5) (hZ : w.Z ∈ Icc (1/10 * F.δ) (13/10 * F.δ)) :
    |F.x w - 2 * w.Z| ≤ F.δ / 10^4 := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  obtain ⟨z0, z1⟩ := hZ
  have e1 : |F.δ * w.Z| ≤ F.δ / 10^5 := by
    rw [abs_mul, abs_of_pos d0]
    have : |w.Z| ≤ 1/10^5 := abs_le.mpr ⟨by linarith, by norm_num; linarith⟩
    nlinarith
  have e2 : |F.δ * w.v| ≤ F.δ / 10^5 := by
    rw [abs_mul, abs_of_pos d0]
    have : |w.v| ≤ 1/10^5 := hv.trans (by norm_num; linarith)
    nlinarith
  rw [show F.x w - 2 * w.Z = -(F.δ * w.Z) - w.v + F.δ * w.v by unfold x; ring]
  rw [abs_le] at *
  constructor <;> linarith

lemma row2_high (hθ : θ ∈ F.Range) (hv : |w.v| ≤ F.δ / 10^5)
    (H : Phase F w (1/10) (13/10) (30 * F.δ) (15/100)) : Row2 F θ w 0 := by
  obtain ⟨a, b⟩ := θ_mem hθ
  have d0 := F.δ_pos
  have m0 := F.μ_pos
  have m1 := F.μ_le
  norm_num at m1
  obtain ⟨e1, e2⟩ := abs_le.mp (x_high hv H.Z)
  obtain ⟨z0, z1⟩ := H.Z
  refine ⟨Or.inr ⟨rfl, by unfold Off; linarith⟩, ?_⟩
  unfold Off y
  have t1 : (3 - F.μ) * F.x w ≤ 3 * F.x w := by nlinarith
  have t2 : |(3 - F.μ - θ) * w.v| ≤ 3 * (F.δ / 10^5) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul (by linarith) hv (abs_nonneg _) (by norm_num)
  linarith [(abs_le.mp t2).2, H.h.1]

lemma v_of_x (hx : |F.x w| ≤ F.δ / 10^5) (hZ : w.Z ∈ Icc (1/10 * F.δ) (13/10 * F.δ)) :
    |w.v - 2 * w.Z| ≤ F.δ / 10^4 := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  obtain ⟨z0, z1⟩ := hZ
  obtain ⟨x0, x1⟩ := abs_le.mp hx
  have e : (1 - F.δ) * (w.v - 2 * w.Z) = F.δ * w.Z - F.x w := by unfold x; ring
  have e1 : F.δ * w.Z ≤ F.δ / 10^5 := by nlinarith
  have e0 : 0 ≤ F.δ * w.Z := by nlinarith
  rw [abs_le]
  constructor <;> by_contra! bad
  · nlinarith
  · nlinarith

lemma row1 (hθ : θ ∈ F.Range) (hx : |F.x w| ≤ F.δ / 10^5)
    (H : Phase F w (1/10) (13/10) (30 * F.δ) (15/100)) : Row1 F θ w := by
  obtain ⟨a, b⟩ := θ_mem hθ
  have d0 := F.δ_pos
  have m0 := F.μ_pos
  have m1 := F.μ_le
  norm_num at m1
  obtain ⟨e1, e2⟩ := abs_le.mp (v_of_x hx H.Z)
  obtain ⟨z0, z1⟩ := H.Z
  refine ⟨by unfold Off; linarith, ?_⟩
  unfold Off y
  have t1 : (3 - F.μ - θ) * w.v ≤ 3 * w.v := by nlinarith
  have t2 : |(3 - F.μ) * F.x w| ≤ 3 * (F.δ / 10^5) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul (by linarith) hx (abs_nonneg _) (by norm_num)
  linarith [(abs_le.mp t2).2, H.h.1]

end LongTails.Proofs.SeparableLogisticLargeRuns.Par
