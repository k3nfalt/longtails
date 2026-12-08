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

lemma path_bounds {g c m α η : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (t : ℕ) :
    |(path g c m α η t).x| ≤ 2 * t ∧ (path g c m α η t).z ≤ α * t := by
  induction t with
  | zero => norm_num [path]
  | succ t ih =>
    obtain ⟨hx, hz⟩ := ih
    obtain ⟨hxl, hxr⟩ := abs_le.mp hx
    let s := path g c m α η t
    let k := η * c
    let H := axial g c s
    let p := Real.sigmoid (-(k * (H + 2 * s.y)))
    let q := Real.sigmoid (-(k * (H - s.y)))
    let r := Real.sigmoid (-rareScore g η s)
    have hp : 0 ≤ p := Real.sigmoid_nonneg _
    have hq : 0 ≤ q := Real.sigmoid_nonneg _
    have hr : 0 ≤ r := Real.sigmoid_nonneg _
    have hp' : p ≤ 1 := Real.sigmoid_le_one _
    have hq' : q ≤ 1 := Real.sigmoid_le_one _
    have hr' : r ≤ 1 := Real.sigmoid_le_one _
    have hsum : 0 ≤ 2*m*(p+q) := by positivity
    have hsum' : 2*m*(p+q) ≤ 2 := by
      calc
        _ ≤ 2*m*2 := by gcongr; linarith
        _ ≤ _ := by linarith
    have hrr := mul_le_mul_of_nonneg_left hr' hα
    change -(2 * (t : ℝ)) ≤ s.x at hxl
    change s.x ≤ 2 * (t : ℝ) at hxr
    change s.z ≤ α * (t : ℝ) at hz
    rw [path_succ]
    change |s.x + (2*m*(p+q) - α*r)| ≤ 2 * ((t+1 : ℕ) : ℝ) ∧ s.z + α*r ≤ _
    push_cast
    constructor
    · rw [abs_le]; constructor <;> nlinarith [mul_nonneg hα hr]
    · linarith

lemma rare_increment {g c m α η : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (hη : 0 ≤ η) (s : State) :
    rareScore g η (advance g c m α η s) ≤ rareScore g η s + 4 * η * g^2 * α := by
  let k := η * c
  let H := axial g c s
  let p := Real.sigmoid (-(k * (H + 2*s.y)))
  let q := Real.sigmoid (-(k * (H - s.y)))
  let r := Real.sigmoid (-rareScore g η s)
  have h := mul_nonneg hm (add_nonneg (Real.sigmoid_nonneg (-(k * (H + 2*s.y))))
    (Real.sigmoid_nonneg (-(k * (H - s.y)))))
  change 0 ≤ m * (p+q) at h
  have hr : r ≤ 1 := Real.sigmoid_le_one _
  have h' := mul_le_mul_of_nonneg_left hr hα
  have hz : -(s.x + (2*m*(p+q)-α*r)) + 3*(s.z+α*r) ≤ (-s.x+3*s.z)+4*α := by linarith
  calc
    _ ≤ η*g^2*((-s.x+3*s.z)+4*α) := mul_le_mul_of_nonneg_left hz (mul_nonneg hη (sq_nonneg g))
    _ = _ := by unfold rareScore; ring

lemma large_tangent {g c m α η : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : 0 < c) (hk : 8192 ≤ η*c)
    (K : ℕ) (hK : 128 * g^2 * (3*K : ℕ) ≤ c) :
    ∀ t, 1 ≤ t → t ≤ 3*K+1 → 3/16 ≤ |(path g c m α η t).y| := by
  let s := path g c m α η
  have h := TunedSeparatorOscillation.trace hk
    (fun j => axial g c (s (j+1))) (fun j => (s (j+1)).y) K
  have hi : (s 1).y = 1/2 := by
    simp [s, path, advance, axial]
    norm_num
  have hb (j : ℕ) (hj : j < 3*K) : |axial g c (s (j+1))| ≤ 1/32 := by
    have hx := (path_bounds (g := g) (c := c) (η := η) hm hm' hα hα' (j+1)).1
    change |(s (j+1)).x| ≤ _ at hx
    have hj' : ((j+1 : ℕ) : ℝ) ≤ ((3*K : ℕ) : ℝ) := by exact_mod_cast hj
    unfold axial
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*g^2)]
    nlinarith [mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hj' (by norm_num : (0:ℝ) ≤ 2)))
      (sq_nonneg g)]
  have hs (j : ℕ) (_ : j < 3*K) : (s (j+1+1)).y =
      TunedSeparatorOscillation.next (η*c) (axial g c (s (j+1))) (s (j+1)).y := by
    change (path _ _ _ _ _ (j+1+1)).y = _
    rw [path_succ]; rfl
  specialize h hi hb hs
  intro t h₁ h₂
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact h j (by omega)


noncomputable def firstScore (g c η : ℝ) (s : State) : ℝ :=
  η*c * (axial g c s + 2*s.y)

noncomputable def secondScore (g c η : ℝ) (s : State) : ℝ :=
  η*c * (axial g c s - s.y)

lemma prelude {g c m α η : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : 0 < c) (hη : 0 ≤ η) (hk : 8192 ≤ η*c)
    (K : ℕ) (hK : 128 * g^2 * (3*K : ℕ) ≤ c) :
    let T := 3*K+1
    let s := path g c m α η
    (∀ t < T, firstScore g c η (s t) ≤ 0 ∨ secondScore g c η (s t) ≤ 0) ∧
      rareScore g η (s T) ≤ -(η * g^2 * T * (m-4*α)) := by
  let T := 3*K+1
  let s := path g c m α η
  have hphase (t : ℕ) (ht : t < T) :
      firstScore g c η (s t) ≤ 0 ∨ secondScore g c η (s t) ≤ 0 := by
    by_cases h0 : t = 0
    · subst t; left; simp [firstScore, s, path, axial]
    have hy := large_tangent hm hm' hα hα' hc hk K hK t (by omega) (by dsimp [T] at ht; omega)
    have hx := (path_bounds (g := g) (c := c) (η := η) hm hm' hα hα' t).1
    change _ ≤ |(s t).y| at hy
    change |(s t).x| ≤ _ at hx
    have ht' : (t : ℝ) ≤ ((3*K : ℕ) : ℝ) := by exact_mod_cast (show t ≤ 3*K by dsimp [T] at ht; omega)
    have hH : axial g c (s t) ≤ 1/32 := by
      unfold axial
      rw [div_le_iff₀ hc]
      have hh := (abs_le.mp hx).2.trans (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2))
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg g)]
    rcases le_or_gt 0 (s t).y with hy' | hy'
    · rw [abs_of_nonneg hy'] at hy
      exact Or.inr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη hc.le) (by linarith))
    · rw [abs_of_neg hy'] at hy
      exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη hc.le) (by linarith))
  refine ⟨hphase, ?_⟩
  have hgrow (t : ℕ) (ht : t ≤ T) : (t : ℝ) * (m-α) ≤ (s t).x := by
    induction t with
    | zero => simp [s, path]
    | succ t ih =>
      let p := Real.sigmoid (-firstScore g c η (s t))
      let q := Real.sigmoid (-secondScore g c η (s t))
      let r := Real.sigmoid (-rareScore g η (s t))
      have hsum : 1/2 ≤ p+q := by
        rcases hphase t (by omega) with h | h
        · have hh := Real.sigmoid_monotone (neg_nonneg.mpr h)
          rw [Real.sigmoid_zero] at hh
          change (2:ℝ)⁻¹ ≤ p at hh
          linarith [show 0 ≤ q from Real.sigmoid_nonneg _]
        · have hh := Real.sigmoid_monotone (neg_nonneg.mpr h)
          rw [Real.sigmoid_zero] at hh
          change (2:ℝ)⁻¹ ≤ q at hh
          linarith [show 0 ≤ p from Real.sigmoid_nonneg _]
      have hr : r ≤ 1 := Real.sigmoid_le_one _
      rw [show s (t+1) = advance g c m α η (s t) from path_succ ..]
      change ((t+1 : ℕ) : ℝ)*(m-α) ≤ (s t).x + (2*m*(p+q)-α*r)
      push_cast
      nlinarith [ih (by omega), mul_le_mul_of_nonneg_left hsum hm, mul_le_mul_of_nonneg_left hr hα]
  have hX := hgrow T le_rfl
  have hZ := (path_bounds (g := g) (c := c) (η := η) hm hm' hα hα' T).2
  change (s T).z ≤ _ at hZ
  have hfinal : -(s T).x + 3*(s T).z ≤ -(T : ℝ)*(m-4*α) := by linarith
  calc
    rareScore g η (s T) ≤ η*g^2*(-(T : ℝ)*(m-4*α)) :=
      mul_le_mul_of_nonneg_left hfinal (mul_nonneg hη (sq_nonneg g))
    _ = _ := by ring


end LongTails.Proofs.TunedSeparatorDynamics
