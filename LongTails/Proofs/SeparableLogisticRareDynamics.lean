import LongTails.Proofs.SeparableLogisticOscillation

namespace LongTails.Proofs.SeparableLogisticRareDynamics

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
  have h := SeparableLogisticOscillation.trace hk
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
      SeparableLogisticOscillation.next (η*c) (axial g c (s (j+1))) (s (j+1)).y := by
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


noncomputable def softplus (s : ℝ) : ℝ := Real.log (1 + Real.exp (-s))

noncomputable def risk (g c m α η : ℝ) (s : State) : ℝ :=
  m * softplus (firstScore g c η s) + m * softplus (secondScore g c η s) +
    α * softplus (rareScore g η s)

lemma softplus_nonneg (s : ℝ) : 0 ≤ softplus s :=
  Real.log_nonneg (by linarith [Real.exp_pos (-s)])

lemma neg_le_softplus (s : ℝ) : -s ≤ softplus s := by
  calc
    _ = Real.log (Real.exp (-s)) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)

lemma softplus_anti {x y : ℝ} (h : x ≤ y) : softplus y ≤ softplus x :=
  Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_neg h)])

lemma softplus_tail {L : ℝ} (hL : 0 ≤ L) : Real.exp (-L) / 2 ≤ softplus L := by
  let z := Real.exp (-L)
  have hz : 0 < z := Real.exp_pos _
  have hz' : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+z by linarith))
  rw [Real.log_inv] at ht
  change z / 2 ≤ Real.log (1 + z)
  have hh : z / 2 ≤ 1 - (1+z)⁻¹ := by
    rw [← one_div, le_sub_comm, div_le_iff₀ (by linarith : 0 < 1+z)]
    nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz')]
  linarith

lemma small_step_cost {g c m α η L ε : ℝ} (hc : 0 < c)
    (hm : 0 ≤ m) (hm' : m ≤ 1/2) (hα : 0 < α) (hα' : α ≤ 1) (hη : 0 ≤ η)
    (hL : 0 ≤ L) (hacc : ε < m * (Real.exp (-L) / 2)) (hr : 4*ε ≤ α*L) (t : ℕ)
    (hhit : risk g c m α η (path g c m α η t) ≤ ε) :
    L ≤ 12 * η * g^2 * α * t := by
  let s := path g c m α η t
  let f := firstScore g c η s
  let h := secondScore g c η s
  let r := rareScore g η s
  change m*softplus f + m*softplus h + α*softplus r ≤ ε at hhit
  have hf := mul_nonneg hm (softplus_nonneg f)
  have hh := mul_nonneg hm (softplus_nonneg h)
  have hn := mul_nonneg hα.le (softplus_nonneg r)
  have ha (v : ℝ) (hv : m*softplus v ≤ ε) : L ≤ v := by
    by_contra! hl
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left ((softplus_tail hL).trans
      (softplus_anti hl.le)) hm).trans hv)) hacc
  have hf' := ha f (by linarith)
  have hh' := ha h (by linarith)
  have he : f + 2*h = 6*η*g^2*s.x := by
    dsimp [f, h, firstScore, secondScore, axial]
    field_simp; ring
  have hr' := mul_le_mul_of_nonneg_left (neg_le_softplus r) hα.le
  have hz := (path_bounds (g := g) (c := c) (η := η) hm hm' hα.le hα' t).2
  change s.z ≤ _ at hz
  have hs : α*(-r) ≤ ε := by linarith
  change α*(-(η*g^2*(-s.x+3*s.z))) ≤ ε at hs
  have ht : L ≤ 2*η*g^2*s.x := by linarith
  apply (mul_le_mul_iff_right₀ hα).mp
  nlinarith only [hs, hr, mul_le_mul_of_nonneg_left ht hα.le,
    mul_le_mul_of_nonneg_left hz (mul_nonneg hα.le (mul_nonneg hη (sq_nonneg g)))]

end LongTails.Proofs.SeparableLogisticRareDynamics
