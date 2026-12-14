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

noncomputable def firstScore (g c η : ℝ) (s : State) : ℝ :=
  η*c * (axial g c s + 2*s.y)

noncomputable def secondScore (g c η : ℝ) (s : State) : ℝ :=
  η*c * (axial g c s - s.y)

private lemma common_failure_of_axial {g c m α η : ℝ} (hk : 8192 ≤ η*c) (t : ℕ)
    (hb : ∀ j ≤ t, |axial g c (path g c m α η j)| ≤ 1/32) :
    firstScore g c η (path g c m α η t) ≤ 0 ∨ secondScore g c η (path g c m α η t) ≤ 0 := by
  let s := path g c m α η
  exact SeparableLogisticOscillation.common_failure hk (fun j => axial g c (s j))
    (fun j => (s j).y) t (by simp [s, path, axial]) rfl hb
    (fun j => by dsimp only [s]; rw [path_succ]; rfl)

private lemma rare_score_of_common {g c m α η : ℝ} (hg : 0 < g) (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : 0 < c) (hη : 0 < η) (hk : 8192 ≤ η*c) (t : ℕ)
    (h₁ : 0 < firstScore g c η (path g c m α η t))
    (h₂ : 0 < secondScore g c η (path g c m α η t)) :
    rareScore g η (path g c m α η t) < -(η*c/64) + 4*η*g^2*α*t := by
  let s := path g c m α η
  have mono : Monotone fun j => (s j).x + α*j := by
    apply monotone_nat_of_le_succ
    intro j
    rw [show s (j+1) = advance g c m α η (s j) from path_succ .., Nat.cast_succ]
    change _ ≤ (s j).x + (2*m*(Real.sigmoid (-firstScore g c η (s j)) +
      Real.sigmoid (-secondScore g c η (s j))) - α*Real.sigmoid (-rareScore g η (s j))) + _
    have hp := Real.sigmoid_nonneg (-firstScore g c η (s j))
    have hq := Real.sigmoid_nonneg (-secondScore g c η (s j))
    linarith only [mul_nonneg hm (add_nonneg hp hq),
      mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-rareScore g η (s j))) hα]
  have hz : (s t).z ≤ α*t := (path_bounds hm hm' hα hα' t).2
  have hx : 0 < (s t).x := by
    have ha : 0 < axial g c (s t) + 2*(s t).y := pos_of_mul_pos_right h₁ (by positivity)
    have hb : 0 < axial g c (s t) - (s t).y := pos_of_mul_pos_right h₂ (by positivity)
    have hu : 0 < 2*g^2*(s t).x := (div_pos_iff_of_pos_right hc).mp (by
      change 0 < axial g c (s t)
      linarith)
    exact pos_of_mul_pos_right hu (by positivity)
  have hlarge : c/64 < g^2*((s t).x + α*t) := by
    by_contra! hsmall
    have hb (j : ℕ) (hj : j ≤ t) : |axial g c (s j)| ≤ 1/32 := by
      have low : (0 : ℝ) ≤ (s j).x + α*j := by simpa [s, path] using mono (Nat.zero_le j)
      have high : (s j).x + α*j ≤ (s t).x + α*t := mono hj
      have hj' : (j : ℝ) ≤ t := by exact_mod_cast hj
      have hbound : |(s j).x| ≤ (s t).x + α*t := by
        rw [abs_le]
        constructor <;> linarith [mul_le_mul_of_nonneg_left hj' hα,
          mul_nonneg hα (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      rw [axial, abs_div, abs_of_pos hc, div_le_iff₀ hc, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2*g^2)]
      nlinarith only [hsmall, mul_le_mul_of_nonneg_left hbound (sq_nonneg g)]
    exact (common_failure_of_axial hk t hb).elim h₁.not_ge h₂.not_ge
  change η*g^2*(-(s t).x + 3*(s t).z) < _
  nlinarith only [mul_lt_mul_of_pos_left hlarge hη,
    mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ η*g^2)]

lemma common_failure_of_rare {g c m α η : ℝ} (hg : 0 < g) (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : 0 < c) (hη : 0 < η) (hk : 8192 ≤ η*c)
    (t : ℕ) (ht : (t : ℝ)*α*g^2 ≤ c/512)
    (hr : -(η*c/128) ≤ rareScore g η (path g c m α η t)) :
    firstScore g c η (path g c m α η t) ≤ 0 ∨ secondScore g c η (path g c m α η t) ≤ 0 := by
  by_contra! hboth
  have h := rare_score_of_common hg hm hm' hα hα' hc hη hk t hboth.1 hboth.2
  nlinarith only [hr, h, mul_le_mul_of_nonneg_left ht hη.le]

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
