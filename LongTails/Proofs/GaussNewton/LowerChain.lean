import LongTails.Proofs.GaussNewton.LowerBlocks
import LongTails.Proofs.GaussNewton.LowerSpan

noncomputable section

namespace GaussNewton.Lower

open Finset
open scoped Gradient

def coord {n : ℕ} (x : V n) : ℕ → ℝ
  | 0 => 1
  | k+1 => if h : k < n then x ⟨k,h⟩ else 0

def dcoord (n : ℕ) : ℕ → V n →L[ℝ] ℝ
  | 0 => 0
  | k+1 => if h : k < n then EuclideanSpace.proj ⟨k,h⟩ else 0

lemma coord_deriv {n : ℕ} (x : V n) (k : ℕ) :
    HasFDerivAt (fun y ↦ coord y k) (dcoord n k) x := by
  cases k with
  | zero => exact hasFDerivAt_const _ _
  | succ k =>
    by_cases h : k < n
    · simpa [coord, dcoord, h] using
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨k,h⟩ : Fin n)).hasFDerivAt
    · simpa [coord, dcoord, h] using hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x

lemma dcoord_single {n : ℕ} (i : ℕ) (j : Fin n) :
    dcoord n i (EuclideanSpace.single j 1) = if i = j.val+1 then 1 else 0 := by
  cases i with
  | zero => simp [dcoord]
  | succ i =>
    by_cases h : i < n
    · simp [dcoord, h, PiLp.single_apply, Fin.ext_iff]
    · simp [dcoord, h, show i ≠ j.val by intro e; exact h (e ▸ j.isLt)]

def chainTerm (u v : ℝ) := gate (-u) * ramp (-v) - gate u * ramp v

def chain {n : ℕ} (T : ℕ) (x : V n) :=
  ∑ i ∈ range T, chainTerm (coord x i) (coord x (i+1))

def B (u v : ℝ) := gateSlope u * ramp v + gateSlope (-u) * ramp (-v)
def D (u v : ℝ) := gate |u| * rampSlope v

lemma gate_sum_abs (u : ℝ) : gate u + gate (-u) = gate |u| := by
  rcases le_total 0 u with h | h
  · simp [abs_of_nonneg h, gate_left (neg_nonpos.mpr h)]
  · simp [abs_of_nonpos h, gate_left h]

lemma chainTerm_deriv {n : ℕ} {u v : V n → ℝ} {du dv : V n →L[ℝ] ℝ} {x : V n}
    (hu : HasFDerivAt u du x) (hv : HasFDerivAt v dv x) :
    HasFDerivAt (fun y ↦ chainTerm (u y) (v y))
      (-B (u x) (v x) • du - D (u x) (v x) • dv) x := by
  have h₁ := ((gate_deriv (-(u x))).comp_hasFDerivAt x hu.fun_neg).fun_mul
    ((ramp_deriv (-(v x))).comp_hasFDerivAt x hv.fun_neg)
  have h₂ := ((gate_deriv (u x)).comp_hasFDerivAt x hu).fun_mul
    ((ramp_deriv (v x)).comp_hasFDerivAt x hv)
  convert h₁.fun_sub h₂ using 1
  · rfl
  ext w
  simp [B, D, ← gate_sum_abs, rampSlope]
  ring

lemma chain_deriv {n : ℕ} (T : ℕ) (x : V n) :
    HasFDerivAt (chain T)
      (∑ i ∈ range T, (-B (coord x i) (coord x (i+1)) • dcoord n i -
        D (coord x i) (coord x (i+1)) • dcoord n (i+1))) x :=
  HasFDerivAt.fun_sum (u := range T) fun i _ ↦ chainTerm_deriv (coord_deriv x i) (coord_deriv x (i+1))

lemma partial_gradient {n : ℕ} (f : V n → ℝ) {x : V n} {df : V n →L[ℝ] ℝ}
    (hf : HasFDerivAt f df x) (j : Fin n) :
    (∇ f x) j = df (EuclideanSpace.single j 1) := by
  rw [← hf.fderiv, hf.differentiableAt.hasGradientAt.fderiv_apply,
    EuclideanSpace.inner_single_right]
  simp

theorem chain_gradient {n : ℕ} (T : ℕ) (x : V n) (j : Fin n) :
    (∇ (chain T) x) j =
      -(if j.val < T then D (coord x j.val) (coord x (j.val+1)) else 0) -
        (if j.val+1 < T then B (coord x (j.val+1)) (coord x (j.val+2)) else 0) := by
  rw [partial_gradient _ (chain_deriv T x)]
  simp only [_root_.sum_apply, sub_apply,
    smul_apply, smul_eq_mul, dcoord_single,
    Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> ring

lemma chainTerm_bounds (u v : ℝ) : -3 ≤ chainTerm u v ∧ chainTerm u v ≤ 3 := by
  have mulb (s t : ℝ) : 0 ≤ gate s * ramp t ∧ gate s * ramp t ≤ 3 :=
    ⟨mul_nonneg (gate_bounds _).1 (ramp_bounds _).1, by
      calc
        _ ≤ 1 * 3 := mul_le_mul (gate_bounds _).2 (ramp_bounds _).2 (ramp_bounds _).1 zero_le_one
        _ = _ := by norm_num⟩
  unfold chainTerm
  constructor <;> linarith [(mulb (-u) (-v)).1, (mulb (-u) (-v)).2, (mulb u v).1, (mulb u v).2]

theorem chain_bounds {n : ℕ} (T : ℕ) (x : V n) :
    -(3*(T : ℝ)) ≤ chain T x ∧ chain T x ≤ 3*T := by
  have lo := Finset.sum_le_sum (s := range T)
    (fun i _ ↦ (chainTerm_bounds (coord x i) (coord x (i+1))).1)
  have hi := Finset.sum_le_sum (s := range T)
    (fun i _ ↦ (chainTerm_bounds (coord x i) (coord x (i+1))).2)
  simpa [chain, mul_comm] using And.intro lo hi

@[simp] lemma coord_zero_succ (n i : ℕ) : coord (0 : V n) (i+1) = 0 := by
  simp [coord]

lemma chain_zero {n T : ℕ} (hT : 0 < T) : chain T (0 : V n) = -3/2 := by
  unfold chain
  rw [Finset.sum_eq_single 0]
  · norm_num [coord, chainTerm, gate_left, gate_plateau]
  · intro i _ hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp [chainTerm, gate_left le_rfl]
  · simp [hT]

def twos (n : ℕ) : V n := WithLp.toLp 2 (fun _ ↦ 2)

lemma chain_twos {n T : ℕ} (hT : T ≤ n) : chain T (twos n) = -(3*(T : ℝ)) := by
  unfold chain
  calc
    _ = ∑ _ ∈ range T, (-3 : ℝ) := by
      apply sum_congr rfl
      intro i hi
      have hj := (mem_range.mp hi).trans_le hT
      have hv : coord (twos n) (i+1) = 2 := by simp [coord, hj, twos]
      have hu : 1 ≤ coord (twos n) i := by
        cases i with
        | zero => rfl
        | succ i => simp [coord, show i < n by omega, twos]
      simp [chainTerm, hv, gate_left (by linarith : -coord (twos n) i ≤ 0),
        gate_plateau hu, ramp_plateau le_rfl]
    _ = _ := by simp [mul_comm]

lemma B_nonneg (u v : ℝ) : 0 ≤ B u v := add_nonneg
  (mul_nonneg (gateSlope_bounds u).1 (ramp_bounds v).1)
  (mul_nonneg (gateSlope_bounds (-u)).1 (ramp_bounds (-v)).1)

@[simp] lemma B_zero (v : ℝ) : B 0 v = 0 := by norm_num [B, gateSlope]
@[simp] lemma D_zero (v : ℝ) : D 0 v = 0 := by simp [D, gate_left le_rfl]

lemma coord_hidden {n k i : ℕ} {x : V n} (hx : x ∈ coords n k) (hi : k ≤ i) :
    coord x (i+1) = 0 := by
  by_cases h : i < n
  · simp [coord, h, hx ⟨i,h⟩ hi]
  · simp [coord, h]

theorem chain_hidden {n k : ℕ} (T : ℕ) {x : V n} (hx : x ∈ coords n k) :
    ∇ (chain T) x ∈ coords n (k+1) := by
  intro j hj
  rw [chain_gradient]
  obtain ⟨i, hi⟩ : ∃ i, j.val = i+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [hi, coord_hidden hx (by omega : k ≤ i), coord_hidden hx (by omega : k ≤ i+1)]
  simp

lemma norm_ge_abs_coord {n : ℕ} (x : V n) (j : Fin n) : |x j| ≤ ‖x‖ := by
  have h := Finset.single_le_sum (f := fun i : Fin n ↦ (x i)^2)
    (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ j)
  rw [← EuclideanSpace.real_norm_sq_eq] at h
  nlinarith [sq_abs (x j), abs_nonneg (x j), norm_nonneg x]

lemma rampSlope_one {t : ℝ} (h : |t| ≤ 1) : rampSlope t = 1 := by
  unfold rampSlope
  grind

lemma first_small {n T : ℕ} {x : V n}
    (h : ∃ i < T, |coord x (i+1)| ≤ 1) :
    ∃ j < T, 1 ≤ |coord x j| ∧ |coord x (j+1)| ≤ 1 := by
  let j := Nat.find h
  have hj := Nat.find_spec h
  refine ⟨j, hj.1, ?_, hj.2⟩
  cases e : j with
  | zero => simp [coord]
  | succ k =>
    by_contra! hl
    have hlt : k < Nat.find h := by change k < j; omega
    exact Nat.find_min h hlt ⟨by omega, hl.le⟩

theorem chain_partial_lower {n T : ℕ} (hT : T ≤ n) {x : V n}
    (h : ∃ i < T, |coord x (i+1)| ≤ 1) :
    ∃ j : Fin n, j.val < T ∧ (∇ (chain T) x) j ≤ -1 := by
  obtain ⟨i, hi, hprev, hcur⟩ := first_small h
  let j : Fin n := ⟨i, hi.trans_le hT⟩
  refine ⟨j, hi, ?_⟩
  rw [chain_gradient]
  simp only [j, hi, ite_true, D, gate_plateau hprev, rampSlope_one hcur, mul_one]
  split_ifs <;> linarith [B_nonneg (coord x (i+1)) (coord x (i+2))]

theorem chain_grad_lower {n T : ℕ} (hT : T ≤ n) {x : V n}
    (h : ∃ i < T, |coord x (i+1)| ≤ 1) : 1 ≤ ‖∇ (chain T) x‖ := by
  obtain ⟨j, _, hj⟩ := chain_partial_lower hT h
  linarith [norm_ge_abs_coord (∇ (chain T) x) j, neg_le_abs ((∇ (chain T) x) j)]

end GaussNewton.Lower
