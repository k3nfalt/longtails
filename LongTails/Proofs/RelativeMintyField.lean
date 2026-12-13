import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

open scoped RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.RelativeMintyRotation

open Real

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

def angle (θ u : ℝ) := π / 2 * min 1 (max 0 (|u| - θ))

lemma angle_mem (θ u : ℝ) : angle θ u ∈ Set.Icc 0 (π / 2) := by
  constructor
  · unfold angle
    positivity
  · exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

lemma angle_zero {θ u : ℝ} (h : |u| ≤ θ) : angle θ u = 0 := by
  simp [angle, max_eq_left (sub_nonpos.mpr h)]

lemma angle_top {θ u : ℝ} (h : θ + 1 ≤ |u|) : angle θ u = π / 2 := by
  rw [angle, min_eq_left ((show 1 ≤ |u| - θ by linarith).trans (le_max_right _ _)), mul_one]

lemma angle_lip (θ u v : ℝ) : |angle θ u - angle θ v| ≤ 2 * |u - v| := by
  unfold angle
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
  apply mul_le_mul (by linarith [Real.pi_le_four]) _ (abs_nonneg _) (by norm_num)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [sub_sub_sub_cancel_right]
  exact abs_abs_sub_abs_le_abs_sub _ _

def turn (θ : ℝ) (x : E) (p : E × ℝ) (i : Fin d) : E × ℝ :=
  (cos (angle θ (x i)) • (p.1 + EuclideanSpace.single i p.2), sin (angle θ (x i)))

def run (θ : ℝ) (x : E) (l : List (Fin d)) := l.foldl (turn θ x) (0, 1)

lemma run_step (θ : ℝ) (x : E) (l : List (Fin d)) (i : Fin d) :
    run θ x (l ++ [i]) = turn θ x (run θ x l) i := by
  simp [run]

lemma support (θ : ℝ) (x : E) (l : List (Fin d)) (j : Fin d) (hj : j ∉ l) :
    (run θ x l).1 j = 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton l i ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at hj
    simp [run_step, turn, ih hj.1, hj.2]

lemma insert_sq (u : E) (a : ℝ) (i : Fin d) (h : u i = 0) :
    ‖u + EuclideanSpace.single i a‖ ^ 2 = ‖u‖ ^ 2 + a ^ 2 := by
  rw [norm_add_sq_real]
  simp [EuclideanSpace.inner_single_right, h, Real.norm_eq_abs]

lemma energy (θ : ℝ) (x : E) (l : List (Fin d)) (hl : l.Nodup) :
    ‖(run θ x l).1‖ ^ 2 + (run θ x l).2 ^ 2 = 1 := by
  induction l using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton l i ih =>
    have hp : i ∉ l := fun hi => (List.nodup_append.mp hl).2.2 i hi i (by simp) rfl
    rw [run_step]
    simp only [turn, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      insert_sq _ _ _ (support θ x l i hp), ih (List.nodup_append.mp hl).1, mul_one]
    exact Real.cos_sq_add_sin_sq _

lemma chord (u v : E) (hu : ‖u‖ ^ 2 = 1) (hv : ‖v‖ ^ 2 = 1)
    (s t : ℝ) (ht : 0 ≤ cos t) :
    ‖cos s • u - cos t • v‖ ^ 2 + (sin s - sin t) ^ 2 ≤ ‖u - v‖ ^ 2 + (s - t) ^ 2 := by
  have he : ‖cos s • u - cos t • v‖ ^ 2 + (sin s - sin t) ^ 2 =
      cos s * cos t * ‖u - v‖ ^ 2 + 2 - 2 * cos (s - t) := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hv,
      real_inner_smul_left, real_inner_smul_right, Real.cos_sub]
    linarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]
  rw [he]
  have hc := (mul_le_of_le_one_left ht (Real.cos_le_one s)).trans (Real.cos_le_one t)
  linarith [mul_le_of_le_one_left (sq_nonneg ‖u - v‖) hc,
    Real.one_sub_sq_div_two_le_cos (x := s - t)]

lemma run_lip (θ : ℝ) (x y : E) (l : List (Fin d)) (hl : l.Nodup) :
    ‖(run θ x l).1 - (run θ y l).1‖ ^ 2 + ((run θ x l).2 - (run θ y l).2) ^ 2 ≤
      4 * ∑ i ∈ l.toFinset, (x i - y i) ^ 2 := by
  induction l using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton l i ih =>
    have hp : i ∉ l := fun hi => (List.nodup_append.mp hl).2.2 i hi i (by simp) rfl
    have hn := (List.nodup_append.mp hl).1
    have hu (z : E) : ‖(run θ z l).1 + EuclideanSpace.single i (run θ z l).2‖ ^ 2 = 1 :=
      (insert_sq _ _ _ (support θ z l i hp)).trans (energy θ z l hn)
    have hc (z : E) : 0 ≤ cos (angle θ (z i)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(angle_mem θ (z i)).1, Real.pi_pos],
        (angle_mem θ (z i)).2⟩
    rw [run_step, run_step]
    apply (chord _ _ (hu x) (hu y) _ _ (hc y)).trans
    rw [add_sub_add_comm, ← PiLp.single_sub,
      insert_sq _ _ _ (by simp [support θ x l i hp, support θ y l i hp])]
    have ha := pow_le_pow_left₀ (abs_nonneg _) (angle_lip θ (x i) (y i)) 2
    rw [sq_abs, mul_pow, sq_abs] at ha
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.union_singleton, Finset.sum_insert (by simpa using hp : i ∉ l.toFinset)]
    linarith [ih hn]

lemma drift_step (θ u a b D : ℝ) (ha : 0 ≤ a)
    (hb : b + a ^ 2 ≤ D) (hD : 8 ≤ D) :
    cos (angle θ u) * (b + u * a) + sin (angle θ u) ^ 2 ≤ D + θ ^ 2 := by
  by_cases hu : θ + 1 ≤ |u|
  · rw [angle_top hu, Real.cos_pi_div_two, Real.sin_pi_div_two]
    nlinarith
  let t := angle θ u
  have hc : 0 ≤ cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [(angle_mem θ u).1, Real.pi_pos], (angle_mem θ u).2⟩
  have hs : |u| ≤ θ + sin t := by
    have hh := Real.le_sin_mul (show 0 ≤ max 0 (|u| - θ) from le_max_left _ _)
      (max_le (by norm_num) (by linarith))
    have ht : t = π / 2 * max 0 (|u| - θ) := by
      exact congrArg (π / 2 * ·) (min_eq_right (max_le (by norm_num) (by linarith)))
    rw [ht]
    linarith [le_max_right (0 : ℝ) (|u| - θ)]
  have he : b + u * a ≤ D + θ ^ 2 + sin t ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right ((le_abs_self u).trans hs) ha,
      sq_nonneg (a - θ), sq_nonneg (a - sin t)]
  have h1 := Real.cos_le_one t
  have h2 : sin t ^ 2 ≤ 2 * (1 - cos t) := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (1 - cos t)]
  change cos t * _ + sin t ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left he hc,
    mul_le_of_le_one_left (sq_nonneg θ) h1, mul_le_of_le_one_left (sq_nonneg (sin t)) h1]

lemma carry_nonneg (θ : ℝ) (x : E) (l : List (Fin d)) : 0 ≤ (run θ x l).2 := by
  induction l using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton l i _ =>
    rw [run_step]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (angle_mem θ (x i)).1
      (by linarith [(angle_mem θ (x i)).2, Real.pi_pos])

lemma drift (θ : ℝ) (x : E) (l : List (Fin d)) :
    ⟪x, (run θ x l).1⟫ + (run θ x l).2 ^ 2 ≤ 8 + l.length * θ ^ 2 := by
  induction l using List.reverseRecOn with
  | nil => norm_num [run]
  | append_singleton l i ih =>
    have h := drift_step θ (x i) _ _ _ (carry_nonneg θ x l) ih
      (by exact le_add_of_nonneg_right (by positivity))
    rw [run_step]
    simp only [turn, real_inner_smul_right, inner_add_right, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith

end LongTails.Proofs.RelativeMintyRotation
end

noncomputable section

namespace LongTails.Proofs.RelativeMintyField

open RelativeMintyRotation

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

structure Chain (d n : ℕ) where
  π : Fin (n + 1) ↪ Fin d
  θ : ℝ
  H : ℝ
  M : ℝ
  ht : 0 ≤ θ
  ht1 : θ ≤ 1
  hsize : (n + 1 : ℝ) * θ ^ 2 ≤ 1
  hH : 64 ≤ H
  hM : 128 ≤ M
  hm : 32 * M = H ^ 2

namespace Chain

variable (q : Chain d n)

def j := q.π (Fin.last n)

def z : E := EuclideanSpace.single q.j q.H

def v (x : E) := (run q.θ x (List.ofFn q.π)).1

def c (x : E) := 1 + q.M * (1 - q.H / max q.H ‖x‖)

def field (x : E) := q.c x • x - q.z - q.M • q.v x

lemma z_norm : ‖q.z‖ = q.H := by
  simp [z, Real.norm_eq_abs, abs_of_nonneg (by linarith [q.hH] : 0 ≤ q.H)]

lemma v_energy (x : E) :
    ‖q.v x‖ ^ 2 + Real.sin (angle q.θ (x q.j)) ^ 2 = 1 := by
  have h := energy q.θ x (List.ofFn q.π) (List.nodup_ofFn.mpr q.π.injective)
  unfold v j
  rw [List.ofFn_succ_last, run_step] at h ⊢
  exact h

lemma v_norm (x : E) : ‖q.v x‖ ≤ 1 := by
  nlinarith [q.v_energy x, sq_nonneg (Real.sin (angle q.θ (x q.j)))]

lemma v_zero (x : E) (hx : q.θ + 1 ≤ |x q.j|) : q.v x = 0 := by
  have h := q.v_energy x
  rw [angle_top hx, Real.sin_pi_div_two] at h
  exact norm_eq_zero.mp (by nlinarith)

lemma v_lip (x y : E) : ‖q.v x - q.v y‖ ≤ 2 * ‖x - y‖ := by
  have h := run_lip q.θ x y (List.ofFn q.π) (List.nodup_ofFn.mpr q.π.injective)
  have he : ∑ i ∈ (List.ofFn q.π).toFinset, (x i - y i) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  unfold v
  nlinarith [sq_nonneg ((run q.θ x (List.ofFn q.π)).2 - (run q.θ y (List.ofFn q.π)).2),
    norm_nonneg (x - y)]

lemma v_inner (x : E) : ⟪x, q.v x⟫ ≤ 9 := by
  have h := drift q.θ x (List.ofFn q.π)
  rw [List.length_ofFn, Nat.cast_add, Nat.cast_one] at h
  unfold v
  linarith [q.hsize, sq_nonneg (run q.θ x (List.ofFn q.π)).2]

lemma v_last (x : E) : 0 ≤ ⟪q.z, q.v x⟫ := by
  let l := List.ofFn (fun i : Fin n => q.π i.castSucc)
  have hj : q.j ∉ l := by
    intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    have hi' : i.castSucc = Fin.last n := q.π.injective hi
    have := congrArg Fin.val hi'
    simp at this
    omega
  have hc := Real.cos_nonneg_of_mem_Icc (show angle q.θ (x q.j) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [(angle_mem q.θ (x q.j)).1, Real.pi_pos], (angle_mem q.θ (x q.j)).2⟩)
  unfold z v
  rw [EuclideanSpace.inner_single_left, List.ofFn_succ_last, run_step]
  change 0 ≤ q.H * (turn q.θ x (run q.θ x l) q.j).1 q.j
  simp [turn, support q.θ x l q.j hj]
  have ha := carry_nonneg q.θ x l
  have hh : 0 < q.H := by linarith [q.hH]
  positivity

lemma c_bounds (x : E) : 1 ≤ q.c x ∧ q.c x ≤ 1 + q.M := by
  have hh : 0 < q.H := by linarith [q.hH]
  have hm : 0 ≤ q.M := by linarith [q.hM]
  have h : q.H / max q.H ‖x‖ ≤ 1 := (div_le_one (by positivity)).mpr (le_max_left _ _)
  unfold c
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hm (sub_nonneg.mpr h))
  · exact add_le_add_right (mul_le_of_le_one_right hm (by
      exact sub_le_self _ (by positivity))) _

lemma c_small (x : E) (h : ‖x‖ ≤ q.H) : q.c x = 1 := by
  simp [c, max_eq_left h, ne_of_gt (show 0 < q.H by linarith [q.hH])]

lemma root : q.field q.z = 0 := by
  have he : q.θ + 1 ≤ |q.z q.j| := by
    simp [z]
    linarith [q.ht1, q.hH, le_abs_self q.H]
  simp [field, q.c_small q.z q.z_norm.le, q.v_zero q.z he]

lemma radial_lip (x y : E) :
    ‖q.c x • x - q.c y • y‖ ≤ (1 + 2 * q.M) * ‖x - y‖ := by
  let a := max q.H ‖x‖
  let b := max q.H ‖y‖
  have hh : 0 < q.H := by linarith [q.hH]
  have hm : 0 < q.M := by linarith [q.hM]
  have ha : 0 < a := hh.trans_le (le_max_left _ _)
  have hb : 0 < b := hh.trans_le (le_max_left _ _)
  have hab : |a - b| ≤ ‖x - y‖ :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) (abs_norm_sub_norm_le x y))
  have he : |q.c x - q.c y| * ‖y‖ ≤ q.M * ‖x - y‖ := by
    have e : q.c x - q.c y = q.M * (q.H / a) * (a - b) / b := by
      change 1 + q.M * (1 - q.H / a) - (1 + q.M * (1 - q.H / b)) = _
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hb, abs_mul, abs_of_pos (by positivity : 0 < q.M * (q.H / a))]
    calc
      _ ≤ q.M * (q.H / a) * |a - b| / b * b :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ ≤ _ := by
        rw [div_mul_cancel₀ _ hb.ne']
        exact mul_le_mul (mul_le_of_le_one_right hm.le ((div_le_one ha).mpr (le_max_left _ _)))
          hab (abs_nonneg _) hm.le
  rw [show q.c x • x - q.c y • y = q.c x • (x - y) + (q.c x - q.c y) • y by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [(q.c_bounds x).1] : 0 ≤ q.c x)]
  linarith [mul_le_mul_of_nonneg_right (q.c_bounds x).2 (norm_nonneg (x - y))]

lemma lip (x y : E) : ‖q.field x - q.field y‖ ≤ (1 + 4 * q.M) * ‖x - y‖ := by
  unfold field
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_right, ← smul_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.hM] : 0 < q.M)]
  linarith [q.radial_lip x y, mul_le_mul_of_nonneg_left (q.v_lip x y)
    (show 0 ≤ q.M by linarith [q.hM])]

lemma radial_inner (x : E) :
    ‖x - q.z‖ ^ 2 ≤ ⟪q.c x • x - q.z, x - q.z⟫ := by
  have h : 0 ≤ (q.c x - 1) * ⟪x, x - q.z⟫ := by
    by_cases hx : ‖x‖ ≤ q.H
    · simp [q.c_small x hx]
    apply mul_nonneg (sub_nonneg.mpr (q.c_bounds x).1)
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hi := real_inner_le_norm x q.z
    rw [q.z_norm] at hi
    nlinarith [norm_nonneg x]
  rw [show q.c x • x - q.z = x - q.z + (q.c x - 1) • x by module, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right h

lemma qsm (x : E) : ‖x - q.z‖ ^ 2 ≤ 2 * ⟪q.field x, x - q.z⟫ := by
  have h := q.radial_inner x
  rw [field, inner_sub_left, real_inner_smul_left]
  by_cases hx : q.θ + 1 ≤ |x q.j|
  · rw [q.v_zero x hx, inner_zero_left]
    nlinarith [sq_nonneg ‖x - q.z‖]
  have hz : q.H - 2 ≤ ‖x - q.z‖ := by
    have hh := PiLp.norm_apply_le (x - q.z) q.j
    simp [z, Real.norm_eq_abs] at hh
    unfold z
    linarith [neg_le_abs (x q.j - q.H), q.ht1, le_abs_self (x q.j)]
  have he : 18 * q.M ≤ ‖x - q.z‖ ^ 2 := by
    nlinarith [q.hm, q.hH, sq_nonneg (q.H - 64)]
  rw [real_inner_comm (x - q.z) (q.v x), inner_sub_left (x : E)]
  have hi : ⟪x, q.v x⟫ - ⟪q.z, q.v x⟫ ≤ 9 := by linarith [q.v_inner x, q.v_last x]
  linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ q.M by linarith [q.hM])]

def reply (x : E) :=
  if 2 * q.H ≤ ‖x‖ then q.c x • x
  else if |x q.j| ≤ q.θ then q.c x • x - q.M • q.v x
  else q.field x

def preview (r : ℕ) (x : E) :=
  if 2 * q.H ≤ ‖x‖ then q.c x • x
  else q.c x • x - q.M • (run q.θ x ((List.ofFn q.π).take (r + 1))).1

lemma far (x : E) (hx : 2 * q.H ≤ ‖x‖) : q.M * q.H / 2 ≤ ‖q.field x‖ := by
  have hh : 0 < q.H := by linarith [q.hH]
  have hm : 0 < q.M := by linarith [q.hM]
  have hv : ‖q.M • q.v x‖ ≤ q.M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
    exact mul_le_of_le_one_right hm.le (q.v_norm x)
  have hc : ‖q.c x • x‖ = ‖x‖ + q.M * (‖x‖ - q.H) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [(q.c_bounds x).1] : 0 < q.c x),
      c, max_eq_right (by linarith : q.H ≤ ‖x‖)]
    have hn : 0 < ‖x‖ := by linarith
    field_simp
  unfold field
  have hi := norm_sub_norm_le (q.c x • x) q.z
  rw [q.z_norm, hc] at hi
  have hj := norm_sub_norm_le (q.c x • x - q.z) (q.M • q.v x)
  nlinarith [q.hH, q.hM, mul_le_mul_of_nonneg_left hx hm.le]

lemma hidden (x : E) (hx : |x q.j| ≤ q.θ) : q.M / 2 ≤ ‖q.field x‖ := by
  have hv := q.v_energy x
  rw [angle_zero hx, Real.sin_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hv
  have hm : 0 < q.M := by linarith [q.hM]
  have hc : 0 < q.c x := by linarith [(q.c_bounds x).1]
  by_cases h : q.c x ≤ q.M / 32
  · have hi : ⟪q.c x • x - q.z, q.v x⟫ ≤ q.M / 32 * 9 := by
      rw [inner_sub_left, real_inner_smul_left]
      linarith [q.v_last x, mul_le_mul_of_nonneg_left (q.v_inner x) hc.le]
    have he : (q.M / 2) ^ 2 ≤ ‖q.field x‖ ^ 2 := by
      rw [field, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hm,
        mul_pow, hv, real_inner_smul_right]
      nlinarith [sq_nonneg ‖q.c x • x - q.z‖, mul_le_mul_of_nonneg_left hi hm.le]
    exact le_of_sq_le_sq he (norm_nonneg _)
  · have hh : q.H < ‖x‖ := by
      by_contra! h'
      linarith [q.c_small x h', q.hM]
    have he : 2 * q.M ≤ q.c x * ‖x‖ := by
      linarith [mul_le_mul_of_nonneg_left (show 64 ≤ ‖x‖ by linarith [q.hH]) hc.le]
    have hz : 2 * q.H ≤ q.M := by nlinarith [q.hm, q.hH]
    have hi := norm_sub_norm_le (q.c x • x) q.z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, q.z_norm] at hi
    have hj := norm_sub_norm_le (q.c x • x - q.z) (q.M • q.v x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm] at hj
    unfold field
    linarith [mul_le_of_le_one_right hm.le (q.v_norm x)]

lemma relative (α : ℝ) (ha : 0 < α) (haH : 64 = α * q.H) (haM : 2 * q.H = α * q.M)
    (x : E) : ‖q.reply x - q.field x‖ ≤ α * ‖q.field x‖ := by
  unfold reply
  split_ifs with h h'
  · have hb := mul_le_mul_of_nonneg_left (q.far x h) ha.le
    rw [show α * (q.M * q.H / 2) = 32 * q.M by linarith [congrArg (fun t : ℝ => t * q.M) haH]] at hb
    rw [show q.c x • x - q.field x = q.z + q.M • q.v x by unfold field; abel]
    apply (norm_add_le _ _).trans
    have hm : 0 < q.M := by linarith [q.hM]
    rw [q.z_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hm]
    nlinarith [q.v_norm x, q.hM, q.hH, q.hm]
  · have hb := mul_le_mul_of_nonneg_left (q.hidden x h') ha.le
    rw [show q.c x • x - q.M • q.v x - q.field x = q.z by unfold field; abel, q.z_norm]
    linarith
  · rw [sub_self, norm_zero]
    positivity

lemma idle (θ : ℝ) (x v : E) (l : List (Fin d)) (h : ∀ i ∈ l, |x i| ≤ θ) :
    l.foldl (turn θ x) (v, 0) = (v, 0) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, show turn θ x (v, 0) i = (v, 0) by
      simp [turn, angle_zero (h i (by simp))]]
    exact ih (fun j hj => h j (by simp [hj]))

lemma preview_eq (r : ℕ) (x : E) (hr : r < n)
    (hs : ‖x‖ < 2 * q.H → ∀ i, r ≤ i.val → |x (q.π i)| ≤ q.θ) :
    q.preview r x = q.reply x := by
  unfold preview reply
  by_cases hx : 2 * q.H ≤ ‖x‖
  · simp [hx]
  have h := hs (lt_of_not_ge hx)
  rw [ite_eq_right hx, ite_eq_right hx, ite_eq_left (show |x q.j| ≤ q.θ from h (Fin.last n) hr.le)]
  let l := List.ofFn q.π
  have hl : l.length = n + 1 := List.length_ofFn
  have hi : r < l.length := by omega
  have hj : |x l[r]| ≤ q.θ := by
    simpa only [l, List.getElem_ofFn] using h ⟨r, by omega⟩ le_rfl
  have ht : (run q.θ x (l.take (r + 1))).2 = 0 := by
    rw [List.take_succ_eq_append_getElem hi, run_step]
    simp [turn, angle_zero hj]
  have hd : ∀ i ∈ l.drop (r + 1), |x i| ≤ q.θ := by
    intro i hi'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi'
    rw [List.getElem_drop]
    simpa only [l, List.getElem_ofFn] using h ⟨r + 1 + k, by rw [List.length_drop, hl] at hk; omega⟩ (by simp; omega)
  have he : run q.θ x l = run q.θ x (l.take (r + 1)) := by
    conv => lhs; rw [← List.take_append_drop (r + 1) l, run, List.foldl_append]
    change (l.drop (r + 1)).foldl (turn q.θ x) (run q.θ x (l.take (r + 1))) = _
    generalize run q.θ x (l.take (r + 1)) = p at ht ⊢
    obtain ⟨v,a⟩ := p
    change a = 0 at ht
    subst a
    exact idle _ _ _ _ hd
  unfold v
  rw [show run q.θ x (List.ofFn q.π) = _ from he]

lemma take_eq (π ρ : Fin (n + 1) ↪ Fin d) (r : ℕ)
    (h : ∀ i, i.val ≤ r → π i = ρ i) :
    (List.ofFn π).take (r + 1) = (List.ofFn ρ).take (r + 1) := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp only [List.length_take, List.length_ofFn] at hi
  simp only [List.getElem_take, List.getElem_ofFn]
  exact h _ (by simp; omega)

end Chain

end LongTails.Proofs.RelativeMintyField

end
