import LongTails.Proofs.GaussNewton.LowerSmooth

noncomputable section
namespace GaussNewton.Lower
open scoped Gradient

def elbowTerm (u v : ℝ) := 2*(smoothPlus (v+1-oddBlock u) - (v+1))
def σ (u v : ℝ) := clip (v+1-oddBlock u)
def U (u v : ℝ) := -2*σ u v*oddSlope u
def W (u v : ℝ) := -2*(1-σ u v)

def elbow {n : ℕ} (k : ℕ) (x : V n) :=
  chain (k+1) x + elbowTerm (coord x (k+1)) (coord x (k+2))

lemma elbowTerm_deriv {n : ℕ} {u v : V n → ℝ} {du dv : V n →L[ℝ] ℝ} {x : V n}
    (hu : HasFDerivAt u du x) (hv : HasFDerivAt v dv x) :
    HasFDerivAt (fun y ↦ elbowTerm (u y) (v y))
      (U (u x) (v x) • du + W (u x) (v x) • dv) x := by
  have ht := (hv.add_const 1).fun_sub ((odd_deriv (u x)).comp_hasFDerivAt x hu)
  have hs := ((smoothPlus_deriv _).comp_hasFDerivAt x ht).fun_sub (hv.add_const 1)
  convert hs.const_mul 2 using 1
  · rfl
  ext w
  simp [U, W, σ]
  ring

theorem elbow_gradient {n : ℕ} (k : ℕ) (x : V n) (j : Fin n) :
    (∇ (elbow k) x) j = (∇ (chain (k+1)) x) j +
      (if j.val=k then U (coord x (k+1)) (coord x (k+2)) else 0) +
      (if j.val=k+1 then W (coord x (k+1)) (coord x (k+2)) else 0) := by
  have h := (chain_deriv (k+1) x).fun_add
    (elbowTerm_deriv (coord_deriv x (k+1)) (coord_deriv x (k+2)))
  rw [partial_gradient (elbow k) h, partial_gradient _ (chain_deriv (k+1) x) j]
  simp [dcoord_single, eq_comm, mul_ite, add_assoc]

lemma σ_bounds (u v : ℝ) : 0 ≤ σ u v ∧ σ u v ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

lemma U_nonpos (u v : ℝ) : U u v ≤ 0 := by
  unfold U
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (σ_bounds _ _).1)
    (oddSlope_bounds _).1

@[simp] lemma odd_zero : oddBlock 0 = 0 := by simp [oddBlock]
@[simp] lemma U_zero : U 0 0 = 0 := by norm_num [U, oddSlope]
@[simp] lemma W_zero : W 0 0 = 0 := by norm_num [W, σ, clip]

theorem elbow_hidden {n k t : ℕ} {x : V n} (hx : x ∈ coords n t) :
    ∇ (elbow k) x ∈ coords n (t+1) := by
  intro j hj
  rw [elbow_gradient, chain_hidden (k+1) hx j hj]
  by_cases ht : t ≤ k
  · simp [coord_hidden hx ht, coord_hidden hx (i := k+1) (by omega)]
  · simp [show j.val ≠ k by omega, show j.val ≠ k+1 by omega]

theorem elbow_zero (n k : ℕ) : elbow k (0 : V n) = -5/2 := by
  norm_num [elbow, chain_zero (Nat.zero_lt_succ _), elbowTerm, smoothPlus_mid]

theorem elbow_floor {n k : ℕ} {x : V n} (hx : coord x (k+2) = 0) :
    -3*((k : ℝ)+2)+1 ≤ elbow k x := by
  unfold elbow elbowTerm
  rw [hx]
  have h := (chain_bounds (k+1) x).1
  push_cast at h
  linarith [smoothPlus_nonneg (0+1-oddBlock (coord x (k+1)))]

theorem elbow_grad_lower {n k : ℕ} (hk : k+2 ≤ n) (x : V n) :
    1 ≤ ‖∇ (elbow k) x‖ := by
  let u := coord x (k+1)
  let v := coord x (k+2)
  by_cases he : ∃ i < k, |coord x (i+1)| ≤ 1
  · obtain ⟨j, hj, hp, hc⟩ := first_small he
    let a : Fin n := ⟨j, by omega⟩
    have hpart : (∇ (elbow k) x) a ≤ -1 := by
      rw [elbow_gradient, chain_gradient]
      simp [a, show j ≠ k by omega, show j ≠ k+1 by omega, show j < k+1 by omega,
        show j+1 < k+1 by omega, D, gate_plateau hp, rampSlope_one hc]
      exact B_nonneg _ _
    linarith [norm_ge_abs_coord (∇ (elbow k) x) a, neg_le_abs ((∇ (elbow k) x) a)]
  have hprev : 1 ≤ |coord x k| := by
    cases k with
    | zero => simp [coord]
    | succ l => by_contra! h; exact he ⟨l, by omega, h.le⟩
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k+1, by omega⟩
  have has : (∇ (elbow k) x) a = -rampSlope u + U u v := by
    rw [elbow_gradient, chain_gradient]
    simp [a, D, gate_plateau hprev, u, v]
  have hbs : (∇ (elbow k) x) b = W u v := by
    rw [elbow_gradient, chain_gradient]
    simp [b, u, v]
  have na := (neg_le_abs ((∇ (elbow k) x) a)).trans (norm_ge_abs_coord _ _)
  have nb := (neg_le_abs ((∇ (elbow k) x) b)).trans (norm_ge_abs_coord _ _)
  rw [has] at na
  rw [hbs] at nb
  by_cases h : |u| ≤ 1
  · rw [rampSlope_one h] at na
    linarith [U_nonpos u v]
  · have hs : oddSlope u = 1 := min_eq_right (le_of_not_ge h)
    unfold U at na
    rw [hs] at na
    unfold W at nb
    linarith [(rampSlope_bounds u).1]

lemma σ_lip (u v w z : ℝ) : |σ u v - σ w z| ≤ |u-w| + |v-z| := by
  have h := clip_lip.dist_le_mul (v+1-oddBlock u) (z+1-oddBlock w)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  unfold σ
  refine h.trans ?_
  rw [show v+1-oddBlock u-(z+1-oddBlock w) = (v-z) - (oddBlock u-oddBlock w) by ring]
  have ht := abs_sub (v-z) (oddBlock u-oddBlock w)
  linarith [odd_lip u w]

lemma U_lip (u v w z : ℝ) : |U u v-U w z| ≤ 4*|u-w|+2*|v-z| := by
  have hp := product_diff (a := σ u v) (b := oddSlope u) (c := σ w z) (d := oddSlope w)
    (by simpa [abs_of_nonneg (oddSlope_bounds _).1] using (oddSlope_bounds u).2)
    (by simpa [abs_of_nonneg (σ_bounds _ _).1] using (σ_bounds w z).2)
  simp only [one_mul] at hp
  rw [show U u v-U w z = -2*(σ u v * oddSlope u - σ w z*oddSlope w) by unfold U; ring, abs_mul]
  norm_num
  linarith [σ_lip u v w z, oddSlope_lip u w]

lemma W_lip (u v w z : ℝ) : |W u v-W w z| ≤ 2*|u-w|+2*|v-z| := by
  rw [show W u v-W w z = 2*(σ u v-σ w z) by unfold W; ring, abs_mul]
  norm_num
  linarith [σ_lip u v w z]

theorem elbow_lipschitz {n : ℕ} (k : ℕ) (x y : V n) :
    ‖∇ (elbow k) x-∇ (elbow k) y‖ ≤ 17*‖x-y‖ := by
  apply tridiagonal_estimate
  intro j
  change |(∇ (elbow k) x) j - (∇ (elbow k) y) j| ≤ _
  rw [elbow_gradient, elbow_gradient]
  by_cases hj : j.val = k
  · rw [chain_gradient, chain_gradient]
    simp [hj]
    have hd := D_lip (coord x k) (coord x (k+1)) (coord y k) (coord y (k+1))
    have hu := U_lip (coord x (k+1)) (coord x (k+2)) (coord y (k+1)) (coord y (k+2))
    unfold δ
    grind [abs_le, abs_nonneg]
  · by_cases hj' : j.val = k+1
    · rw [chain_gradient, chain_gradient]
      simp [hj']
      have hw := W_lip (coord x (k+1)) (coord x (k+2)) (coord y (k+1)) (coord y (k+2))
      unfold δ
      grind [abs_le, abs_nonneg]
    · simpa [hj, hj'] using chain_row_bound (k+1) x y j

end GaussNewton.Lower
