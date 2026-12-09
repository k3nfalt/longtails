import LongTails.Proofs.GaussNewton.LowerSmooth

noncomputable section
namespace GaussNewton.Lower.Geometric
open GaussNewton.Lower Set Finset MeasureTheory
open scoped Gradient

def negativePart (u : ℝ) := max (-u) 0

def penalty (u : ℝ) := ∫ t in (0:ℝ)..u, min t 0

lemma penalty_deriv (u : ℝ) : HasDerivAt penalty (-negativePart u) u := by
  have hc : Continuous (fun t : ℝ ↦ min t 0) := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter volume (nhds u)) hc.continuousAt
  rw [show -negativePart u = min u 0 by dsimp [negativePart]; grind]
  exact h

lemma penalty_value (u : ℝ) : penalty u = (negativePart u)^2/2 := by
  rcases le_total u 0 with hu|hu
  · have h : penalty u = ∫ t in (0:ℝ)..u, t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hu] at ht
      exact min_eq_left ht.2
    rw [h,integral_id]; simp [negativePart,max_eq_left (neg_nonneg.mpr hu)]
  · have h : penalty u = ∫ _ in (0:ℝ)..u, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hu] at ht
      exact min_eq_right ht.1
    simp [h,negativePart,max_eq_right (neg_nonpos.mpr hu)]

def eta (u : ℝ) := ramp u/3
def etaSlope (u : ℝ) := rampSlope u/3
lemma eta_deriv (u : ℝ) : HasDerivAt eta (etaSlope u) u := (ramp_deriv u).div_const 3
lemma eta_mem (u : ℝ) : 0 ≤ eta u ∧ eta u ≤ 1 := by
  obtain ⟨a,b⟩ := ramp_bounds u; dsimp [eta]; constructor <;> linarith
lemma etaSlope_mem (u : ℝ) : 0 ≤ etaSlope u ∧ etaSlope u ≤ 1 := by
  obtain ⟨a,b⟩ := rampSlope_bounds u; dsimp [etaSlope]; constructor <;> linarith

lemma finished_gap {u : ℝ} (hu : 1 ≤ u) : 1-eta u ≤ 2*(etaSlope u)^2 := by
  by_cases h : 2 ≤ u
  · rw [eta,ramp_plateau h]; nlinarith [sq_nonneg (etaSlope u)]
  · have h' : 0 ≤ u-1 := by linarith
    have habs : |u| = u := abs_of_nonneg (by linarith)
    rw [eta,ramp,smoothPlus_right (by linarith),smoothPlus_mid h' (by linarith),etaSlope,
      rampSlope,habs,max_eq_right (by linarith),min_eq_right (by linarith)]
    nlinarith [sq_nonneg (u-2)]

lemma unfinished_slope {u : ℝ} (hu : u < 1) : 1/3 ≤ negativePart u + etaSlope u := by
  have hn : 0 ≤ negativePart u := le_max_right _ _
  by_cases h : u ≤ -1
  · have hh : -u ≤ negativePart u := le_max_left _ _
    linarith [(etaSlope_mem u).1]
  · have hh := abs_le.mpr (show -1 ≤ u ∧ u ≤ 1 by constructor <;> linarith)
    rw [etaSlope,rampSlope,min_eq_left (by linarith [le_max_right (0:ℝ) (2-|u|)] : 1 ≤ max 0 (2-|u|))]
    linarith

def argument {n : ℕ} (q : ℝ) (x : V n) (i : ℕ) := coord x i/q^i

def block (a u : ℝ) := penalty u+1-gate a*eta u

def objective {n : ℕ} (q : ℝ) (x : V n) :=
  ∑ i ∈ range n, (q^(i+1))^2 * block (argument q x i) (argument q x (i+1))

def own (a u : ℝ) := negativePart u + gate a * etaSlope u

def next (u v : ℝ) := gateSlope u * eta v

lemma own_nonneg (a u : ℝ) : 0 ≤ own a u :=
  add_nonneg (le_max_right _ _) (mul_nonneg (gate_bounds _).1 (etaSlope_mem _).1)
lemma next_nonneg (u v : ℝ) : 0 ≤ next u v := mul_nonneg (gateSlope_bounds _).1 (eta_mem _).1

lemma arg_deriv {n : ℕ} (q : ℝ) (x : V n) (i : ℕ) :
    HasFDerivAt (fun x : V n ↦ argument q x i) ((q^i)⁻¹ • dcoord n i) x := by
  simpa only [argument,div_eq_inv_mul] using (coord_deriv x i).const_mul ((q^i)⁻¹)

lemma block_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a u : E → ℝ} {A U : E →L[ℝ] ℝ} {x : E} (ha : HasFDerivAt a A x) (hu : HasFDerivAt u U x) :
    HasFDerivAt (fun x ↦ block (a x) (u x))
      (-next (a x) (u x) • A - own (a x) (u x) • U) x := by
  have h := (((penalty_deriv (u x)).comp_hasFDerivAt x hu).add_const 1).fun_sub
    (((gate_deriv (a x)).comp_hasFDerivAt x ha).fun_mul ((eta_deriv (u x)).comp_hasFDerivAt x hu))
  convert! h using 1
  ext v; simp [own,next,smul_apply,smul_eq_mul]; ring

lemma objective_deriv {n : ℕ} (q : ℝ) (x : V n) : HasFDerivAt (objective q)
    (∑ i ∈ range n, (q^(i+1))^2 •
      (-next (argument q x i) (argument q x (i+1)) • ((q^i)⁻¹ • dcoord n i) -
      own (argument q x i) (argument q x (i+1)) • ((q^(i+1))⁻¹ • dcoord n (i+1)))) x :=
  HasFDerivAt.fun_sum (u := range n) fun i _ ↦ (block_deriv (arg_deriv q x i)
    (arg_deriv q x (i+1))).const_mul _

def component {n : ℕ} (q : ℝ) (x : V n) (i : ℕ) :=
  own (argument q x i) (argument q x (i+1)) +
    if i+1<n then q^2*next (argument q x (i+1)) (argument q x (i+2)) else 0

lemma own_le_component {n : ℕ} (q : ℝ) (x : V n) (i : ℕ) :
    own (argument q x i) (argument q x (i+1)) ≤ component q x i := by
  dsimp [component]; split <;> linarith [mul_nonneg (sq_nonneg q)
    (next_nonneg (argument q x (i+1)) (argument q x (i+2)))]

lemma objective_gradient {n : ℕ} {q : ℝ} (hq : 0 < q) (x : V n) (j : Fin n) :
    (∇ (objective q) x) j = -q^(j.val+1)*component q x j.val := by
  rw [partial_gradient _ (objective_deriv q x)]
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul, sub_apply, dcoord_single,
    Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero, mul_sub, sum_sub_distrib, sum_ite_eq',
    Finset.mem_range, ite_eq_left j.isLt]
  dsimp [component]
  split_ifs <;> simp only [pow_succ] <;> field_simp <;> ring

lemma diff_arg {n : ℕ} {q : ℝ} (hq : 0 < q) (x y : V n) (i : ℕ) :
    q^i * |argument q x i-argument q y i| = δ x y i := by
  rw [argument,argument,← sub_div,abs_div,abs_of_pos (pow_pos hq i)]
  dsimp [δ]; field_simp

lemma own_lip (a u b v : ℝ) : |own a u-own b v| ≤ 2*|a-b|+2*|u-v| := by
  have hn : |negativePart u-negativePart v| ≤ |u-v| := by
    dsimp [negativePart]; grind [abs_of_nonneg,abs_of_nonpos]
  have he := product_diff (a := gate a) (b := etaSlope u) (c := gate b) (d := etaSlope v)
    (by simpa [abs_of_nonneg (etaSlope_mem u).1] using (etaSlope_mem u).2)
    (by simpa [abs_of_nonneg (gate_bounds b).1] using (gate_bounds b).2)
  have hs : |etaSlope u-etaSlope v| ≤ |u-v| := by
    rw [etaSlope,etaSlope,← sub_div,abs_div]; norm_num; linarith [rampSlope_lip u v,abs_nonneg (u-v)]
  unfold own
  rw [add_sub_add_comm]
  apply (abs_add_le ..).trans
  linarith [gate_lip a b]

lemma next_lip (u a v b : ℝ) : |next u a-next v b| ≤ 4*|u-v|+2*|a-b| := by
  have h := product_diff (a := gateSlope u) (b := eta a) (c := gateSlope v) (d := eta b)
    (by simpa [abs_of_nonneg (eta_mem a).1] using (eta_mem a).2)
    (by simpa [abs_of_nonneg (gateSlope_bounds v).1] using (gateSlope_bounds v).2.trans (min_le_left _ _))
  have he : |eta a-eta b| ≤ |a-b| := by
    rw [eta,eta,← sub_div,abs_div]; norm_num; linarith [ramp_lip a b,abs_nonneg (a-b)]
  dsimp [next]
  linarith [gateSlope_lip u v]

lemma objective_lipschitz {n : ℕ} {q : ℝ} (hq : 0 < q) (h1 : q ≤ 1) (x y : V n) :
    ‖∇ (objective q) x-∇ (objective q) y‖ ≤ 17*‖x-y‖ := by
  apply tridiagonal_estimate _ x y
  intro j
  rw [PiLp.sub_apply, objective_gradient hq, objective_gradient hq,← mul_sub, abs_mul,abs_neg,
    abs_of_pos (pow_pos hq _)]
  let i := j.val
  let a := argument q x
  let b := argument q y
  let d k := |a k-b k|
  have hd k : 0 ≤ d k := abs_nonneg _
  have hdval k : q^k*d k=δ x y k := diff_arg hq x y k
  have ho := own_lip (a i) (a (i+1)) (b i) (b (i+1))
  have hnext := next_lip (a (i+1)) (a (i+2)) (b (i+1)) (b (i+2))
  have hdiff : |component q x i-component q y i| ≤ 2*d i+2*d (i+1)+q^2*(4*d (i+1)+2*d (i+2)) := by
    dsimp only [component]
    by_cases h : i+1<n
    · simp only [ite_eq_left h,add_sub_add_comm,← mul_sub]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg (sq_nonneg q)]
      exact add_le_add ho (mul_le_mul_of_nonneg_left hnext (sq_nonneg q))
    · simp only [ite_eq_right h,add_zero]; linarith [mul_nonneg (sq_nonneg q)
        (show 0 ≤ 4*d (i+1)+2*d (i+2) by linarith [hd (i+1),hd (i+2)])]
  change q^(i+1)*|component q x i-component q y i| ≤ _
  apply (mul_le_mul_of_nonneg_left hdiff (pow_pos hq _).le).trans
  change _ ≤ 2*δ x y i + 13*δ x y (i+1) + 2*δ x y (i+2)
  rw [← hdval i,← hdval (i+1),← hdval (i+2)]
  have q2 : q^2 ≤ 1 := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h1)]
  have hl := mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_pos hq i).le (hd i))
  have hm := mul_le_mul_of_nonneg_right q2 (mul_nonneg (pow_pos hq (i+1)).le (hd (i+1)))
  have hr := mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_pos hq (i+2)).le (hd (i+2)))
  simp only [pow_succ] at *
  nlinarith [mul_nonneg (mul_nonneg (pow_pos hq i).le hq.le) (hd (i+1))]

end GaussNewton.Lower.Geometric
