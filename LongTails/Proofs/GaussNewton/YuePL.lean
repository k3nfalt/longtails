import LongTails.Proofs.GaussNewton.YueBlocks

noncomputable section
namespace GaussNewton.Lower.Geometric
open GaussNewton.Lower Finset Set
open scoped Gradient

def weight (q : ℝ) (i : ℕ) := (q^(i+1))^2

lemma weight_succ (q : ℝ) (i : ℕ) : weight q (i+1) = q^2*weight q i := by
  dsimp [weight]; rw [pow_succ q (i+1)]; ring

lemma tail_sum (q : ℝ) {n j : ℕ} (hj : j ≤ n) :
    (1-q^2)*(∑ i ∈ Finset.range n, if j ≤ i then weight q i else 0) = weight q j-weight q n := by
  induction n, hj using Nat.le_induction with
  | base =>
    rw [sum_eq_zero (fun i hi ↦ ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi)))]; ring
  | succ n hn ih => rw [sum_range_succ,ite_eq_left hn,mul_add,ih,weight_succ q n]; ring

private lemma coordinate_bound {q : ℝ} (hq : 0 < q) {n : ℕ} (x : V n) (j : Fin n)
    (i : ℕ) (hprev : i < (n:ℕ) → 1 ≤ argument q x i) (hi : i=j.val)
    (hgood : 1 ≤ argument q x (i+1)) :
    weight q i*block (argument q x i) (argument q x (i+1)) ≤ 2*((∇ (objective q) x) j)^2 := by
  subst i
  let a := argument q x j.val
  let u := argument q x (j.val+1)
  have ha : gate a=1 := gate_plateau (hprev j.isLt)
  have hn : negativePart u=0 := max_eq_right (by change -argument q x (j.val+1) ≤ 0; linarith)
  have hc := own_le_component q x j.val
  change own a u ≤ _ at hc
  rw [own,ha,hn,one_mul,zero_add] at hc
  have hsq := (sq_le_sq₀ (etaSlope_mem u).1 ((etaSlope_mem u).1.trans hc)).mpr hc
  rw [objective_gradient hq, mul_pow, neg_sq]
  change weight q j.val*block a u ≤ 2*(weight q j.val*(component q x j.val)^2)
  rw [block,penalty_value,hn,ha]; norm_num
  have hgb := finished_gap hgood
  have hscale := mul_le_mul_of_nonneg_left (le_trans hgb (mul_le_mul_of_nonneg_left hsq (by norm_num)))
    (sq_nonneg (q^(j.val+1)))
  dsimp only [weight,u] at *; linarith

lemma pl_inequality {n : ℕ} {q : ℝ} (hq : 0 < q) (h1 : q < 1) (x : V n) :
    (1-q^2)*objective q x ≤ 12*‖∇ (objective q) x‖^2 := by
  classical
  let a i := argument q x i
  let bad (i : ℕ) := i<n ∧ a (i+1)<1
  let j := if h : ∃ i, bad i then Nat.find h else n
  have hj : j ≤ n := by
    dsimp [j]; split
    · exact (Nat.find_spec ‹∃ i, bad i›).1.le
    · exact le_rfl
  have hpre (i : ℕ) (hi : i<j) : 1 ≤ a (i+1) := by
    by_contra! hbad
    have h : ∃ k, bad k := ⟨i,hi.trans_le hj,hbad⟩
    have hmin := Nat.find_min' h (show bad i from ⟨hi.trans_le hj,hbad⟩)
    simp only [j,dite_eq_left h] at hi; omega
  have hlast : j<n → a (j+1)<1 := by
    intro hlt
    by_cases h : ∃ i, bad i
    · simpa only [j,dite_eq_left h] using (Nat.find_spec h).2
    · simp [j,h] at hlt
  have hprev (i : ℕ) (hi : i ≤ j) : 1 ≤ a i := by
    cases i with
    | zero => simp [a,argument,coord]
    | succ i => exact hpre i (by omega)
  let g := ∇ (objective q) x
  have hp (i : Fin n) : weight q i.val*block (a i.val) (a (i.val+1)) ≤
      2*(g i)^2 + (if j ≤ i.val then weight q i.val else 0) := by
    by_cases hi : i.val < j
    · simp only [ite_eq_right (not_le_of_gt hi),add_zero]
      exact coordinate_bound hq x i i.val (fun _ ↦ hprev _ hi.le) rfl (hpre _ hi)
    · simp only [ite_eq_left (le_of_not_gt hi)]
      have hn : 0 ≤ negativePart (a (i.val+1)) := le_max_right _ _
      have hc := own_le_component q x i.val
      have hl : negativePart (a (i.val+1)) ≤ component q x i.val :=
        (le_add_of_nonneg_right (mul_nonneg (gate_bounds _).1 (etaSlope_mem _).1)).trans hc
      have hs := (sq_le_sq₀ hn (hn.trans hl)).mpr hl
      have hprod := mul_nonneg (gate_bounds (a i)).1 (eta_mem (a (i.val+1))).1
      change _ ≤ 2*((∇ (objective q) x) i)^2+_
      rw [objective_gradient hq,mul_pow,neg_sq,block,penalty_value]
      have hterm : (negativePart (a (i.val+1)))^2/2+1-gate (a i.val)*eta (a (i.val+1)) ≤
          2*(component q x i.val)^2+1 := by nlinarith [sq_nonneg (component q x i.val)]
      have hh := mul_le_mul_of_nonneg_left hterm (sq_nonneg (q^(i.val+1)))
      dsimp only [weight]; linarith
  have hsum := sum_le_sum (s := univ) (fun i _ ↦ hp i)
  rw [sum_add_distrib,← mul_sum,← EuclideanSpace.real_norm_sq_eq] at hsum
  have hobj : (∑ i : Fin n, weight q i.val*block (a i.val) (a (i.val+1))) = objective q x :=
    Fin.sum_univ_eq_sum_range (fun i ↦ weight q i * block (a i) (a (i+1))) n
  rw [hobj,Fin.sum_univ_eq_sum_range (fun i ↦ if j ≤ i then weight q i else 0)] at hsum
  have hq2 : 0 ≤ 1-q^2 := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h1.le)]
  have ht := tail_sum q hj
  have tail : (1-q^2)*(∑ i ∈ Finset.range n, if j ≤ i then weight q i else 0) ≤ 9*‖g‖^2 := by
    rw [ht]
    rcases eq_or_lt_of_le hj with he|hl
    · rw [he,sub_self]; positivity
    · let i : Fin n := ⟨j,hl⟩
      have hz := unfinished_slope (hlast hl)
      have hc := own_le_component q x j
      change negativePart (a (j+1)) + gate (a j)*etaSlope (a (j+1)) ≤ _ at hc
      rw [gate_plateau (hprev j le_rfl),one_mul] at hc
      have hs : (1/3 : ℝ)^2 ≤ (component q x j)^2 := by
        apply (sq_le_sq₀ (by norm_num) (by dsimp [a] at hc; linarith)).mpr; exact hz.trans hc
      have hscale := mul_le_mul_of_nonneg_left hs (sq_nonneg (q^(j+1)))
      have hsingle : (g i)^2 ≤ ‖g‖^2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact single_le_sum (f := fun i ↦ (g i)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
      change ((∇ (objective q) x) i)^2 ≤ _ at hsingle
      rw [objective_gradient hq,mul_pow,neg_sq] at hsingle
      change (q^(j+1))^2*(component q x j)^2 ≤ ‖g‖^2 at hsingle
      dsimp only [weight]
      linarith [sq_nonneg (q^(n+1))]
  change _ ≤ 12*‖g‖^2
  have h := mul_le_mul_of_nonneg_left hsum hq2
  nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg ‖g‖), sq_nonneg ‖g‖]

end GaussNewton.Lower.Geometric
