import LongTails.Proofs.GaussNewton.LowerSpan
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace GaussNewton.SmoothLower
open Finset Real Set
open scoped InnerProductSpace
noncomputable section

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def coord {n : ℕ} (m j : ℕ) : V n →L[ℝ] ℝ :=
  if h : j < min m n then EuclideanSpace.proj ⟨j,(lt_min_iff.mp h).2⟩ else 0

private def prev {n : ℕ} (m j : ℕ) : V n →L[ℝ] ℝ :=
  match j with
  | 0 => 0
  | i+1 => coord m i

private def edge {n : ℕ} (m : ℕ) : V n →L[ℝ] V (m+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ prev m i x-coord m i x
      map_add' := by intro x y; ext i; simp [map_add,PiLp.add_apply]; ring
      map_smul' := by intro a x; ext i; simp [map_smul,PiLp.smul_apply,mul_sub] }

private lemma edge_apply {n m : ℕ} (x : V n) (i : Fin (m+1)) :
    edge m x i = prev m i x-coord m i x := rfl

private lemma coord_sq_sum {m n : ℕ} (x : V n) (hm : m ≤ n) :
    (∑ j ∈ range m, (coord m j x)^2) ≤ ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h : (∑ j ∈ range m, (coord m j x)^2) ≤ ∑ j ∈ range n, (coord n j x)^2 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun j _ _ ↦ sq_nonneg _))
    apply le_of_eq
    apply sum_congr rfl
    intro j hj
    simp [coord,mem_range.mp hj,(mem_range.mp hj).trans_le hm]
  refine h.trans_eq ?_
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp [coord,j.isLt,Real.norm_eq_abs]

private lemma edge_norm {m n : ℕ} (hm : m ≤ n) : ‖(edge m : V n →L[ℝ] V (m+1))‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp only [edge_apply,Real.norm_eq_abs,sq_abs]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (prev m j x-coord m j x)^2)]
  have hh : ∑ j ∈ range (m+1), (prev m j x-coord m j x)^2 ≤
      ∑ j ∈ range (m+1), (2*(prev m j x)^2+2*(coord m j x)^2) := by
    exact sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (prev m j x+coord m j x)]
  apply hh.trans
  rw [sum_add_distrib, ←mul_sum, ←mul_sum, sum_range_succ' (fun j ↦ (prev m j x)^2),
    sum_range_succ (fun j ↦ (coord m j x)^2)]
  simp only [prev, zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, coord, min_eq_left hm, lt_self_iff_false, dite_false]
  have hc := coord_sq_sum x hm
  simpa only [coord,min_eq_left hm] using (show
    2*(∑ j ∈ range m, (coord m j x)^2)+2*(∑ j ∈ range m, (coord m j x)^2) ≤
      (2*‖x‖)^2 by linarith)

private def start (m : ℕ) : V (m+1) := PiLp.single 2 0 1

private def residual {n : ℕ} (m : ℕ) (x : V n) := edge m x+start m

private def objective {n : ℕ} (m : ℕ) (L : ℝ) (x : V n) := L/8*‖residual m x‖^2

private def gradient {n : ℕ} (m : ℕ) (L : ℝ) (x : V n) : V n :=
  (L/4) • (edge m).adjoint (residual m x)

private def height {n : ℕ} (m : ℕ) (x : V n) : ℕ → ℝ
  | 0 => 1
  | j+1 => coord m j x

private theorem residual_at {n m : ℕ} (x : V n) (i : Fin (m+1)) :
    residual m x i = height m x i - height m x (i.val+1) := by
  simp only [residual,PiLp.add_apply,edge_apply,height,start,PiLp.single_apply]
  rcases i with ⟨i,hi⟩
  cases i <;> simp [prev]
  ring

private theorem effective_lower {n m j : ℕ} (x : V n) (hj : j ≤ m)
    (terminal : height m x (j+1) = 0) : 1/((j:ℝ)+1) ≤ ‖residual m x‖^2 := by
  let D := fun i ↦ height m x i-height m x (i+1)
  have htel (k : ℕ) : ∑ i ∈ range k, D i = 1-height m x k := by
    induction k with
    | zero => simp [height]
    | succ k ih => rw [sum_range_succ,ih]; dsimp [D]; ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := range (j+1)) (f := D)
  rw [htel, terminal,sub_zero, one_pow,card_range,Nat.cast_add,Nat.cast_one] at hcs
  rw [EuclideanSpace.norm_sq_eq]
  simp only [residual_at,Real.norm_eq_abs,sq_abs]
  change _ ≤ ∑ i : Fin (m+1), (D i.val)^2
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (D i)^2)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hj))
    (fun i _ _ ↦ sq_nonneg (D i)))
  apply (div_le_iff₀ (by positivity)).2
  linarith only [hcs]

private def minimizer (n m : ℕ) : V n := WithLp.toLp 2 fun i ↦
  if i.val < m then 1-((i.val:ℝ)+1)/(m+1) else 0

private theorem height_min {n m : ℕ} (hm : m ≤ n) (j : ℕ) (hj : j ≤ m+1) :
    height m (minimizer n m) j = 1-(j:ℝ)/(m+1) := by
  cases j with
  | zero => simp [height]
  | succ j =>
    change coord m j (minimizer n m) = _
    by_cases h : j < m
    · rw [coord,dite_eq_left (lt_min h (h.trans_le hm))]
      change (if j < m then _ else 0) = _
      rw [ite_eq_left h,Nat.cast_add,Nat.cast_one]
    · have he : j = m := by omega
      subst j
      simp [coord,min_eq_left hm,Nat.cast_add,Nat.cast_one,show (m:ℝ)+1 ≠ 0 by positivity]

private theorem optimal_value {n m : ℕ} (hm : m ≤ n) :
    ‖residual m (minimizer n m)‖^2 = 1/((m:ℝ)+1) := by
  have hden : 0 < (m:ℝ)+1 := by positivity
  rw [EuclideanSpace.norm_sq_eq]
  have hterm (i : Fin (m+1)) : residual m (minimizer n m) i = 1/((m:ℝ)+1) := by
    rw [residual_at,height_min hm _ i.isLt.le,height_min hm _ (by omega)]
    push_cast
    ring
  simp [hterm, Real.norm_eq_abs]
  field_simp

private theorem norm_min {n m : ℕ} (hm : m ≤ n) : ‖minimizer n m‖^2 ≤ ((m:ℝ)+1)/3 := by
  rw [EuclideanSpace.norm_sq_eq]
  let T (i : ℕ) := if i < m then (1-((i:ℝ)+1)/(m+1))^2 else 0
  have e (i : Fin n) : ‖minimizer n m i‖^2 = T i := by
    by_cases h : i.val < m <;> simp [minimizer,T,h,Real.norm_eq_abs]
  simp_rw [e, Fin.sum_univ_eq_sum_range]
  rw [←sum_subset (s₁ := range m) (s₂ := range n) (f := T) (range_mono hm) (fun i _ hi ↦
    by simp only [T,ite_eq_right (mem_range.mpr.mt hi)])]
  have hsum (p : ℕ) : 6*(∑ i ∈ range p, ((i:ℝ)+1)^2) = (p:ℝ)*((p:ℝ)+1)*(2*p+1) := by
    induction p with
    | zero => simp
    | succ p ih => rw [sum_range_succ]; push_cast; linarith only [ih]
  have hh : ∑ i ∈ range m, T i = (∑ i ∈ range m, ((i:ℝ)+1)^2)/((m:ℝ)+1)^2 := by
    rw [sum_div, ←sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have him : i < m := mem_range.mp hi
    dsimp [T]
    rw [ite_eq_left (by omega : m-1-i < m)]
    push_cast [show i ≤ m-1 by omega,show 1 ≤ m by omega]
    field_simp
    ring
  rw [hh]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hsum m, Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m:ℝ)]

private theorem coord_tail {n m j k : ℕ} {x : V n} (hx : x ∈ Lower.coords n k)
    (hj : k ≤ j) : coord m j x = 0 := by
  unfold coord
  split
  next h => exact hx ⟨j,(lt_min_iff.mp h).2⟩ hj
  next => rfl

private theorem coord_single {n m j : ℕ} (i : Fin n) (hj : j ≠ i.val) :
    coord m j (PiLp.single 2 i (1:ℝ)) = 0 := by
  unfold coord
  split
  next h =>
    change (PiLp.single 2 i (1:ℝ) : V n).ofLp ⟨j,(lt_min_iff.mp h).2⟩ = 0
    rw [PiLp.single_apply,ite_eq_right (fun he ↦ hj (congrArg Fin.val he))]
  next => rfl

private theorem grad_tail {n m k : ℕ} {x : V n} (hx : x ∈ Lower.coords n k) (L : ℝ) :
    gradient m L x ∈ Lower.coords n (k+1) := by
  intro i hi
  let e : V n := PiLp.single 2 i 1
  have h : ⟪edge m e,residual m x⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    apply sum_eq_zero
    intro j _
    rw [Real.inner_apply]
    by_cases hj : k < j.val
    · have hres : residual m x j = 0 := by
        rw [residual_at]
        obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val ≠ 0)
        rw [hl]
        simp only [height,coord_tail hx (by omega : k ≤ l),coord_tail hx (by omega : k ≤ l+1),
          sub_self]
      simp [hres]
    · have hedge : edge m e j = 0 := by
        rw [edge_apply,coord_single i (by omega : j.val ≠ i.val)]
        cases hjv : j.val with
        | zero => simp [prev]
        | succ j => simp [prev,e,coord_single i (by omega : j ≠ i.val)]
      simp [hedge]
  rw [←ContinuousLinearMap.adjoint_inner_right] at h
  have hh : ((edge m : V n →L[ℝ] V (m+1)).adjoint (residual m x)) i = 0 := by
    simpa [e,EuclideanSpace.inner_single_left] using h
  simp [gradient,PiLp.smul_apply,hh]

private theorem objective_derivative {n m : ℕ} (L : ℝ) (x : V n) :
    HasFDerivAt (objective m L) (innerSL ℝ (gradient m L x)) x := by
  have h := (((edge m : V n →L[ℝ] V (m+1)).hasFDerivAt (x := x)).add_const
    (start m)).norm_sq.const_mul (L/8)
  convert! h using 1
  ext v
  simp [gradient,residual,ContinuousLinearMap.adjoint_inner_left]
  ring

private theorem grad_lipschitz {n m : ℕ} {L : ℝ} (hm : m ≤ n) (hL : 0 ≤ L) (x y : V n) :
    ‖gradient m L x-gradient m L y‖ ≤ L*‖x-y‖ := by
  have hn := edge_norm hm
  let A := (edge m : V n →L[ℝ] V (m+1))
  have hA : ‖A‖ ≤ 2 := hn
  have hA' : ‖A.adjoint‖ ≤ 2 := by simpa using hA
  change ‖(L/4) • A.adjoint (A x+start m) - (L/4) • A.adjoint (A y+start m)‖ ≤ _
  rw [←smul_sub,←map_sub,add_sub_add_right_eq_sub,←map_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  have h := (A.adjoint.le_opNorm (A (x-y))).trans (mul_le_mul_of_nonneg_right hA' (norm_nonneg _))
  have h' := (A.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  nlinarith only [mul_le_mul_of_nonneg_left h hL, mul_le_mul_of_nonneg_left h' hL]

private theorem objective_convex {n m : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    ConvexOn ℝ Set.univ (objective (n := n) m L) := by
  have hnorm := (convexOn_univ_norm (E := V (m+1))).pow (fun x _ ↦ norm_nonneg x) 2
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h := hnorm.2 (mem_univ (residual m x)) (mem_univ (residual m y)) ha hb hab
  have he : residual m (a • x+b • y) = a • residual m x+b • residual m y := by
    simp only [residual,map_add,map_smul,smul_add]
    obtain rfl : b=1-a := by linarith
    module
  unfold objective
  rw [he]
  simp only [smul_eq_mul, Pi.pow_apply] at h ⊢
  nlinarith only [mul_le_mul_of_nonneg_left h hL]

theorem smooth_lower_bound {k n : ℕ} (hn : 2*k+1 ≤ n) {L : ℝ} (hL : 0 < L) :
    ∃ (F : V n → ℝ) (g : V n → V n) (z : V n), ConvexOn ℝ univ F ∧
      (∀ x, HasFDerivAt F (innerSL ℝ (g x)) x) ∧ (∀ x y, ‖g x-g y‖ ≤ L*‖x-y‖) ∧
      0 < ‖z‖ ∧ (∀ y, F z ≤ F y) ∧
      ∀ x : ℕ → V n, (∀ i, x i ∈ Lower.seen (fun j (u : ℝ) ↦ u • g (x j)) i) →
      ∀ v ∈ Lower.seen (fun j (u : ℝ) ↦ u • g (x j)) k,
        3*L*‖z‖^2/(32*((k:ℝ)+1)^2) ≤ F v-F z := by
  let m := 2*k+1
  let z := minimizer n m
  have hm : m ≤ n := hn
  have hz : ‖residual m z‖^2 = 1/((m:ℝ)+1) := optimal_value hm
  refine ⟨objective m L,gradient m L,z,objective_convex hL.le,objective_derivative L,
    grad_lipschitz hm hL.le,?_,?_,?_⟩
  · apply norm_pos_iff.mpr
    have hn0 : 0 < n := by omega
    let i : Fin n := ⟨0, hn0⟩
    intro heq
    have hi := congrArg (fun w : V n ↦ w i) heq
    have hm0 : 0 < m := by dsimp [m]; omega
    simp [z,minimizer,i,hm0] at hi
    have hp : 0 < (m:ℝ) := by exact_mod_cast hm0
    field_simp at hi
    linarith
  · intro y
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ L/8 by positivity)
    rw [hz]
    exact effective_lower y le_rfl (by simp [height,coord, min_eq_left hm])
  · intro x hx v hv
    have hspan := Lower.one_coordinate (Lower.coords n) (Lower.coords_mono n) x
      (fun j (u : ℝ) ↦ u • gradient m L (x j)) hx
      (fun j hj u ↦ (Lower.coords n (j+1)).smul_mem u (grad_tail hj L)) k
    have hb := effective_lower v (show k ≤ m by dsimp [m]; omega) (by
      exact coord_tail (hspan hv) le_rfl)
    have hr := norm_min hm
    change ‖z‖^2 ≤ ((m:ℝ)+1)/3 at hr
    unfold objective
    rw [hz]
    have hmk : (m:ℝ)+1 = 2*((k:ℝ)+1) := by dsimp [m]; push_cast; ring
    rw [hmk] at hr ⊢
    have hu : 1/((k:ℝ)+1) - 1/(2*((k:ℝ)+1)) = 1/(2*((k:ℝ)+1)) := by field_simp; norm_num
    apply le_trans _ (show L/8*(1/((k:ℝ)+1)-1/(2*((k:ℝ)+1))) ≤ _ by
      nlinarith only [mul_le_mul_of_nonneg_left hb hL.le])
    rw [hu]
    field_simp
    nlinarith only [hr]

end
end GaussNewton.SmoothLower
