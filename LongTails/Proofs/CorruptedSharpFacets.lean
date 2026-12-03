import LongTails.Setups.CorruptedSharpConvex
import LongTails.Proofs.SharpChainLowerBound

open OracleTemplate LongTails.Setups.CorruptedSharpConvex
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CorruptedSharpFacets

noncomputable section

variable {m d : ℕ} (π : Fin m ↪ Fin d)

abbrev Face (m : ℕ) := Option (Option (Fin m))

def axis (i : Fin m) : Space d := EuclideanSpace.single (π i) 1

def column : Space d := ∑ i, axis π i

lemma axis_dot (i : Fin m) (x : Space d) : ⟪axis π i,x⟫ = x (π i) := by
  simp [axis, EuclideanSpace.inner_single_left]

lemma axis_norm (i : Fin m) : ‖axis π i‖ = 1 := by simp [axis]

lemma axis_pair (i j : Fin m) : ⟪axis π i,axis π j⟫ = if i=j then 1 else 0 := by
  rw [axis_dot]
  simp [axis, PiLp.single_apply]

lemma column_dot (x : Space d) : ⟪column π,x⟫ = ∑ i, x (π i) := by
  simp [column, sum_inner, axis_dot]

lemma axis_column (i : Fin m) : ⟪axis π i,column π⟫ = 1 := by
  simp [column, inner_sum, axis_pair]

lemma column_axis (i : Fin m) : ⟪column π,axis π i⟫ = 1 := by
  rw [real_inner_comm, axis_column]

lemma column_sq : ⟪column π,column π⟫ = (m : ℝ) := by
  conv_lhs => lhs; unfold column
  simp [sum_inner, axis_column]

lemma column_norm : ‖column π‖ ≤ m := by
  exact (norm_sum_le _ _).trans (by simp [axis_norm])

def normal (skip : Option (Fin m)) : Face m → Space d
  | none => 0
  | some none => -(m : ℝ)⁻¹ • column π
  | some (some j) => if skip = some j then 0 else axis π j

def offset (D : ℝ) : Face m → ℝ
  | some none => D / m
  | _ => 0

def affine (D : ℝ) (skip : Option (Fin m)) (x : Space d) (a : Face m) : ℝ :=
  offset D a + ⟪normal π skip a,x⟫

def active (D : ℝ) (skip : Option (Fin m)) (x : Space d) : Face m :=
  Classical.choose (Finset.exists_max_image Finset.univ (affine π D skip x) Finset.univ_nonempty)

def value (D : ℝ) (skip : Option (Fin m)) (x : Space d) := affine π D skip x (active π D skip x)

lemma below (D : ℝ) (skip : Option (Fin m)) (x : Space d) (a : Face m) :
    affine π D skip x a ≤ value π D skip x :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (affine π D skip x) Finset.univ_nonempty)).2 a
    (Finset.mem_univ _)

lemma value_nonneg (D : ℝ) (skip : Option (Fin m)) (x : Space d) : 0 ≤ value π D skip x := by
  simpa [affine, normal, offset] using below π D skip x none

lemma sum_below (D : ℝ) (i : Fin m) (x : Space d) :
    D/m - ⟪column π,x⟫/m ≤ value π D (some i) x := by
  simpa [affine, offset, normal, real_inner_smul_left, div_eq_inv_mul, sub_eq_add_neg] using
    below π D (some i) x (some none)

lemma coord_below (D : ℝ) {i j : Fin m} (hj : i ≠ j) (x : Space d) :
    ⟪axis π j,x⟫ ≤ value π D (some i) x := by
  simpa [affine, offset, normal, hj] using below π D (some i) x (some (some j))

lemma normal_le (hm : 0 < m) (skip : Option (Fin m)) (a : Face m) : ‖normal π skip a‖ ≤ 1 := by
  rcases a with _ | (_ | j)
  · simp [normal]
  · have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    simp only [normal, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hm'.le)]
    exact (inv_mul_le_one₀ hm').mpr (column_norm π)
  · by_cases h : skip = some j <;> simp [normal,h,axis_norm]

lemma support_active (D : ℝ) (skip : Option (Fin m)) (x : Space d) (a : Face m)
    (h : value π D skip x = affine π D skip x a) (y : Space d) :
    value π D skip x + ⟪normal π skip a,y-x⟫ ≤ value π D skip y := by
  rw [h, inner_sub_right]
  have hb := below π D skip y a
  dsimp only [affine] at hb ⊢
  linarith

lemma regular (hm : 0 < m) (D : ℝ) (skip : Option (Fin m)) :
    ConvexOn ℝ Set.univ (value π D skip) ∧ ∀ x y,
      |value π D skip x-value π D skip y| ≤ ‖x-y‖ := by
  let g := fun x => normal π skip (active π D skip x)
  have hh (x y) : value π D skip x + ⟪g x,y-x⟫ ≤ value π D skip y :=
    support_active π D skip x _ rfl y
  refine ⟨SharpChainLowerBound.convexOn_of_subgradient _ g hh, ?_⟩
  have one (x y : Space d) : value π D skip x-value π D skip y ≤ ‖x-y‖ := by
    have h := hh x y
    rw [← neg_sub x y, inner_neg_right] at h
    have h' := (real_inner_le_norm (g x) (x-y)).trans
      (mul_le_mul_of_nonneg_right (normal_le π hm skip _) (norm_nonneg _))
    linarith
  intro x y
  rw [abs_le]
  exact ⟨by linarith [one y x, norm_sub_rev y x], one x y⟩

lemma masked_at (D : ℝ) (i : Fin m) (x : Space d) (a : Face m)
    (ha : a ≠ some (some i)) : affine π D (some i) x a = affine π D none x a ∧
    normal π (some i) a = normal π none a := by
  rcases a with _ | (_ | j)
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · have hij : i ≠ j := by rintro rfl; exact ha rfl
    simp [affine,normal,hij]

lemma safe_reply (D : ℝ) (i : Fin m) (x : Space d) (ha : active π D none x ≠ some (some i)) :
    Supports (value π D (some i)) x (normal π none (active π D none x)) := by
  let a := active π D none x
  have he := masked_at π D i x a ha
  have hle : value π D (some i) x ≤ value π D none x := by
    let j := active π D (some i) x
    change affine π D (some i) x j ≤ _
    by_cases hj : j = some (some i)
    · rw [hj]; simpa [affine,normal,offset] using value_nonneg π D none x
    · rw [(masked_at π D i x j hj).1]; exact below π D none x j
  have hact : value π D (some i) x = affine π D (some i) x a :=
    le_antisymm (he.1.symm ▸ hle) (below π D (some i) x a)
  intro y
  rw [← he.2]
  exact support_active π D _ x a hact y

lemma zero_of (D : ℝ) (i : Fin m) (x : Space d) (hs : D ≤ ⟪column π,x⟫)
    (hx : ∀ j, i ≠ j → ⟪axis π j,x⟫ ≤ 0) : value π D (some i) x = 0 := by
  apply le_antisymm _ (value_nonneg π D _ x)
  unfold value
  rcases active π D (some i) x with _ | (_ | j)
  · simp [affine,offset,normal]
  · have h := div_le_div_of_nonneg_right hs (Nat.cast_nonneg m)
    simpa [affine,offset,normal,real_inner_smul_left,div_eq_inv_mul] using sub_nonpos.mpr h
  · by_cases h : i=j
    · simp [affine,normal,offset,h]
    · simpa [affine,normal,offset,h] using hx j h

lemma target_zero (D : ℝ) (i : Fin m) :
    value π D (some i) (D • axis π i) = 0 := by
  apply zero_of π D i _
  · simp [real_inner_smul_right,column_axis]
  · intro j h
    simp [real_inner_smul_right,axis_pair,Ne.symm h]

def repair (x : Space d) (i : Fin m) (t : ℝ) :=
  x - t • column π + (2*(m:ℝ)*t) • axis π i

lemma repair_zero (D : ℝ) (i : Fin m) (hm : 0 < m) (x : Space d) :
    value π D (some i) (repair π x i (value π D (some i) x)) = 0 := by
  let t := value π D (some i) x
  have hh := sum_below π D i x
  rw [← sub_div, div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<m)] at hh
  apply zero_of π D i _
  · simp only [repair,inner_add_right,inner_sub_right,real_inner_smul_right, column_axis,column_sq]
    linarith
  · intro j h
    have hj := coord_below π D h x
    simp [repair,inner_add_right,inner_sub_right,real_inner_smul_right,axis_column,axis_pair,Ne.symm h,hj]

lemma repair_distance (x : Space d) (i : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    ‖x-repair π x i t‖ ≤ 3*(m:ℝ)*t := by
  rw [show x-repair π x i t = t • column π - (2*(m:ℝ)*t) • axis π i by unfold repair; abel]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
    abs_of_nonneg (by positivity),axis_norm]
  nlinarith only [mul_le_mul_of_nonneg_left (column_norm π) ht]

lemma two_values (hm : 0 < m) (D : ℝ) {i j : Fin m} (hij : i ≠ j) (x : Space d) :
    D ≤ 2*(m:ℝ)*max (value π D (some i) x) (value π D (some j) x) := by
  let t := max (value π D (some i) x) (value π D (some j) x)
  have hb (l : Fin m) : x (π l) ≤ t := by
    rw [← axis_dot]
    by_cases h : i=l
    · subst l; exact (coord_below π D (Ne.symm hij) x).trans (le_max_right _ _)
    · exact (coord_below π D h x).trans (le_max_left _ _)
  have ht := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hb l)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  rw [← column_dot] at ht
  have hs := (sum_below π D i x).trans (le_max_left _ (value π D (some j) x))
  rw [← sub_div, div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<m)] at hs
  change _ ≤ t * _ at hs
  change _ ≤ 2*(m:ℝ)*t
  linarith only [hs,ht]

end

end LongTails.Proofs.CorruptedSharpFacets
