import LongTails.Proofs.SeparableLogisticPlanePath
import LongTails.Proofs.SeparableLogisticOscillation

open LongTails.Proofs.SeparableLogisticPlanePath
open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticComparator
open LongTails.Proofs.SeparableLogisticOscillation

namespace LongTails.Proofs.SeparableLogisticPlaneHorizon

noncomputable def value (γ a b m α : ℝ) (s : ℝ × ℝ) :=
  m*term (s.1*γ+s.2*a)+m*term (s.1*γ-s.2*b)+α*term (s.1*γ)

lemma balanced_value {γ a m α η : ℝ} (hγ : 0 ≤ γ) (hm : 0 ≤ m) (hα : 0 ≤ α)
    (ht : 2*m+α=1) (hη : 0 ≤ η) (t : ℕ) :
    Real.log 2-t*η*γ^2/2 ≤ value γ a a m α (orbit γ a a m α η t) := by
  let s := orbit γ a a m α η t
  have tan (x : ℝ) : Real.log 2-x/2 ≤ term x := by
    have h := softplus_tangent 0 x
    norm_num [term,Real.sigmoid] at h ⊢
    linarith
  have hx := (axis_bounds (a := a) (b := a) hγ hm hα ht hη t).2
  change s.1 ≤ _ at hx
  unfold value
  change _ ≤ m*term (s.1*γ+s.2*a)+m*term (s.1*γ-s.2*a)+α*term (s.1*γ)
  calc
    _ ≤ Real.log 2-s.1*γ/2 := by nlinarith [mul_le_mul_of_nonneg_right hx hγ]
    _ = m*(Real.log 2-(s.1*γ+s.2*a)/2)+m*(Real.log 2-(s.1*γ-s.2*a)/2)
        +α*(Real.log 2-s.1*γ/2) := by linear_combination (s.1*γ/2-Real.log 2)*ht
    _ ≤ _ := by gcongr <;> apply tan

lemma unbalanced_value {γ b m α η : ℝ} (hγ : 0 < γ) (hb : 0 < b) (hm : 1/3 ≤ m)
    (hα : 0 ≤ α) (ht : 2*m+α=1) (hη : 0 < η) (hk : 8192 ≤ η*m*b^2)
    (t : ℕ) (hwindow : 96*t*γ^2 ≤ m*b^2) :
    Real.log 2 ≤ value γ (2*b) b m α (orbit γ (2*b) b m α η t) := by
  have hm' : 0 < m := by linarith
  let s := orbit γ (2*b) b m α η
  let k := η*m*b^2
  let H := fun t : ℕ => (s (t+1)).1*γ/k
  let y := fun t : ℕ => (s (t+1)).2/(η*m*b)
  have hk' : 0 < k := by dsimp [k]; positivity
  have hH (j : ℕ) (hj : j+1 ≤ 3*t) : |H j| ≤ 1/32 := by
    obtain ⟨hl,hu⟩ := axis_bounds (a := 2*b) (b := b) hγ.le hm'.le hα ht hη.le (j+1)
    change 0 ≤ (s (j+1)).1 at hl
    change (s (j+1)).1 ≤ _ at hu
    dsimp only [H]
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hk']
    have hj' : ((j+1 : ℕ) : ℝ) ≤ 3*t := by exact_mod_cast hj
    have hu' := (mul_le_mul_of_nonneg_right hu hγ.le).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hj' (show 0 ≤ η*γ^2 by positivity)] :
        ((j+1 : ℕ) : ℝ)*(η*γ)*γ ≤ 3*t*η*γ^2)
    dsimp only [k]
    nlinarith [mul_le_mul_of_nonneg_left hwindow hη.le]
  have hrec (j : ℕ) : y (j+1) = next k (H j) (y j) := by
    have hplus : k*(H j+2*y j)=(s (j+1)).1*γ+(s (j+1)).2*(2*b) := by
      dsimp only [k,H,y]; field_simp
    have hminus : k*(H j-y j)=(s (j+1)).1*γ-(s (j+1)).2*b := by
      dsimp only [k,H,y]; field_simp
    unfold next
    rw [hplus,hminus]
    change (orbit γ (2*b) b m α η ((j+1)+1)).2/(η*m*b) = _
    rw [orbit_succ]
    dsimp only [move]
    change ((s (j+1)).2+_)/(η*m*b)=_
    dsimp only [y,s]; field_simp; ring
  have hy : y 0=1/2 := by
    simp [y,s,orbit,move,Real.sigmoid]; field_simp; ring
  cases t with
  | zero =>
    norm_num [value,orbit,term]
    nlinarith [congrArg (fun z : ℝ => z*Real.log 2) ht]
  | succ j =>
    have h (u : ℕ) (hu : u < 3*(j+1)) := hH u (by omega : u+1 ≤ 3*(j+1))
    have hmag := trace hk H y (j+1) hy h (fun t _ => hrec t) j (by omega)
    have hh := abs_le.mp (h j (by omega))
    have hsign : (s (j+1)).1*γ+(s (j+1)).2*(2*b) ≤ -k/8 ∨
        (s (j+1)).1*γ-(s (j+1)).2*b ≤ -k/8 := by
      have he : k*H j=(s (j+1)).1*γ := by dsimp only [H]; field_simp
      have he' : k*y j=(s (j+1)).2*b := by dsimp only [k,y]; field_simp
      rcases le_abs.mp hmag with hpos | hneg
      · right; nlinarith [mul_le_mul_of_nonneg_left hpos hk'.le,mul_le_mul_of_nonneg_left hh.2 hk'.le]
      · left; nlinarith [mul_le_mul_of_nonneg_left hneg hk'.le,mul_le_mul_of_nonneg_left hh.2 hk'.le]
    have hterm (x : ℝ) : -x ≤ term x := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      linarith
    have hcost : Real.log 2 ≤ m*(k/8) := by
      have hz := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      have hbig : 8192 ≤ k := hk
      nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ k/8 by positivity)]
    let x := (s (j+1)).1*γ
    let v := (s (j+1)).2*b
    change Real.log 2 ≤ m*term (x+_)+m*term (x-v)+α*term x
    have hx : (s (j+1)).2*(2*b)=2*v := by dsimp only [v]; ring
    rw [hx]
    have hsign' : x+2*v ≤ -k/8 ∨ x-v ≤ -k/8 := by rw [← hx]; exact hsign
    have hC := mul_nonneg hα (term_pos x).le
    rcases hsign' with h₁ | h₂
    · have hz := hterm (x+2*v)
      linarith [mul_le_mul_of_nonneg_left (show k/8 ≤ term (x+2*v) by linarith) hm'.le,
        mul_nonneg hm'.le (term_pos (x-v)).le]
    · have hz := hterm (x-v)
      linarith [mul_le_mul_of_nonneg_left (show k/8 ≤ term (x-v) by linarith) hm'.le,
        mul_nonneg hm'.le (term_pos (x+2*v)).le]

end LongTails.Proofs.SeparableLogisticPlaneHorizon
