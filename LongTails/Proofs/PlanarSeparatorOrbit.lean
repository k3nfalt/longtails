import LongTails.Proofs.PlanarSeparatorRows
import LongTails.Proofs.PlanarSeparatorOscillation
import LongTails.Proofs.TunedSeparatorGDUpper

open LongTails.Setups.TunedSeparatorGD
open LongTails.Proofs.PlanarSeparatorRows LongTails.Proofs.PlanarSeparatorOscillation
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PlanarSeparatorOrbit

noncomputable def rawStep {p : Params} (D : Data p) (η : ℝ) (w : Point p) := w - η • gradient D w

noncomputable def move (γ a b m α η : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let P := Real.sigmoid (-(s.1*γ+s.2*a))
  let Q := Real.sigmoid (-(s.1*γ-s.2*b))
  let H := Real.sigmoid (-(s.1*γ))
  (s.1+η*γ*(m*P+m*Q+α*H),s.2+η*m*(a*P-b*Q))

noncomputable def orbit (γ a b m α η : ℝ) (j : ℕ) : ℝ × ℝ :=
  (move γ a b m α η)^[j] (0,0)

lemma orbit_succ (γ a b m α η : ℝ) (j : ℕ) :
    orbit γ a b m α η (j+1) = move γ a b m α η (orbit γ a b m α η j) :=
  Function.iterate_succ_apply' _ _ _

lemma step_plane {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n) (e : Fin 2 ↪ Fin p.d)
    (γ a b η : ℝ) (w : ℝ × ℝ) :
    let h := move γ a b ((k : ℝ)/p.n) ((r : ℝ)/p.n) η w
    rawStep (rows index e γ a b) η (plane e w.1 w.2) = plane e h.1 h.2 := by
  dsimp only
  unfold rawStep gradient rows
  rw [sum_rows index _ _ _ (fun x => Real.sigmoid (-⟪_,x⟫) • x)]
  simp only [inner_plane,mul_neg,← sub_eq_add_neg,mul_zero,add_zero,smul_neg,sub_neg_eq_add,
    ← Nat.cast_smul_eq_nsmul ℝ,plane_smul,plane_add,move]
  congr 1 <;> ring

lemma actual_path {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n) (e : Fin 2 ↪ Fin p.d)
    (γ a b η : ℝ) (j : ℕ) :
    let s := orbit γ a b ((k : ℝ)/p.n) ((r : ℝ)/p.n) η j
    (rawStep (rows index e γ a b) η)^[j] 0 = plane e s.1 s.2 := by
  dsimp only
  induction j with
  | zero => ext i; simp [orbit,plane,PiLp.add_apply,PiLp.single_apply]
  | succ j ih => rw [Function.iterate_succ_apply',ih,orbit_succ]; exact step_plane index e γ a b η _

lemma axis_bounds {γ a b m α η : ℝ} (hγ : 0 ≤ γ) (hm : 0 ≤ m) (hα : 0 ≤ α)
    (ht : 2*m+α=1) (hη : 0 ≤ η) (t : ℕ) :
    0 ≤ (orbit γ a b m α η t).1 ∧ (orbit γ a b m α η t).1 ≤ t*(η*γ) := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    let s := orbit γ a b m α η t
    let q := fun z : ℝ => Real.sigmoid (-z)
    have addBound (x y z : ℝ) : m*q x+m*q y+α*q z ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-x)) hm,
        mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-y)) hm,
        mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-z)) hα,
        show q x = Real.sigmoid (-x) from rfl,show q y = Real.sigmoid (-y) from rfl,
        show q z = Real.sigmoid (-z) from rfl]
    have lower (x y z : ℝ) : 0 ≤ m*q x+m*q y+α*q z :=
      add_nonneg (add_nonneg (mul_nonneg hm (Real.sigmoid_nonneg _)) (mul_nonneg hm (Real.sigmoid_nonneg _)))
        (mul_nonneg hα (Real.sigmoid_nonneg _))
    rw [orbit_succ,Nat.cast_succ]
    change 0 ≤ s.1+η*γ*(m*q _+m*q _+α*q _) ∧ s.1+η*γ*(m*q _+m*q _+α*q _) ≤ _
    constructor
    · exact add_nonneg ih.1 (mul_nonneg (mul_nonneg hη hγ) (lower _ _ _))
    · have hh := mul_le_mul_of_nonneg_left (addBound (s.1*γ+s.2*a) (s.1*γ-s.2*b) (s.1*γ))
        (mul_nonneg hη hγ)
      have hprev : s.1 ≤ t*(η*γ) := ih.2
      linarith

lemma unbalanced_score {γ b m α η : ℝ} (hγ : 0 < γ) (hb : 0 < b) (hm : 1/3 ≤ m)
    (hα : 0 ≤ α) (ht : 2*m+α=1) (hη : 0 < η) (hk : 40 ≤ η*m*b^2)
    (t : ℕ) (hwindow : 96*t*γ^2 ≤ m*b^2) :
    let s := orbit γ (2*b) b m α η t
    s.1*γ+s.2*(2*b) ≤ 0 ∨ s.1*γ-s.2*b ≤ 0 := by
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
    simp [orbit]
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
    rcases hsign with h₁ | h₂
    · left; exact h₁.trans (by linarith)
    · right; exact h₂.trans (by linarith)

end LongTails.Proofs.PlanarSeparatorOrbit
