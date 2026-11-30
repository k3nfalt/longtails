import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace LongTails.Proofs.FrozenAxialShooting

def iterate (g : ℝ → ℝ) (x h : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => iterate g x h k + h * g (iterate g x h k)

lemma continuous_iterate {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) (k : ℕ) :
    Continuous (fun h => iterate g x h k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ih.add (continuous_id.mul (hg.comp ih))

lemma iterate_zero (g : ℝ → ℝ) (x : ℝ) (k : ℕ) : iterate g x 0 k = x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate, ih]

lemma scaled_succ {g : ℝ → ℝ} {x : ℝ} (k : ℕ) :
    ∀ᶠ h : ℝ in atTop, iterate g x h (k+1) / h =
      iterate g x h k / h + g (iterate g x h k) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  simp [iterate, add_div, hh.ne']

lemma shooting_limit {g : ℝ → ℝ} {x B : ℝ}
    (hg : Tendsto g atTop (𝓝 (-B))) (k : ℕ)
    (hprefix : ∀ j < k, 0 < g x - j * B) :
    Tendsto (fun h => iterate g x h (k+1) / h) atTop (𝓝 (g x - k * B)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have hz : Tendsto (fun h : ℝ => x / h) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero : Tendsto (fun h : ℝ => h⁻¹) atTop (𝓝 0))
    simpa only [zero_add] using (hz.add_const (g x)).congr'
      ((scaled_succ (g := g) (x := x) 0).mono fun _ he => he.symm)
  | succ k ih =>
    have ht := ih (fun j hj => hprefix j (Nat.lt_succ_of_lt hj))
    have hpos := hprefix k (Nat.lt_succ_self k)
    have hlarge : Tendsto (fun h => iterate g x h (k+1)) atTop atTop := by
      apply (Filter.Tendsto.pos_mul_atTop hpos ht tendsto_id).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      simp [hh.ne']
    have hs := ht.add (hg.comp hlarge)
    rw [show g x - (k : ℝ)*B + -B = g x - (↑(k+1 : ℕ) : ℝ)*B by push_cast; ring] at hs
    exact hs.congr' ((scaled_succ (g := g) (x := x) (k+1)).mono fun _ he => he.symm)


lemma shoot_left {g : ℝ → ℝ} {x B y : ℝ} (hcont : Continuous g)
    (hg : Tendsto g atTop (𝓝 (-B))) (k : ℕ)
    (hprefix : ∀ j < k, 0 < g x - j * B) (hturn : g x - k * B < 0) (hy : y < x) :
    ∃ h > 0, iterate g x h (k+1) = y := by
  have ht := shooting_limit hg k hprefix
  have hlarge : Tendsto (fun h => iterate g x h (k+1)) atTop atBot := by
    apply (Filter.Tendsto.neg_mul_atTop hturn ht tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    simp [hh.ne']
  obtain ⟨H, hH, hY⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlarge.eventually_lt_atBot y)).exists
  have hm : y ∈ Icc (iterate g x H (k+1)) (iterate g x 0 (k+1)) :=
    ⟨hY.le, by simpa [iterate_zero] using hy.le⟩
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc' hH.le
    (continuous_iterate hcont x (k+1)).continuousOn hm
  refine ⟨h, lt_of_le_of_ne hh.1 ?_, he⟩
  rintro rfl
  exact hy.ne (he ▸ (iterate_zero g x (k+1)))

end LongTails.Proofs.FrozenAxialShooting
