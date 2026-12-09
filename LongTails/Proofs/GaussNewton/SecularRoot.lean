import LongTails.Proofs.GaussNewton.Secular
import Mathlib.Topology.Order.IntermediateValue

namespace GaussNewtonJMLR.Secular
open Set
noncomputable section
variable {ι : Type*} [Fintype ι] {a d : ι → ℝ}

def total (a : ι → ℝ) := ∑ i, a i ^ 2
def perp (a d : ι → ℝ) := ∑ i, if d i = 0 then a i ^ 2 else 0

theorem residual_bracket (hd : ∀ i, 0 ≤ d i) {t : ℝ} (ht : 0 < t) :
    perp a d ≤ t^2 * moment a d 2 t ∧ t^2 * moment a d 2 t ≤ total a := by
  simp only [perp, moment, total, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    by_cases h : d i = 0
    · simp only [h, ite_true, zero_add]; field_simp; rfl
    · simp only [ite_eq_right h]
      positivity
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos (add_pos_of_nonneg_of_pos (hd i) ht))]
    nlinarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le (le_add_of_nonneg_left (hd i)) 2) (sq_nonneg (a i))]

theorem perp_le_total : perp a d ≤ total a :=
  Finset.sum_le_sum fun i _ ↦ by split_ifs <;> first | exact le_rfl | positivity

theorem perp_nonneg : 0 ≤ perp a d :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity

theorem total_pos (ha : ∃ i, a i ≠ 0) : 0 < total a := by
  obtain ⟨i, hi⟩ := ha
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

theorem moment_continuous {x : ℝ} (hx : ∀ i, a i ≠ 0 → d i + x ≠ 0) :
    ContinuousAt (moment a d 2) x := by
  have term (i : ι) : ContinuousAt (fun y ↦ a i ^ 2 / (d i + y)^2) x := by
    by_cases hi : a i = 0
    · simp [hi, continuousAt_const]
    · exact continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2)
        (pow_ne_zero 2 (hx i hi))
  classical
  have aux (s : Finset ι) : ContinuousAt (fun y ↦ ∑ i ∈ s, a i ^ 2 / (d i + y)^2) x := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x)
    | insert i s hi ih => simpa only [Finset.sum_insert hi, Pi.add_def] using (term i).add ih
  exact aux Finset.univ

theorem positive_root (hd : ∀ i, 0 ≤ d i) (ha : ∃ i, a i ≠ 0) {β : ℝ} (hβ : 0 < β)
    (damped : 0 < perp a d ∨ 1 < β ^ 2 * moment a d 2 0) :
    ∃! t, 0 < t ∧ theta a d t = β := by
  let lo := β * Real.sqrt (perp a d)
  let hi := β * Real.sqrt (total a)
  let g := fun t ↦ β ^ 2 * moment a d 2 t
  have hp := perp_nonneg (a := a) (d := d)
  have hf := total_pos ha
  have lnon : 0 ≤ lo := mul_nonneg hβ.le (Real.sqrt_nonneg _)
  have hpos : 0 < hi := mul_pos hβ (Real.sqrt_pos.mpr hf)
  have lh : lo ≤ hi := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt perp_le_total) hβ.le
  have lsq : lo ^ 2 = β^2 * perp a d := by simp [lo, mul_pow, Real.sq_sqrt hp]
  have hsq : hi ^ 2 = β^2 * total a := by simp [hi, mul_pow, Real.sq_sqrt hf.le]
  have gin : ContinuousOn g (Icc lo hi) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_const.mul
    apply moment_continuous
    intro i hai
    by_cases h : 0 < x
    · exact (add_pos_of_nonneg_of_pos (hd i) h).ne'
    · have hx0 : x = 0 := le_antisymm (le_of_not_gt h) (lnon.trans hx.1)
      have hl0 : lo = 0 := le_antisymm (hx.1.trans_eq hx0) lnon
      have hp0 : perp a d = 0 := by rw [hl0, zero_pow (by decide), zero_eq_mul] at lsq; exact lsq.resolve_left (pow_ne_zero 2 hβ.ne')
      rw [hx0, add_zero]
      intro hdi
      have hterm : (if d i = 0 then a i ^ 2 else 0) ≤ perp a d :=
        Finset.single_le_sum (f := fun j ↦ if d j = 0 then a j ^ 2 else 0)
          (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)
      simp only [hdi, ite_true, hp0] at hterm
      exact (sq_pos_of_ne_zero hai).not_ge hterm
  have ghi : g hi ≤ 1 := by
    have ht := (residual_bracket hd (a := a) hpos).2
    rw [hsq] at ht
    apply (mul_le_mul_iff_left₀ hf).mp
    dsimp [g]
    nlinarith only [ht]
  have glo : 1 ≤ g lo := by
    by_cases hl : 0 < perp a d
    · have ht := (residual_bracket hd (a := a) (mul_pos hβ (Real.sqrt_pos.mpr hl))).1
      change perp a d ≤ lo ^ 2 * moment a d 2 lo at ht
      rw [lsq] at ht
      apply (mul_le_mul_iff_left₀ hl).mp
      dsimp [g]
      nlinarith only [ht]
    · have he := le_antisymm (le_of_not_gt hl) hp
      simpa [g, lo, he] using (damped.resolve_left hl).le
  obtain ⟨t, hti, hgt⟩ := intermediate_value_Icc' lh gin ⟨ghi, glo⟩
  have ht : 0 < t := by
    by_contra! hn
    have he : t = 0 := le_antisymm hn (lnon.trans hti.1)
    rcases damped with hp' | hg
    · exact (mul_pos hβ (Real.sqrt_pos.mpr hp')).not_ge (hti.1.trans hn)
    · exact hg.ne' (he ▸ hgt)
  have root : theta a d t = β := by
    have hm := moment_pos (fun i ↦ add_pos_of_nonneg_of_pos (hd i) ht) ha 2
    have hrt := Real.sq_sqrt hm.le
    have hprod : (β * Real.sqrt (moment a d 2 t)) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, hrt, one_pow]; exact hgt
    have he := (sq_eq_sq₀ (mul_nonneg hβ.le (Real.sqrt_nonneg _)) zero_le_one).mp hprod
    unfold theta
    exact inv_eq_of_mul_eq_one_left he
  exact ⟨t, ⟨ht, root⟩, fun y hy ↦ (increasing_concave hd ha).1.injOn hy.1 ht (hy.2.trans root.symm)⟩

end
end GaussNewtonJMLR.Secular
