import LongTails.Proofs.GaussNewton.Newton
import LongTails.Proofs.GaussNewton.SecularRoot

namespace GaussNewtonJMLR.Secular
open Set Filter
open scoped Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {a d : ι → ℝ}

theorem update_moments {x β : ℝ} (hm : 0 < moment a d 2 x) (hs : 0 < moment a d 3 x) :
    update a d β x = x + 2 * moment a d 2 x * (β * Real.sqrt (moment a d 2 x) - 1) /
      (2 * moment a d 3 x) := by
  unfold update theta slope
  have h := Real.sqrt_pos.mpr hm
  field_simp [h.ne', hs.ne']
  nlinarith [Real.sq_sqrt hm.le,
    congrArg (fun z : ℝ ↦ z * (β * Real.sqrt (moment a d 2 x) - 1))
      (Real.sq_sqrt hm.le)]

theorem newton_from_zero (hd : ∀ i, 0 ≤ d i) (ha : ∃ i, a i ≠ 0)
    (consistent : ∀ i, d i = 0 → a i = 0)
    {u : ℕ → ℝ} {r β : ℝ} (hr : 0 ≤ r) (hβ : theta a d r = β) (h₀ : u 0 = 0)
    (step : ∀ n, u (n+1) = update a d β (u n)) :
    Monotone u ∧ Tendsto u atTop (𝓝 r) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Icc 0 r, r - update a d β x ≤ C * (r-x)^2 := by
  classical
  let e (i : ι) := if a i = 0 then 1 else d i
  have ep (i : ι) : 0 < e i := by
    dsimp [e]
    split_ifs with h
    · norm_num
    · exact lt_of_le_of_ne (hd i) (fun hdi ↦ h (consistent i hdi.symm))
  obtain ⟨i₀, hi₀⟩ := ha
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ e ⟨i₀, Finset.mem_univ _⟩
  let c := e i
  let q (j : ι) := e j - c
  have hc : 0 < c := ep i
  have hq j : 0 ≤ q j := sub_nonneg.mpr (hmin j (Finset.mem_univ j))
  have eqm (k : ℕ) (x : ℝ) : moment a q k (x+c) = moment a d k x := by
    unfold moment
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j = 0
    · simp [hj]
    · rw [show q j + (x+c) = d j + x by dsimp [q,e]; rw [ite_eq_right hj]; ring]
  have eqt (x : ℝ) : theta a q (x+c) = theta a d x := by simp only [theta, eqm]
  have equ (x : ℝ) : update a q β (x+c) = update a d β x + c := by
    unfold update slope
    rw [eqt, eqm, eqm]
    ring
  have root := (eqt r).trans hβ
  obtain ⟨mono, lim⟩ := newton_converges hq ⟨i₀, hi₀⟩ (u := fun n ↦ u n + c) root
    (by simpa [h₀] using hc) (by simpa [h₀] using hr)
    (fun n ↦ by rw [equ, step n])
  refine ⟨fun i j hij ↦ (add_le_add_iff_right c).mp (mono hij), ?_, ?_⟩
  · simpa only [add_sub_cancel_right] using lim.sub (tendsto_const_nhds (x := c))
  · obtain ⟨C,hC,h⟩ := newton_quadratic hq ⟨i₀, hi₀⟩ hc (show c ≤ r+c by linarith)
    refine ⟨C,hC,fun x hx ↦ ?_⟩
    have h' := h (x+c) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [root, equ] at h'
    simpa only [add_sub_add_right_eq_sub] using h'

end
end GaussNewtonJMLR.Secular
