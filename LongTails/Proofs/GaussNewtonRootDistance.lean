import LongTails.Proofs.GaussNewtonPLSlope
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

open Set Filter Function
open scoped Topology

namespace LongTails.Proofs.GaussNewtonRootDistance

lemma finite_chain_root_bound {X : Type*} [MetricSpace X]
    (r : X → ℝ) (step : X → X) (x₀ : X) {A δ D : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hr : ∀ x, 0 ≤ r x) (hdrop : ∀ x, r (step x) ≤ r x)
    (hfixed : ∀ x, r x = 0 → step x = x)
    (hstep : ∀ x, r (step x) ≠ 0 →
      δ ≤ r x - r (step x) ∧ dist x (step x) ≤ A * (r x - r (step x)))
    (hlast : ∀ x, r x ≤ r x₀ → dist x (step x) ≤ D) :
    ∃ z, r z = 0 ∧ dist x₀ z ≤ A * r x₀ + D := by
  have hiter : ∀ n : ℕ,
      r (step^[n] x₀) ≤ r x₀ ∧
      (r (step^[n] x₀) ≠ 0 →
        r (step^[n] x₀) ≤ r x₀ - (n : ℝ) * δ ∧
        dist x₀ (step^[n] x₀) ≤ A * (r x₀ - r (step^[n] x₀))) ∧
      dist x₀ (step^[n] x₀) ≤ A * r x₀ + D := by
    intro n
    induction n with
    | zero =>
        simp only [iterate_zero, id_eq, dist_self, Nat.cast_zero, zero_mul, sub_zero,
          sub_self, mul_zero, le_refl, implies_true, true_and]
        exact add_nonneg (mul_nonneg hA (hr x₀)) hD
    | succ n ih =>
        rw [iterate_succ_apply']
        have hd := hdrop (step^[n] x₀)
        refine ⟨hd.trans ih.1, ?_, ?_⟩
        · intro hn
          have hp : r (step^[n] x₀) ≠ 0 := by
            intro hz
            have hs := hr (step (step^[n] x₀))
            exact hn (by linarith)
          obtain ⟨hvalue, hdist⟩ := ih.2.1 hp
          obtain ⟨hdec, hlen⟩ := hstep (step^[n] x₀) hn
          have htri := dist_triangle x₀ (step^[n] x₀) (step (step^[n] x₀))
          rw [Nat.cast_succ]
          constructor <;> nlinarith
        · by_cases hp : r (step^[n] x₀) = 0
          · rw [hfixed _ hp]
            exact ih.2.2
          · obtain ⟨_, hdist⟩ := ih.2.1 hp
            have hlen := hlast (step^[n] x₀) ih.1
            have htri := dist_triangle x₀ (step^[n] x₀) (step (step^[n] x₀))
            have hnonneg := mul_nonneg hA (hr (step^[n] x₀))
            nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (r x₀ / δ)
  have hlarge : r x₀ < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  refine ⟨step^[N] x₀, ?_, (hiter N).2.2⟩
  by_contra hn
  have hv := ((hiter N).2.1 hn).1
  have hnzero := hr (step^[N] x₀)
  linarith

lemma quadratic_drop_bounds {a b c d v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 ≤ d) (hdrop : a * d ^ 2 ≤ v) (hslope : c ≤ b * d) :
    a * (c / b) ^ 2 ≤ v ∧ d ≤ b / (a * c) * v := by
  have hquot : c / b ≤ d := (div_le_iff₀ hb).mpr (by nlinarith)
  have hquot0 : 0 ≤ c / b := (div_pos hc hb).le
  constructor
  · have hsq : (c / b) ^ 2 ≤ d ^ 2 := (sq_le_sq₀ hquot0 hd).mpr hquot
    exact (mul_le_mul_of_nonneg_left hsq ha.le).trans hdrop
  · rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos ha hc)]
    have h1 := mul_le_mul_of_nonneg_right hslope (mul_nonneg ha.le hd)
    have h2 := mul_le_mul_of_nonneg_left hdrop hb.le
    nlinarith

open GaussNewtonWeakConvexity GaussNewtonPLSlope

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

lemma residualProx_root_bound (F : E → Y) (J : E → E →L[ℝ] Y) {L μ β : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hβ : L ≤ β) (hβ0 : 0 < β)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x₀ : E) :
    ∃ z, F z = 0 ∧ dist x₀ z ≤
      (2 * β / ((2 * β - L / 2) * Real.sqrt μ)) * ‖F x₀‖ +
        Real.sqrt (‖F x₀‖ / β) := by
  classical
  let step (x : E) := (residualProx_minimum_exists F J hL hβ hβ0 hF hJ x).choose
  have hmin (x : E) : IsMinOn (residualProx F β x) univ (step x) :=
    (residualProx_minimum_exists F J hL hβ hβ0 hF hJ x).choose_spec
  have hmodel (x : E) : ‖F (step x)‖ + β * ‖step x - x‖ ^ 2 ≤ ‖F x‖ := by
    have hh := hmin x (mem_univ x)
    simpa [residualProx] using hh
  have hc : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have ha : 0 < 2 * β - L / 2 := by linarith
  have hb : 0 < 2 * β := by positivity
  have hfixed (x : E) (hx : ‖F x‖ = 0) : step x = x := by
    have hh := hmodel x
    rw [hx] at hh
    have hzero : ‖step x - x‖ = 0 := by
      have hn := norm_nonneg (F (step x))
      have hs := sq_nonneg ‖step x - x‖
      have hprod : β * ‖step x - x‖ ^ 2 ≤ 0 := by linarith
      have hs0 : ‖step x - x‖ ^ 2 ≤ 0 := (mul_le_mul_iff_right₀ hβ0).mp (by simpa using hprod)
      nlinarith [norm_nonneg (step x - x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hstep (x : E) (hx : ‖F (step x)‖ ≠ 0) :
      (2 * β - L / 2) * (Real.sqrt μ / (2 * β)) ^ 2 ≤ ‖F x‖ - ‖F (step x)‖ ∧
      dist x (step x) ≤ 2 * β / ((2 * β - L / 2) * Real.sqrt μ) *
        (‖F x‖ - ‖F (step x)‖) := by
    have hx0 : F (step x) ≠ 0 := by simpa only [norm_ne_zero_iff] using hx
    have hd := residualProx_decrease F J hL hF hJ x (step x) (hmin x)
    have hs := residualProx_PL_distance F J hμ.le hβ0.le x (step x)
      (hF (step x)) hx0 (hPL (step x)) (hmin x)
    have hh := quadratic_drop_bounds ha hb hc (norm_nonneg (step x - x)) hd hs
    simpa only [dist_eq_norm, norm_sub_rev x (step x)] using hh
  have hlast (x : E) (hx : ‖F x‖ ≤ ‖F x₀‖) :
      dist x (step x) ≤ Real.sqrt (‖F x₀‖ / β) := by
    rw [dist_eq_norm, norm_sub_rev x (step x)]
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hβ0).mpr
    have hh := hmodel x
    have hn := norm_nonneg (F (step x))
    nlinarith
  obtain ⟨z, hz, hdist⟩ := finite_chain_root_bound (fun x ↦ ‖F x‖) step x₀
    (A := 2 * β / ((2 * β - L / 2) * Real.sqrt μ))
    (δ := (2 * β - L / 2) * (Real.sqrt μ / (2 * β)) ^ 2)
    (D := Real.sqrt (‖F x₀‖ / β))
    (by positivity) (by positivity) (Real.sqrt_nonneg _) (fun x ↦ norm_nonneg _)
    (fun x ↦ (le_add_of_nonneg_right (by positivity)).trans (hmodel x))
    hfixed hstep hlast
  exact ⟨z, norm_eq_zero.mp hz, hdist⟩

lemma root_bound_tendsto (L c R : ℝ) (hc : c ≠ 0) :
    Tendsto (fun β : ℝ ↦ R / ((1 - (L / 4) / β) * c) + Real.sqrt (R / β))
      atTop (𝓝 (R / c)) := by
  have hsmall : Tendsto (fun β : ℝ ↦ (L / 4) / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun β : ℝ ↦ (1 - (L / 4) / β) * c) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hsmall).mul_const c
  have hmain := (tendsto_const_nhds (x := R)).div hden hc
  have hsmall' : Tendsto (fun β : ℝ ↦ R / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsmall'
  simpa using hmain.add hsqrt

lemma root_bound_eq (L c R β : ℝ) (hβ : β ≠ 0) :
    (2 * β / ((2 * β - L / 2) * c)) * R + Real.sqrt (R / β) =
      R / ((1 - (L / 4) / β) * c) + Real.sqrt (R / β) := by
  congr 1
  by_cases ha : 2 * β - L / 2 = 0
  · have hb : 1 - L / 4 / β = 0 := by field_simp; linarith
    simp [ha, hb]
  by_cases hc : c = 0
  · simp [hc]
  have hb : 1 - L / 4 / β ≠ 0 := by
    intro hz
    have heq : β - L / 4 = 0 := by
      have hh := (div_eq_zero_iff).mp (show (β - L / 4) / β = 0 by
        simpa [sub_div, hβ] using hz)
      exact hh.resolve_right hβ
    apply ha
    linarith
  field_simp
  ring

lemma exists_root_dist_lt (F : E → Y) (J : E → E →L[ℝ] Y) {L μ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2)
    (x : E) {B : ℝ} (hB : ‖F x‖ / Real.sqrt μ < B) :
    ∃ z, F z = 0 ∧ dist x z < B := by
  have hc : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have ht := root_bound_tendsto L (Real.sqrt μ) ‖F x‖ hc.ne'
  have hev := ht.eventually (gt_mem_nhds hB)
  obtain ⟨β, hβbound, hβ, hβ0⟩ :=
    (hev.and ((eventually_ge_atTop L).and (eventually_gt_atTop (0 : ℝ)))).exists
  obtain ⟨z, hz, hdist⟩ := residualProx_root_bound F J hL hμ hβ hβ0 hF hJ hPL x
  rw [root_bound_eq L (Real.sqrt μ) ‖F x‖ β hβ0.ne'] at hdist
  exact ⟨z, hz, hdist.trans_lt hβbound⟩

lemma root_exists (F : E → Y) (J : E → E →L[ℝ] Y) {L μ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) :
    ∃ z, F z = 0 := by
  obtain ⟨z, hz, _⟩ := exists_root_dist_lt F J hL hμ hF hJ hPL 0
    (B := ‖F 0‖ / Real.sqrt μ + 1) (by linarith)
  exact ⟨z, hz⟩

lemma root_infDist_le (F : E → Y) (J : E → E →L[ℝ] Y) {L μ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x : E) :
    Metric.infDist x {z | F z = 0} ≤ ‖F x‖ / Real.sqrt μ := by
  apply le_of_forall_gt
  intro B hB
  obtain ⟨z, hz, hd⟩ := exists_root_dist_lt F J hL hμ hF hJ hPL x hB
  exact (Metric.infDist_le_dist_of_mem (x := x) (s := {z | F z = 0}) hz).trans_lt hd

lemma exists_root_norm_le (F : E → Y) (J : E → E →L[ℝ] Y) {L μ ρ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hρ : 0 < ρ) (hρμ : ρ < Real.sqrt μ)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x : E) :
    ∃ z, F z = 0 ∧ ‖z - x‖ ≤ ‖F x‖ / ρ := by
  by_cases hx : F x = 0
  · exact ⟨x, hx, by simp [hx]⟩
  have hn : 0 < ‖F x‖ := norm_pos_iff.mpr hx
  have hc : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hB : ‖F x‖ / Real.sqrt μ < ‖F x‖ / ρ := by
    apply (div_lt_div_iff₀ hc hρ).mpr
    exact mul_lt_mul_of_pos_left hρμ hn
  obtain ⟨z, hz, hd⟩ := exists_root_dist_lt F J hL hμ hF hJ hPL x hB
  refine ⟨z, hz, ?_⟩
  simpa only [dist_eq_norm, norm_sub_rev x z] using hd.le

end LongTails.Proofs.GaussNewtonRootDistance
