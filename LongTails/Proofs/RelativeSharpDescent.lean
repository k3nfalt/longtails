import LongTails.Algorithms.RelativeSharp
import LongTails.Proofs.Execution

open OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeSharpDescent

open LongTails.Setups.RelativeSharp LongTails.Algorithms.RelativeSharp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma descent {x z G : E} {β L r : ℝ} (hL : 0 < L) (hb : 0 < β) (hb' : β ≤ 1)
    (hd : ‖x - z‖ ≤ r) (hg : ‖G‖ ≤ 2 * L) (ha : β * L * ‖x - z‖ ≤ ⟪x - z, G⟫) :
    ‖x - (β * r / (4 * L)) • G - z‖ ≤ (1 - β ^ 2 / 8) * r := by
  have hr := (norm_nonneg _).trans hd
  have hb2 : β ^ 2 ≤ 1 := by nlinarith
  set η := β * r / (4 * L)
  have hη : 0 ≤ η := by unfold η; positivity
  have he : η * L = β * r / 4 := by unfold η; field_simp
  rw [sub_right_comm]
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) hr)
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, real_inner_smul_right]
  have h1 : 2 * η * (β * L * ‖x - z‖) = β ^ 2 * r * ‖x - z‖ / 2 := by
    linear_combination 2 * β * ‖x - z‖ * he
  have h2 : (η * ‖G‖) ^ 2 ≤ (β * r / 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hg hη]
  have h3 := mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ r + ‖x - z‖ - β ^ 2 * r / 2 by nlinarith [norm_nonneg (x - z)])
  nlinarith only [h1, h2, h3, mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * η by positivity),
    sq_nonneg (β ^ 2 * r)]

lemma step {x G : E} {μ L α r : ℝ} {f : E → ℝ}
    (hμ : 0 < μ) (hm : μ ≤ L) (hα : 0 ≤ α) (ha : α < μ / L)
    (hl : ∀ u v, |f u - f v| ≤ L * ‖u - v‖)
    (hs : ∃ z, IsMinOn f Set.univ z ∧ μ * ‖x - z‖ ≤ f x - f z)
    (ho : ∃ g, (∀ y, f x + ⟪g, y - x⟫ ≤ f y) ∧ ‖G - g‖ ≤ α * ‖g‖)
    (hx : ∃ z, IsMinOn f Set.univ z ∧ ‖x - z‖ ≤ r) :
    ∃ z, IsMinOn f Set.univ z ∧
      ‖x - ((μ / L - α) * r / (4 * L)) • G - z‖ ≤ (1 - (μ / L - α) ^ 2 / 8) * r := by
  have hL := hμ.trans_le hm
  have h1 := (div_le_one hL).mpr hm
  obtain ⟨z, hz, hd, hgap⟩ :
      ∃ z, IsMinOn f Set.univ z ∧ ‖x - z‖ ≤ r ∧ μ * ‖x - z‖ ≤ f x - f z := by
    obtain ⟨u, hu, hdu⟩ := hx
    obtain ⟨v, hv, hdv⟩ := hs
    rcases le_total ‖x - v‖ r with h|h
    · exact ⟨v, hv, h, hdv⟩
    refine ⟨u, hu, hdu, ?_⟩
    linarith [mul_le_mul_of_nonneg_left (hdu.trans h) hμ.le, isMinOn_univ_iff.mp hu v]
  obtain ⟨g, hg, he⟩ := ho
  have hn : ‖g‖ ≤ L := by
    have h := hg (g + x)
    have h' := (abs_le.mp (hl (g + x) x)).2
    rw [add_sub_cancel_right, real_inner_self_eq_norm_sq] at h
    rw [add_sub_cancel_right] at h'
    nlinarith
  have he' := he.trans (mul_le_mul_of_nonneg_left hn hα)
  refine ⟨z, hz, descent hL (sub_pos.mpr ha) (by linarith) hd ?_ ?_⟩
  · linarith [show ‖G‖ ≤ ‖G - g‖ + ‖g‖ by
                simpa using norm_add_le (G - g) g, mul_le_mul_of_nonneg_right (ha.le.trans h1) hL.le]
  · have h := hg z
    rw [← neg_sub x z, inner_neg_right, real_inner_comm] at h
    have h' := (abs_le.mp ((abs_real_inner_le_norm (x - z) (G - g)).trans
      (mul_le_mul_of_nonneg_left he' (norm_nonneg _)))).1
    rw [inner_sub_right] at h'
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    nlinarith

lemma constant_success {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {p : Params} {f : spec.Instance p} {x : spec.Output p}
    (h : ∃ z, IsMinOn f Set.univ z ∧ ‖x - z‖ ≤ p.ε) :
    spec.successful p f (fun _ => x) P := by
  obtain ⟨z, hz, hd⟩ := h
  refine ⟨integrable_const _, ?_⟩
  rw [integral_const, probReal_univ, one_smul]
  apply (Metric.infDist_le_dist_of_mem (y := z) hz).trans
  rwa [dist_eq_norm]

lemma accuracy (p : Params) (hp : spec.valid p) (K : ℕ)
    (hK : 8 * Real.log (p.D / p.ε) / (p.μ / p.L - p.α) ^ 2 ≤ K)
    (f : spec.Instance p) (O : Oracle (spec.Query p) (spec.Reply p))
    (h : spec.admissible p f O) :
    spec.successful p f
      (fun w : (method p).Seed × ((i : ℕ) → O.Seed i) =>
        execute O (method p) (fun _ => K) w.1 w.2)
      ⟨((method p).law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨hm, hml, hD, hε, hα, ha⟩ := hp
  obtain ⟨_, hl, hx, hs, G, hg, ho⟩ := h
  let β := p.μ / p.L - p.α
  let a := 1 - β ^ 2 / 8
  let T := fun s : (method p).State => (method p).update s (G ((method p).query s).2)
  let s := fun k : ℕ => T^[k] ((method p).initial ())
  have inv (k : ℕ) : (s k).2 = a ^ k * p.D ∧
      ∃ z, IsMinOn f Set.univ z ∧ ‖(s k).1 - z‖ ≤ (s k).2 := by
    induction k with
    | zero => exact ⟨by rw [pow_zero, one_mul]; rfl, hx⟩
    | succ k ih =>
      have he : s (k + 1) = T (s k) := Function.iterate_succ_apply' _ _ _
      rw [he]
      refine ⟨?_, step hm hml hα ha hl (hs (s k).1) (hg (s k).1) ih.2⟩
      change a * (s k).2 = _
      rw [ih.1, pow_succ]
      ring
  have hb : 0 < β := sub_pos.mpr ha
  have hb' : β ≤ 1 := sub_le_self _ hα |>.trans ((div_le_one (hm.trans_le hml)).mpr hml)
  have hk : a ^ K * p.D ≤ p.ε := by
    have hk := (div_le_iff₀ (sq_pos_of_pos hb)).mp hK
    have ht : K * (-(β ^ 2 / 8)) ≤ Real.log (p.ε / p.D) := by
      rw [Real.log_div hε.ne' hD.ne']
      rw [Real.log_div hD.ne' hε.ne'] at hk
      linarith
    apply (le_div_iff₀ hD).mp
    calc
      _ ≤ Real.exp (-(β ^ 2 / 8)) ^ K := by
        apply pow_le_pow_left₀ (show 0 ≤ a by unfold a; nlinarith)
        unfold a
        linarith [Real.add_one_le_exp (-(β ^ 2 / 8))]
      _ ≤ _ := by rw [← Real.exp_nat_mul]; exact (Real.le_log_iff_exp_le (by positivity)).mp ht
  obtain ⟨he, z, hz, hd⟩ := inv K
  have hout : (fun w : (method p).Seed × ((i : ℕ) → O.Seed i) =>
      execute O (method p) (fun _ => K) w.1 w.2) = fun _ => (s K).1 := by
    funext w
    obtain ⟨⟨⟩, ξ⟩ := w
    rw [execute_eq_of_answer_eq O G ho, execute_iterate]
    rfl
  rw [hout]
  apply constant_success
  exact ⟨z, hz, hd.trans (he.le.trans hk)⟩

end LongTails.Proofs.RelativeSharpDescent
