import LongTails.Proofs.AdviceHard
import LongTails.Proofs.AdvicePlayback
import LongTails.Proofs.SmoothConvexFiniteLowerBound

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

attribute [local instance 2000] WithLp.measurableSpace

open Set MeasureTheory SmoothConvexFiniteLowerBound

variable {q : Data} {b : ℕ} [NeZero b]

def loss (q : Data) (F : Point q → ℝ) (x : Point q) :=
  q.L * smooth F (x - q.x0)

def force (q : Data) (F : Point q → ℝ) (x : Point q) :=
  q.L • field F (x - q.x0)

structure Family (q : Data) (b : ℕ) (F : Point q → ℝ) (u : ℝ) : Prop where
  model : Model F u
  nonnegative : ∀ x, 0 ≤ F x
  solution : ∃ v, ‖v‖ ≤ q.R ∧ F v = 0
  variance : ((b : ℝ) - 1) * (2 * q.L * u)^2 ≤ q.σ^2

variable {F : Point q → ℝ} {u : ℝ}

omit [NeZero b] in
lemma loss_nonneg (hL : 0 < q.L) (h : Family q b F u) (x : Point q) :
    0 ≤ loss q F x :=
  mul_nonneg hL.le (smooth_nonneg h.nonnegative _)

omit [NeZero b] in
lemma exact_solution (hL : 0 < q.L) (h : Family q b F u) :
    ∃ x, IsMinOn (loss q F) univ x ∧ ‖q.x0 - x‖ ≤ q.R ∧ loss q F x = 0 := by
  obtain ⟨v,hv,he⟩ := h.solution
  have hx : loss q F (v + q.x0) = 0 := by
    rw [loss, add_sub_cancel_right, smooth_zero h.model h.nonnegative v he, mul_zero]
  refine ⟨v + q.x0, fun y _ => hx.le.trans (loss_nonneg hL h y), ?_, hx⟩
  rw [norm_sub_rev, add_sub_cancel_right]
  exact hv

lemma loss_oracle (p : Params) {F : Point p.data → ℝ} (hL : 0 < p.data.L)
    (h : Family p.data b F u) :
    admissible p (loss p.data F)
      (delayedOracle p (coins b) (thin b (force p.data F))) := by
  have hd (x : Point p.data) : HasGradientAt (loss p.data F) (force p.data F x) x := by
    have hh := gradient_translate p.data.x0 (smooth F) (field F) (smooth_gradient h.model) x
    unfold force loss
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hh.hasFDerivAt.const_mul _
  have heg (x : Point p.data) : gradient (loss p.data F) x = force p.data F x :=
    (hd x).gradient
  have hl (x y : Point p.data) :
      ‖force p.data F x - force p.data F y‖ ≤ p.data.L * ‖x - y‖ := by
    unfold force
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL.le]
    apply mul_le_mul_of_nonneg_left _ hL.le
    simpa only [sub_sub_sub_cancel_right] using field_lip h.model (x-p.data.x0) (y-p.data.x0)
  have hm : Continuous (force p.data F) := by
    apply LipschitzWith.continuous (K := ⟨p.data.L,hL.le⟩)
    exact LipschitzWith.of_dist_le_mul fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact hl x y
  obtain ⟨x,hx,hr,_⟩ := exact_solution hL h
  refine ⟨?_, fun y => (hd y).differentiableAt, ?_, ⟨x,hx,hr⟩,
    Fin b, inferInstance, coins b, thin b (force p.data F), thin_valid _ _ heg hm.measurable ?_, rfl⟩
  · exact (convex_translate p.data.x0 (smooth F) (smooth_convex h.model)).smul hL.le
  · intro y z
    rw [heg,heg]; exact hl y z
  intro y
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from NeZero.pos b)
  have hnorm : ‖force p.data F y‖ ≤ 2 * p.data.L * u := by
    unfold force
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    linarith only [mul_le_mul_of_nonneg_left (near_bound h.model (y-p.data.x0)) hL.le]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    (sub_nonneg.mpr hb)).trans h.variance

def actual (p : Params) (A : Method p.data) (T : ℕ) (F : Point p.data → ℝ)
    (w : A.Seed × (ℕ → Fin b)) :=
  execute (delayedOracle p (coins b) (thin b (force p.data F))) A (fun _ => T) w.1 w.2

lemma integrate_family {W : Type} [Fintype W] [Nonempty W]
    (p : Params) (T : ℕ) (A : Method p.data) {r : ℝ} (ha : achieves p T A r)
    (hL : 0 < p.data.L) (F : W → Point p.data → ℝ) (hf : ∀ i, Family p.data b (F i) u)
    (B : (ℕ → Fin b) → ℝ) (hi : Integrable B (trials b))
    (hB : ∀ w : A.Seed × (ℕ → Fin b), Fintype.card W * B w.2 ≤
      ∑ i, loss p.data (F i) (actual p A T (F i) w)) :
    (∫ z, B z ∂trials b) ≤ r := by
  let P := (A.law : Measure A.Seed).prod (trials b)
  let Y := fun i (w : A.Seed × (ℕ → Fin b)) => loss p.data (F i) (actual p A T (F i) w)
  have he (i : W) : Integrable (Y i) P ∧ (∫ w, Y i w ∂P) ≤ r := by
    obtain ⟨_,x,hx,hint,hle⟩ := ha _ _ (loss_oracle p hL (hf i))
    obtain ⟨v,_,_,hv⟩ := exact_solution hL (hf i)
    have hz : loss p.data (F i) x = 0 :=
      le_antisymm ((show loss p.data (F i) x ≤ loss p.data (F i) v from
        hx (mem_univ v)).trans hv.le) (loss_nonneg hL (hf i) _)
    change Integrable (fun w => Y i w - loss p.data (F i) x) P at hint
    change (∫ w, Y i w - loss p.data (F i) x ∂P) ≤ r at hle
    simpa only [hz,sub_zero] using And.intro hint hle
  have hb : Integrable (fun w : A.Seed × (ℕ → Fin b) => B w.2) P :=
    (measurePreserving_snd (μ := (A.law : Measure A.Seed)) (ν := trials b)).integrable_comp_of_integrable hi
  have hs := integral_mono (hb.const_mul (Fintype.card W : ℝ))
    (integrable_finsetSum _ fun i _ => (he i).1) (fun w => hB w)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (he i).1)] at hs
  have hb' : (∫ w : A.Seed × (ℕ → Fin b), B w.2 ∂P) = ∫ z, B z ∂trials b := by
    unfold P
    rw [integral_fun_snd]
    simp
  rw [hb'] at hs
  have hc := hs.trans (Finset.sum_le_sum (fun i _ => (he i).2))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hc
  exact le_of_mul_le_mul_left hc (Nat.cast_pos.mpr Fintype.card_pos)

end

end LongTails.Proofs.ScheduleAdvice
