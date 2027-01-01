import LongTails.Proofs.CorruptionClippedDirection
import LongTails.Proofs.CorruptionClippedExecution
import LongTails.Proofs.AbcSgdRate

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Algorithms.CorruptionClippedSearch
open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {ε R σ : ℝ} {m : ℕ} {p : Measure ℝ} [IsProbabilityMeasure p]

lemma debt_bound (hε : 0 < ε) (hR : 0 < R) (hm : 0 < m)
    (hsize : 4096 * σ ^ 2 ≤ m * ε ^ 2) (hb : 16384 * σ ^ 2 ≤ R * ε)
    (he : ε ≤ R) (u : E) (Z : ℝ → E) (hz : Measurable Z) (hi : Integrable Z p)
    (hu : ∫ ω, Z ω ∂p = u) (hv : Integrable (fun ω => ‖Z ω - u‖ ^ 2) p)
    (hs : ∫ ω, ‖Z ω - u‖ ^ 2 ∂p ≤ σ ^ 2) :
    let P := Measure.pi fun _ : Fin m => p
    let D := fun b : Fin m → ℝ => debt ε R u (fun i => Z (b i))
    Integrable D P ∧ (∫ b, D b ∂P) ≤ (ε + ‖u‖) / 16 := by
  let P := Measure.pi fun _ : Fin m => p
  let V := fun ω => ‖Z ω - u‖ ^ 2
  have hm' : (0 : ℝ) < m := by positivity
  obtain ⟨ha,ha'⟩ := RobustGradient.finite_mean_variance hz hi u hv hu m hm
  have hV : Measurable V := (hz.sub measurable_const).norm.pow_const _
  have hmp (i : Fin m) : MeasurePreserving (fun b : Fin m → ℝ => b i) P p :=
    measurePreserving_eval _ i
  have hvi (i : Fin m) : Integrable (fun b => V (b i)) P :=
    (hmp i).integrable_comp_of_integrable hv
  have hve (i : Fin m) : (∫ b, V (b i) ∂P) = ∫ ω, V ω ∂p :=
    by rw [← (hmp i).map_eq, integral_map (hmp i).measurable.aemeasurable hV.aestronglyMeasurable]
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hvi i)
  have havg : (∫ b, 1 / (m : ℝ) * ∑ i, V (b i) ∂P) = ∫ ω, V ω ∂p := by
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hvi i)]
    simp only [hve, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨(ha.const_mul _).add ((hsum.const_mul _).const_mul _), ?_⟩
  dsimp only [debt]
  rw [integral_add (ha.const_mul _) ((hsum.const_mul _).const_mul _), integral_const_mul,
    ha', integral_const_mul, havg]
  have h1 : 64 / ε * ((∫ ω, V ω ∂p) / m) ≤ ε / 64 := by
    field_simp
    unfold V
    linarith
  have h2 : 256 / R * (∫ ω, V ω ∂p) ≤ ε / 64 := by
    field_simp
    unfold V
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + ‖u‖ / R by positivity)
  have h4 : ε * (‖u‖ / R) ≤ ‖u‖ := by
    field_simp
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _) |>.trans_eq (by ring)
  unfold V at *
  linarith [norm_nonneg u]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
lemma integrate_independent {W B : Type} [MeasurableSpace W] [MeasurableSpace B]
    {P : Measure W} [IsProbabilityMeasure P] {Q : Measure B} [IsProbabilityMeasure Q]
    {X : W → E} {Y : W → B} (hx : Measurable X) (hy : MeasurePreserving Y P Q)
    (hind : ProbabilityTheory.IndepFun X Y P) (F : E × B → ℝ) (U : E → ℝ)
    (hf : Measurable F) (hf0 : ∀ z, 0 ≤ F z) (hu : Measurable U)
    (hi : Integrable (fun w => U (X w)) P)
    (h : ∀ x, Integrable (fun b => F (x,b)) Q ∧ (∫ b, F (x,b) ∂Q) ≤ U x) :
    Integrable (fun w => F (X w,Y w)) P ∧
    (∫ w, F (X w,Y w) ∂P) ≤ ∫ w, U (X w) ∂P := by
  have hx' : MeasurePreserving X P (P.map X) := ⟨hx,rfl⟩
  let : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have hj : MeasurePreserving (fun w => (X w,Y w)) P ((P.map X).prod Q) := by
    refine ⟨hx.prodMk hy.measurable, ?_⟩
    rw [hind.map_prod_eq_prod_map_map hx.aemeasurable hy.measurable.aemeasurable, hy.map_eq]
  have hui := (hx'.integrable_comp hu.aestronglyMeasurable).mp hi
  have hfi : Integrable F ((P.map X).prod Q) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun x => (h x).1, ?_⟩
    apply hui.mono_nonneg hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _
    · exact Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using (h x).2
  refine ⟨hj.integrable_comp_of_integrable hfi, ?_⟩
  have hjj := integral_map (μ := P) hj.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hj.map_eq, integral_prod F hfi] at hjj
  rw [← hjj, ← integral_map (μ := P) hx.aemeasurable hu.aestronglyMeasurable]
  exact integral_mono hfi.integral_prod_left hui fun x => (h x).2

lemma adaptive_debt {O : Oracle E E} {g : E → ℝ → E} {ξ : ℕ → Tape O → ℝ} {k : ℕ}
    (s : Stream O g p ξ k) (hε : 0 < ε) (hR : 0 < R) (hm : 0 < m)
    (hsize : 4096 * σ ^ 2 ≤ m * ε ^ 2) (hb : 16384 * σ ^ 2 ≤ R * ε)
    (he : ε ≤ R) (G : E → E) (hG : Measurable G)
    (hg : Measurable (Function.uncurry g)) (hi : ∀ x, Integrable (g x) p)
    (hu : ∀ x, ∫ ω, g x ω ∂p = G x) (hv : ∀ x, Integrable (fun ω => ‖g x ω - G x‖ ^ 2) p)
    (hs : ∀ x, ∫ ω, ‖g x ω - G x‖ ^ 2 ∂p ≤ σ ^ 2)
    (x : E) (η : ℝ) (t : ℕ)
    (hint : Integrable (fun w => ‖G (point x η R m (answers x η R m O w) t)‖)
      (O.law : Measure _)) :
    let X := fun w => point x η R m (answers x η R m O w) t
    let D := fun w => debt ε R (G (X w)) (fun i : Fin m => g (X w) (ξ (t*m+i.val) w))
    Integrable D (O.law : Measure _) ∧ (∫ w, D w ∂(O.law : Measure _)) ≤
      ∫ w, (ε + ‖G (X w)‖) / 16 ∂(O.law : Measure _) := by
  let Y := fun w => fun i : Fin m => ξ (t*m+i.val) w
  have hy : MeasurePreserving Y (O.law : Measure _) (Measure.pi fun _ : Fin m => p) := by
    refine ⟨Measurable.of_eval fun i => s.iid.measurable _, ?_⟩
    have hinj : Function.Injective (fun i : Fin m => t*m+i.val) :=
      fun i j h => Fin.ext (Nat.add_left_cancel h)
    have h := (s.iid.independent.precomp hinj).map_fun_eq_pi_map
      (fun i => (s.iid.measurable _).aemeasurable)
    simpa only [s.iid.marginal] using h
  let F := fun z : E × (Fin m → ℝ) => debt ε R (G z.1) (fun i => g z.1 (z.2 i))
  have hf : Measurable F := by
    have hz (i : Fin m) : Measurable (fun z : E × (Fin m → ℝ) => g z.1 (z.2 i)) :=
      hg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    unfold F debt
    fun_prop
  apply integrate_independent ((point_meas x η R m t).comp (answers_meas x η R m O s))
    hy (point_indep x η R m O s t) F (fun a => (ε + ‖G a‖) / 16) hf
    (fun z => by unfold F debt; positivity) (by fun_prop)
    (((integrable_const ε).add hint).div_const _)
  exact fun a => debt_bound hε hR hm hsize hb he (G a) (g a)
    (hg.comp measurable_prodMk_left) (hi a) (hu a) (hv a) (hs a)

end

end LongTails.Proofs.CorruptionClippedSearch
