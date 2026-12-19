import LongTails.Setups.MultiObjectiveStationarity
import LongTails.Algorithms.MultiObjectiveStationarity
import LongTails.Proofs.Execution
import LongTails.Proofs.GdConvex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.MultiObjectiveStationarity

open LongTails.Setups.MultiObjectiveStationarity
open LongTails.Algorithms.MultiObjectiveStationarity
open OracleTemplate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma uniformWeights_nonneg (m : ℕ) (i : Fin m) : 0 ≤ uniformWeights m i := by
  simp [uniformWeights]

lemma sum_uniformWeights (m : ℕ) [NeZero m] : (∑ i : Fin m, uniformWeights m i) = 1 := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  simp only [uniformWeights, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ hm

lemma hasGradientAt_mix {m : ℕ} (F : Fin m → E → ℝ) (w : Fin m → ℝ)
    (hg : ∀ i x, HasGradientAt (F i) (gradient (F i) x) x) (x : E) :
    HasGradientAt (fun y => ∑ i, w i • F i y) (∑ i, w i • gradient (F i) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun y : E => ∑ i : Fin m, w i • F i y)
      (∑ i : Fin m, w i • InnerProductSpace.toDual ℝ E (gradient (F i) x)) x := by
    exact HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hg i x).hasFDerivAt.const_smul (w i))
  simpa only [map_sum, map_smul] using h

lemma norm_mix_sub_le {m : ℕ} (F : Fin m → E → ℝ) (w : Fin m → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1) (L : ℝ)
    (hlip : ∀ i x y, ‖gradient (F i) x - gradient (F i) y‖ ≤ L * ‖x - y‖)
    (x y : E) :
    ‖mix w (fun i => gradient (F i) x) - mix w (fun i => gradient (F i) y)‖ ≤
      L * ‖x - y‖ := by
  have hdiff : mix w (fun i => gradient (F i) x) - mix w (fun i => gradient (F i) y) =
      mix w (fun i => gradient (F i) x - gradient (F i) y) := by
    simp [mix, Finset.sum_sub_distrib, smul_sub]
  rw [hdiff]
  calc
    ‖∑ i : Fin m, w i • (gradient (F i) x - gradient (F i) y)‖
        ≤ ∑ i : Fin m, ‖w i • (gradient (F i) x - gradient (F i) y)‖ :=
      norm_sum_le _ _
    _ = ∑ i : Fin m, w i * ‖gradient (F i) x - gradient (F i) y‖ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i)]
    _ ≤ ∑ i : Fin m, w i * (L * ‖x - y‖) := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hlip i x y) (hw0 i))
    _ = (∑ i : Fin m, w i) * (L * ‖x - y‖) := by rw [Finset.sum_mul]
    _ = L * ‖x - y‖ := by rw [hw1, one_mul]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma lower_mix {m : ℕ} (F : Fin m → E → ℝ) (w : Fin m → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1) (lower : ℝ)
    (hlower : ∀ i x, lower ≤ F i x) (x : E) :
    lower ≤ ∑ i : Fin m, w i • F i x := by
  calc
    lower = ∑ i : Fin m, w i * lower := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i : Fin m, w i * F i x := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hlower i x) (hw0 i))
    _ = ∑ i : Fin m, w i • F i x := by simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma gap_mix {m : ℕ} (F : Fin m → E → ℝ) (w : Fin m → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1) (lower Δ : ℝ) (x0 : E)
    (hgap : ∀ i, F i x0 - lower ≤ Δ) :
    (∑ i : Fin m, w i • F i x0) - lower ≤ Δ := by
  have hsum : (∑ i : Fin m, w i * (F i x0 - lower)) ≤ ∑ i : Fin m, w i * Δ := by
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hgap i) (hw0 i))
  have hleft : (∑ i : Fin m, w i * (F i x0 - lower)) =
      (∑ i : Fin m, w i • F i x0) - lower := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    simp
  have hright : (∑ i : Fin m, w i * Δ) = Δ := by
    rw [← Finset.sum_mul, hw1, one_mul]
  rwa [hleft, hright] at hsum

lemma init_mix_bound {m : ℕ} (F : Fin m → E → ℝ) (w : Fin m → ℝ) (x0 : E)
    (L Δ : ℝ) (hL : 0 < L) (hw0 : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1)
    (hg : ∀ i x, HasGradientAt (F i) (gradient (F i) x) x)
    (hlip : ∀ i x y, ‖gradient (F i) x - gradient (F i) y‖ ≤ L * ‖x - y‖)
    (lower : ℝ) (hlower : ∀ i x, lower ≤ F i x) (hgap : ∀ i, F i x0 - lower ≤ Δ) :
    ‖∑ i, w i • gradient (F i) x0‖ ^ 2 ≤ 2 * L * Δ := by
  let g := fun x : E => ∑ i : Fin m, w i • gradient (F i) x
  let f := fun x : E => ∑ i : Fin m, w i • F i x
  have hg' : ∀ x, HasGradientAt f (g x) x := by
    intro x
    simpa [f, g] using hasGradientAt_mix F w hg x
  have hlip' : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖ := by
    intro x y
    simpa [g] using norm_mix_sub_le F w hw0 hw1 L hlip x y
  have hd := Gradient.descent hL hg' hlip' x0
  have hlb := lower_mix F w hw0 hw1 lower hlower (x0 - (1 / L) • g x0)
  have hgp := gap_mix F w hw0 hw1 lower Δ x0 hgap
  have hdiv : ‖g x0‖ ^ 2 / (2 * L) ≤ Δ := by
    dsimp [f, g] at hd hlb hgp ⊢
    linarith
  have hres := (div_le_iff₀ (show 0 < 2 * L by positivity)).mp hdiv
  have hres' : ‖g x0‖ ^ 2 ≤ 2 * L * Δ := by
    dsimp [g, mix]
    linarith
  exact hres'

lemma weightedBest_accuracy {m : ℕ} (F : Fin m → E → ℝ) (w : Fin m → ℝ) (x0 : E)
    (L Δ ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1)
    (hg : ∀ i x, HasGradientAt (F i) (gradient (F i) x) x)
    (hlip : ∀ i x y, ‖gradient (F i) x - gradient (F i) y‖ ≤ L * ‖x - y‖)
    (lower : ℝ) (hlower : ∀ i x, lower ≤ F i x) (hgap : ∀ i, F i x0 - lower ≤ Δ) :
    ‖mix w (fun i => gradient (F i) (execute (gradientOracle F)
        (weightedGdBest L Δ x0 w) (fun _ => max 1 ⌈2 * L * Δ / ε ^ 2⌉₊)))‖ ^ 2 ≤
      ε ^ 2 := by
  let A := weightedGdBest L Δ x0 w
  let response : ℕ → (Fin 1 × E) → (Fin m → E) := fun _ q => fun i => gradient (F i) q.2
  let g := fun x : E => mix w (fun i => gradient (F i) x)
  let f := fun x : E => ∑ i : Fin m, w i • F i x
  let T := fun s : E × E × ℝ => bestWeightedStep L w s (fun i => gradient (F i) s.1)
  let s : ℕ → E × E × ℝ := fun k => T^[k] (x0, x0, 2 * L * Δ)
  have hs (k : ℕ) : s (k + 1) = T (s k) :=
    Function.iterate_succ_apply' T k (x0, x0, 2 * L * Δ)
  have hinit : ‖g x0‖ ^ 2 ≤ 2 * L * Δ := by
    simpa [g, f] using init_mix_bound F w x0 L Δ hL hw0 hw1 hg hlip lower hlower hgap
  have hg' : ∀ x, HasGradientAt f (g x) x := by
    intro x
    simpa [f, g] using hasGradientAt_mix F w hg x
  have hlip' : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖ := by
    intro x y
    simpa [g] using norm_mix_sub_le F w hw0 hw1 L hlip x y
  have hinv : ∀ k, ‖g (s k).2.1‖ ^ 2 ≤ (s k).2.2 ∧
      f (s k).1 + (k : ℝ) * (s k).2.2 / (2 * L) ≤ f x0 := by
    intro k
    induction k with
    | zero =>
        simpa [s, f] using And.intro hinit (le_refl (f x0))
    | succ k ih =>
        have hd := Gradient.descent hL hg' hlip' (s k).1
        dsimp [g] at hd
        rw [hs]
        dsimp [T, bestWeightedStep]
        split_ifs with h
        · refine ⟨le_refl _, ?_⟩
          have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
          have hd' := (div_le_div_iff_of_pos_right (show 0 < 2 * L by positivity)).mpr hm
          push_cast
          simp only [add_mul, add_div, one_mul] at *
          linarith [ih.2, hd]
        · refine ⟨ih.1, ?_⟩
          have hd' := (div_le_div_iff_of_pos_right (show 0 < 2 * L by positivity)).mpr
            (le_of_lt (lt_of_not_ge h))
          push_cast
          simp only [add_mul, add_div, one_mul] at *
          linarith [ih.2, hd]
  let K := max 1 ⌈2 * L * Δ / ε ^ 2⌉₊
  have hK : (0 : ℝ) < K := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hKm : ⌈2 * L * Δ / ε ^ 2⌉₊ ≤ K := le_max_right 1 _
  have hceil : 2 * L * Δ / ε ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hKm)
  have hbudget : 2 * L * Δ ≤ (K : ℝ) * ε ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hε)).mp hceil
  have henergy := (hinv K).2
  have hb := lower_mix F w hw0 hw1 lower hlower (s K).1
  have hgp := gap_mix F w hw0 hw1 lower Δ x0 hgap
  have hbound : (K : ℝ) * (s K).2.2 ≤ 2 * L * Δ := by
    have : (K : ℝ) * (s K).2.2 / (2 * L) ≤ Δ := by
      dsimp [f] at henergy hb hgp
      linarith
    have hres := (div_le_iff₀ (show 0 < 2 * L by positivity)).mp this
    nlinarith
  have hsmall : (s K).2.2 ≤ ε ^ 2 :=
    (mul_le_mul_iff_right₀ hK).mp (hbound.trans hbudget)
  have hexec : execute (gradientOracle F) A (fun _ => K) () (fun _ : ℕ => ()) =
      A.output ((fun sc : (E × E × ℝ) × ℕ =>
        (A.update sc.1 (response sc.2 (A.query sc.1)), sc.2 + 1))^[K]
        (A.initial (), 0)).1 :=
    execute_indexed_of_answer (gradientOracle F) A K () (fun _ : ℕ => ()) response
      (fun _ _ => rfl)
  have hiter : ∀ k : ℕ, ((fun sc : (E × E × ℝ) × ℕ =>
        (A.update sc.1 (response sc.2 (A.query sc.1)), sc.2 + 1))^[k]
        (A.initial (), 0)) = (s k, k) := by
    intro k
    induction k with
    | zero => simp [A, weightedGdBest, s]
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hs]
        rfl
  rw [hexec, hiter]
  change ‖g ((s K).2.1)‖ ^ 2 ≤ ε ^ 2
  exact (hinv K).1.trans hsmall

lemma single_objective (F : Fin 1 → E → ℝ) (x : E)
    (w : Fin 1 → ℝ) (hw : (∑ i, w i) = 1) :
    ‖∑ i, w i • gradient (F i) x‖ = ‖gradient (F 0) x‖ := by
  have hw0 : w 0 = 1 := by simpa using hw
  simp [hw0]

omit [CompleteSpace E] in
lemma simplex_attained {m : ℕ} [NeZero m] (g : Fin m → E) :
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 →
        ‖∑ i, w i • g i‖ ≤ ‖∑ i, v i • g i‖ := by
  have hnonempty : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  let φ : Convexity.StdSimplex ℝ (Fin m) → ℝ := fun t => ‖∑ i, t.weights i • g i‖
  have hcont_sum : Continuous (fun t : Convexity.StdSimplex ℝ (Fin m) =>
      ∑ i, t.weights i • g i) := by
    exact continuous_finsetSum Finset.univ (fun i _ =>
      (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) i).smul continuous_const)
  have hcont : Continuous φ := by
    dsimp [φ]
    exact continuous_norm.comp hcont_sum
  obtain ⟨tmin, _, htmin⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Convexity.StdSimplex ℝ (Fin m)))).exists_isMinOn
      Set.univ_nonempty hcont.continuousOn
  have hmin : ∀ y : Convexity.StdSimplex ℝ (Fin m), φ tmin ≤ φ y :=
    fun y => (isMinOn_iff.mp htmin) y (by simp)
  refine ⟨fun i => tmin.weights i, fun i => tmin.weights_nonneg i, by simp, ?_⟩
  intro v hv0 hv1
  let tv : Convexity.StdSimplex ℝ (Fin m) :=
    { weights := Finsupp.equivFunOnFinite.symm v
      nonneg := by
        intro i
        simpa using hv0 i
      total := by
        rw [Finsupp.equivFunOnFinite_symm_sum]
        exact hv1 }
  simpa [φ, tv] using hmin tv

noncomputable abbrev witnessFunction (x : ℝ) : ℝ := x ^ 2 / 2

lemma witnessFunction_hasGradientAt (x : ℝ) :
    HasGradientAt witnessFunction x x := by
  have h : HasDerivAt (fun y : ℝ => y ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
    (hasDerivAt_pow 2 x).div_const 2
  have he : ((2 : ℝ) * x ^ (2 - 1)) / 2 = x := by
    have h1 : (2 - 1 : ℕ) = 1 := by norm_num
    rw [h1, pow_one]
    norm_num
  rw [he] at h
  change HasGradientAt (fun y : ℝ => y ^ 2 / 2) x x
  exact h.hasGradientAt'

lemma witnessFunction_gradient : gradient witnessFunction = id := by
  funext x
  exact (witnessFunction_hasGradientAt x).gradient

lemma witnessFunction_convexOn : ConvexOn ℝ Set.univ witnessFunction := by
  have heq : witnessFunction = fun x : ℝ => (1 / 2 : ℝ) • x ^ 2 := by
    funext x
    simp [witnessFunction, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) even_two.convexOn_pow

noncomputable abbrev witnessParams : Params where
  E := ℝ
  m := 1
  L := 1
  Δ := 1
  ε := 1
  x0 := 0

noncomputable abbrev witnessInstance : Fin 1 → ℝ → ℝ := fun _ => witnessFunction

noncomputable def witnessOracle : Oracle ℝ (Fin 1 → ℝ) where
  answer := fun _ q _ => fun _ => gradient witnessFunction q.2

lemma witness_valid : spec.valid witnessParams := by
  dsimp [spec, witnessParams]
  norm_num

lemma witness_admissible :
    spec.admissible witnessParams witnessInstance witnessOracle := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · dsimp [witnessInstance, witnessParams]
      exact witnessFunction_convexOn
    · intro x
      dsimp [witnessInstance, witnessParams]
      rw [(witnessFunction_hasGradientAt x).gradient]
      exact witnessFunction_hasGradientAt x
    · intro x y
      dsimp [witnessInstance, witnessParams]
      rw [witnessFunction_gradient]
      simp
  · refine ⟨0, ?_, ?_⟩
    · intro i x
      dsimp [witnessInstance, witnessFunction]
      positivity
    · intro i
      dsimp [witnessInstance, witnessParams, witnessFunction]
      norm_num
  · intro history q seed
    rfl

end LongTails.Proofs.MultiObjectiveStationarity
