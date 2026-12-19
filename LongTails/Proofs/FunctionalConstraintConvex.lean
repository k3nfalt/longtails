import LongTails.Setups.FunctionalConstraintConvex
import LongTails.Algorithms.FunctionalConstraintConvex
import LongTails.Proofs.GdConvex
import LongTails.Proofs.Execution
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace OracleTemplate.FunctionalConstraintConvex

open LongTails.Setups.FunctionalConstraintConvex

noncomputable def phi (t : ℝ) : ℝ := (max t 0) ^ 2 / 2

lemma phi_deriv (t : ℝ) : HasDerivAt phi (max t 0) t := by
  by_cases ht : t < 0
  · have hev : phi =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      have hs' : s < 0 := hs
      simp [phi, max_eq_right (le_of_lt hs')]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
    have hm : max t 0 = 0 := max_eq_right (le_of_lt ht)
    rw [hm]
    exact h0.congr_of_eventuallyEq hev
  · have ht0 : 0 ≤ t := le_of_not_gt ht
    by_cases htpos : 0 < t
    · have hev : phi =ᶠ[𝓝 t] fun s => s ^ 2 / 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds htpos] with s hs
        have hs' : 0 < s := hs
        rw [phi, max_eq_left (le_of_lt hs')]
      have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have h : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          convert (hasDerivAt_id t).pow 2 using 1
          · ext s
            simp
          · simp
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t / 2) t := h.div_const 2
        simpa using h2
      have hm : max t 0 = t := max_eq_left ht0
      rw [hm]
      exact hd.congr_of_eventuallyEq hev
    · have htz : t = 0 := le_antisymm (le_of_not_gt htpos) ht0
      subst t
      rw [max_eq_left le_rfl]
      rw [hasDerivAt_iff_tendsto_slope]
      have hbound : ∀ᶠ s : ℝ in 𝓝[≠] 0, ‖slope phi 0 s‖ ≤ ‖s‖ / 2 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hmax : |max s 0| ≤ |s| := by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (le_abs_self s) (abs_nonneg s)
        have hsq : |max s 0| ^ 2 ≤ |s| ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hmax 2
        have hs0 : 0 < |s| := abs_pos.mpr hs
        have heq : slope phi 0 s = (max s 0) ^ 2 / (2 * s) := by
          rw [slope_def_field]
          simp [phi]
          field_simp [hs]
        rw [heq]
        simp only [norm_div, norm_pow, norm_mul, Real.norm_eq_abs]
        rw [show |(2 : ℝ)| = 2 by norm_num]
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * |s|)]
        nlinarith [hsq, abs_nonneg s]
      have hlim : Tendsto (fun s : ℝ => ‖s‖ / 2) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => ‖s‖) (𝓝[≠] 0) (𝓝 0) :=
          tendsto_norm_zero.mono_left nhdsWithin_le_nhds
        simpa using h1.div_const 2
      exact squeeze_zero_norm' hbound hlim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma phi_gradient {g : E → ℝ} {dg : E → E} (hg : ∀ x, HasGradientAt g (dg x) x) (x : E) :
    HasGradientAt (fun y => phi (g y)) ((max (g x) 0) • dg x) x := by
  have hcomp := (phi_deriv (g x)).hasFDerivAt.comp x (hg x).hasFDerivAt
  have hgrad := hcomp.hasGradientAt
  let c : ℝ := max (g x) 0
  have hgd : (InnerProductSpace.toDual ℝ E).symm
      (ContinuousLinearMap.toSpanSingleton ℝ c ∘SL (InnerProductSpace.toDual ℝ E) (dg x)) =
        c • dg x := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v
    simp [ContinuousLinearMap.comp_apply]
    ring
  convert hgrad using 1
  · ext y
    rfl
  · exact hgd.symm

noncomputable def objective (p : Params) (I : (p.E → ℝ) × (p.E → ℝ)) : p.E → ℝ :=
  I.1 + fun x => penaltyCoefficient p • phi (I.2 x)

noncomputable def objectiveGradient (p : Params) (I : (p.E → ℝ) × (p.E → ℝ))
    (x : p.E) : p.E :=
  gradient I.1 x + (penaltyCoefficient p * max (I.2 x) 0) • gradient I.2 x

lemma hasGradientAt_objective (p : Params) (I : (p.E → ℝ) × (p.E → ℝ))
    (h1 : ∀ x, HasGradientAt I.1 (gradient I.1 x) x)
    (h2 : ∀ x, HasGradientAt I.2 (gradient I.2 x) x) (x : p.E) :
    HasGradientAt (objective p I) (objectiveGradient p I x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hphi := phi_gradient (g := I.2) (dg := fun y => gradient I.2 y) h2 x
  have h := (h1 x).hasFDerivAt.add
    (hphi.hasFDerivAt.const_smul (penaltyCoefficient p))
  convert h using 1
  · ext v
    simp [objective, smul_eq_mul]
  · ext v
    dsimp [objectiveGradient]
    simp [inner_add_left, inner_smul_left]
    ring

omit [CompleteSpace E] in
lemma convexOn_phi_comp (I2 : E → ℝ) (h2 : ConvexOn ℝ Set.univ I2) :
    ConvexOn ℝ Set.univ (fun x => phi (I2 x)) := by
  have hmax : ConvexOn ℝ Set.univ (fun x => max (I2 x) 0) :=
    h2.sup (convexOn_const 0 convex_univ)
  have hsq : ConvexOn ℝ Set.univ (fun x => (max (I2 x) 0) ^ 2) :=
    hmax.pow (fun x _ => le_max_right _ _) 2
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  simpa [phi, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsq.smul hhalf

lemma convexOn_objective (p : Params) (I : (p.E → ℝ) × (p.E → ℝ))
    (hε : 0 < p.ε) (h1 : ConvexOn ℝ Set.univ I.1) (h2 : ConvexOn ℝ Set.univ I.2) :
    ConvexOn ℝ Set.univ (objective p I) := by
  have hphi := convexOn_phi_comp (E := p.E) I.2 h2
  have hcoef : 0 ≤ penaltyCoefficient p := by
    dsimp [penaltyCoefficient]
    positivity
  have hsm := hphi.smul hcoef
  have hadd := h1.add hsm
  convert hadd using 1
  rfl

lemma objective_min (p : Params) (I : (p.E → ℝ) × (p.E → ℝ)) {xstar : p.E}
    (hε : 0 < p.ε) (hmin : IsMinOn I.1 Set.univ xstar) (hfeas : I.2 xstar ≤ 0) :
    IsMinOn (objective p I) Set.univ xstar ∧ objective p I xstar = I.1 xstar := by
  constructor
  · rw [isMinOn_iff] at hmin ⊢
    intro x hx
    have h1 : I.1 xstar ≤ I.1 x := hmin x hx
    have h2 : objective p I xstar = I.1 xstar := by
      simp [objective, phi, max_eq_right hfeas]
    have h3 : 0 ≤ penaltyCoefficient p • phi (I.2 x) := by
      apply smul_nonneg
      · dsimp [penaltyCoefficient]; positivity
      · dsimp [phi]; positivity
    rw [h2]
    exact h1.trans (le_add_of_nonneg_right h3)
  · simp [objective, phi, max_eq_right hfeas]

lemma objective_gradient_lipschitz (p : Params) (I : (p.E → ℝ) × (p.E → ℝ))
    (hL : 0 < p.L) (hε : 0 < p.ε)
    (h1lip : ∀ x y, ‖gradient I.1 x - gradient I.1 y‖ ≤ p.L * ‖x - y‖)
    (h2lip : ∀ x y, ‖gradient I.2 x - gradient I.2 y‖ ≤ ‖x - y‖)
    (h2bound : ∀ x, ‖gradient I.2 x‖ ≤ 1)
    (h2val : ∀ x y, |I.2 x - I.2 y| ≤ ‖x - y‖)
    (h2global : ∀ x, |I.2 x| ≤ p.L) :
    ∀ x y, ‖objectiveGradient p I x - objectiveGradient p I y‖ ≤
      penaltySmoothness p * ‖x - y‖ := by
  intro x y
  let lam := penaltyCoefficient p
  have hlam : 0 ≤ lam := by
    dsimp [lam, penaltyCoefficient]
    positivity
  have hval : |max (I.2 x) 0 - max (I.2 y) 0| ≤ ‖x - y‖ := by
    calc
      |max (I.2 x) 0 - max (I.2 y) 0| ≤ |I.2 x - I.2 y| :=
        abs_max_sub_max_le_abs _ _ 0
      _ ≤ ‖x - y‖ := h2val x y
  have hboundx : ‖gradient I.2 x‖ ≤ 1 := h2bound x
  have hboundygrad : ‖gradient I.2 y‖ ≤ 1 := h2bound y
  have hxabs : |max (I.2 x) 0| ≤ p.L := by
    calc
      |max (I.2 x) 0| ≤ |I.2 x| := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
      _ ≤ p.L := h2global x
  have hLip2 : ‖gradient I.2 x - gradient I.2 y‖ ≤ ‖x - y‖ := h2lip x y
  have hLip1 : ‖gradient I.1 x - gradient I.1 y‖ ≤ p.L * ‖x - y‖ := h1lip x y
  have hpen : ‖(lam * max (I.2 x) 0) • gradient I.2 x -
      (lam * max (I.2 y) 0) • gradient I.2 y‖ ≤
      lam * (1 + p.L) * ‖x - y‖ := by
    have he : (lam * max (I.2 x) 0) • gradient I.2 x -
        (lam * max (I.2 y) 0) • gradient I.2 y =
        (lam * max (I.2 x) 0) • (gradient I.2 x - gradient I.2 y) +
        (lam * (max (I.2 x) 0 - max (I.2 y) 0)) • gradient I.2 y := by
      module
    rw [he]
    have hterm1 : ‖(lam * max (I.2 x) 0) • (gradient I.2 x - gradient I.2 y)‖ ≤
        (lam * p.L) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlam]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hxabs hlam) hLip2
        (norm_nonneg _) (by positivity)
    have hterm2 : ‖(lam * (max (I.2 x) 0 - max (I.2 y) 0)) • gradient I.2 y‖ ≤
        lam * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlam]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hval hlam) hboundygrad
        (norm_nonneg _) (by positivity)
      simpa using h
    calc
      _ ≤ ‖(lam * max (I.2 x) 0) • (gradient I.2 x - gradient I.2 y)‖ +
          ‖(lam * (max (I.2 x) 0 - max (I.2 y) 0)) • gradient I.2 y‖ :=
        norm_add_le _ _
      _ ≤ (lam * p.L) * ‖x - y‖ + lam * ‖x - y‖ := add_le_add hterm1 hterm2
      _ = lam * (1 + p.L) * ‖x - y‖ := by ring
  have hsum : ‖objectiveGradient p I x - objectiveGradient p I y‖ ≤
      ‖gradient I.1 x - gradient I.1 y‖ +
        ‖(lam * max (I.2 x) 0) • gradient I.2 x -
          (lam * max (I.2 y) 0) • gradient I.2 y‖ := by
    dsimp [objectiveGradient, lam]
    have he : gradient I.1 x + (penaltyCoefficient p * max (I.2 x) 0) • gradient I.2 x -
        (gradient I.1 y + (penaltyCoefficient p * max (I.2 y) 0) • gradient I.2 y) =
        (gradient I.1 x - gradient I.1 y) +
        ((penaltyCoefficient p * max (I.2 x) 0) • gradient I.2 x -
          (penaltyCoefficient p * max (I.2 y) 0) • gradient I.2 y) := by
      module
    rw [he]
    exact norm_add_le _ _
  calc
    _ ≤ ‖gradient I.1 x - gradient I.1 y‖ +
        ‖(lam * max (I.2 x) 0) • gradient I.2 x -
          (lam * max (I.2 y) 0) • gradient I.2 y‖ := hsum
    _ ≤ p.L * ‖x - y‖ + lam * (1 + p.L) * ‖x - y‖ := by
      gcongr
    _ = penaltySmoothness p * ‖x - y‖ := by
      dsimp [penaltySmoothness, lam]
      ring

lemma penaltyCoefficient_pos (p : Params) (hε : 0 < p.ε) : 0 < penaltyCoefficient p := by
  dsimp [penaltyCoefficient]
  positivity

lemma penaltySmoothness_pos (p : Params) (hL : 0 < p.L) (hε : 0 < p.ε) :
    0 < penaltySmoothness p := by
  dsimp [penaltySmoothness]
  have := penaltyCoefficient_pos p hε
  nlinarith

lemma execute_algorithm (p : Params) (I : (p.E → ℝ) × (p.E → ℝ))
    (O : Oracle p.E (p.E × p.E × ℝ) 1)
    (hO : ∀ history (q : Fin 1 × p.E) seed,
      O.answer history q seed = (gradient I.1 q.2, gradient I.2 q.2, I.2 q.2))
    (K : ℕ) (seed : (algorithm p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    execute O (algorithm p) (fun _ => K) seed ξ =
      (fun x => x - stepSize p • objectiveGradient p I x)^[K] p.x0 := by
  let f := fun x => x - stepSize p • objectiveGradient p I x
  rw [execute_indexed_of_answer O (algorithm p) K seed ξ
    (fun _ q => (gradient I.1 q.2, gradient I.2 q.2, I.2 q.2))
    (fun history q => hO history q (ξ history.length))]
  simp only [algorithm]
  have hstep : (fun sc : p.E × ℕ =>
      (sc.1 - stepSize p • penaltyGradient p
        (gradient I.1 sc.1, gradient I.2 sc.1, I.2 sc.1), sc.2 + 1)) =
      fun sc : p.E × ℕ => (f sc.1, sc.2 + 1) := by
    funext sc
    simp [penaltyGradient, objectiveGradient, f, smul_add, smul_smul]
  rw [hstep]
  have hiter : ∀ n, ((fun sc : p.E × ℕ => (f sc.1, sc.2 + 1))^[n] (p.x0, 0)) =
      (f^[n] p.x0, n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        simp [Function.iterate_succ_apply']
  rw [hiter]

lemma penalty_gap_decomp (p : Params) (I : (p.E → ℝ) × (p.E → ℝ))
    (hε : 0 < p.ε) {x xstar : p.E}
    (hmin : I.1 xstar ≤ I.1 x)
    (hgap : objective p I x - I.1 xstar ≤ p.ε) :
    I.1 x - I.1 xstar ≤ p.ε ∧ I.2 x ≤ p.ε := by
  have hcoef : 0 < penaltyCoefficient p := penaltyCoefficient_pos p hε
  have hnonneg : 0 ≤ penaltyCoefficient p • phi (I.2 x) := by
    apply smul_nonneg hcoef.le
    dsimp [phi]
    positivity
  have hobj : objective p I x = I.1 x + penaltyCoefficient p • phi (I.2 x) := rfl
  have hfgap : I.1 x - I.1 xstar ≤ p.ε := by
    rw [hobj] at hgap
    linarith
  have hpen : penaltyCoefficient p • phi (I.2 x) ≤ p.ε := by
    rw [hobj] at hgap
    linarith
  have hpen' : (2 / p.ε) * phi (I.2 x) ≤ p.ε := by
    simpa [penaltyCoefficient, smul_eq_mul] using hpen
  have hmul : 2 * phi (I.2 x) ≤ p.ε ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hpen' hε.le
    field_simp at h
    linarith
  have hsq : (max (I.2 x) 0) ^ 2 ≤ p.ε ^ 2 := by
    dsimp [phi] at hmul
    nlinarith
  have hmaxle : max (I.2 x) 0 ≤ p.ε := by
    have habs : |max (I.2 x) 0| ≤ |p.ε| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (le_max_right _ _), abs_of_nonneg hε.le] at habs
  exact ⟨hfgap, le_trans (le_max_left _ _) hmaxle⟩

lemma gd_penalty_accuracy (p : Params) (I : (p.E → ℝ) × (p.E → ℝ))
    (hL : 0 < p.L) (hR : 0 ≤ p.R) (hε : 0 < p.ε)
    (hconv1 : ConvexOn ℝ Set.univ I.1) (hconv2 : ConvexOn ℝ Set.univ I.2)
    (hg1 : ∀ x, HasGradientAt I.1 (gradient I.1 x) x)
    (hg2 : ∀ x, HasGradientAt I.2 (gradient I.2 x) x)
    (hlip1 : ∀ x y, ‖gradient I.1 x - gradient I.1 y‖ ≤ p.L * ‖x - y‖)
    (hlip2 : ∀ x y, ‖gradient I.2 x - gradient I.2 y‖ ≤ ‖x - y‖)
    (hgrad2 : ∀ x, ‖gradient I.2 x‖ ≤ 1)
    (hval2 : ∀ x y, |I.2 x - I.2 y| ≤ ‖x - y‖)
    (hglobal : ∀ x, |I.2 x| ≤ p.L)
    {xstar : p.E} (hmin : IsMinOn I.1 Set.univ xstar) (hfeas : I.2 xstar ≤ 0)
    (hdist : ‖p.x0 - xstar‖ ≤ p.R) {K : ℕ}
    (hbudget : max 1 ⌈penaltySmoothness p * p.R ^ 2 / (2 * p.ε)⌉₊ ≤ K) :
    I.1 ((fun x => x - stepSize p • objectiveGradient p I x)^[K] p.x0) - I.1 xstar ≤ p.ε ∧
      I.2 ((fun x => x - stepSize p • objectiveGradient p I x)^[K] p.x0) ≤ p.ε := by
  have hF : 0 < penaltySmoothness p := penaltySmoothness_pos p hL hε
  have hconv := convexOn_objective p I hε hconv1 hconv2
  have hgrad := hasGradientAt_objective p I hg1 hg2
  have hlip := objective_gradient_lipschitz p I hL hε hlip1 hlip2 hgrad2 hval2 hglobal
  have hacc := OracleTemplate.Gradient.gd_accuracy (objective p I) (objectiveGradient p I)
    (penaltySmoothness p) p.R p.ε p.x0 xstar hF hR hε hconv hgrad hlip hdist K hbudget
  have hvalmin : objective p I xstar = I.1 xstar := (objective_min p I hε hmin hfeas).2
  have hacc' : objective p I
      ((fun x => x - stepSize p • objectiveGradient p I x)^[K] p.x0) - objective p I xstar ≤ p.ε := by
    rw [OracleTemplate.Gradient.execute_gd] at hacc
    simpa [stepSize] using hacc
  have hgap : objective p I ((fun x => x - stepSize p • objectiveGradient p I x)^[K] p.x0) -
      I.1 xstar ≤ p.ε := by
    rw [← hvalmin]
    exact hacc'
  exact penalty_gap_decomp p I hε ((isMinOn_iff.mp hmin) _ (Set.mem_univ _)) hgap

end OracleTemplate.FunctionalConstraintConvex
