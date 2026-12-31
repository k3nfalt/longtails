import LongTails.Proofs.PowerMarginReveal

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginEnvelope

open EuclideanGridNet PowerMarginMatrix PowerMarginWindows PowerMarginResidual PowerMarginShell
open PowerMarginHistory PowerMarginMistakes PowerMarginReveal
open SymmetricReverseFisherGaussian SubGaussianNetProbability

variable {n : ℕ} {I : Type*} [Fintype I]
    {W : Point n →L[ℝ] Point n} {r : ℝ} {s : State n}

noncomputable def value (a : I → Point n) (τ η : ℝ) (U : I → ℝ) (s : State n) (g : Point n) :=
  univ.sup' (univ_nonempty (α := Option I)) fun i => i.elim 0 fun j =>
    if ‖s.v g-a j‖ < τ then exp (-(8/η^2)*‖s.v g-s.m‖^2) * U j else 0

variable (a : I → Point n) (τ η : ℝ) (U : I → ℝ)

lemma nonneg (s : State n) (g : Point n) : 0 ≤ value a τ η U s g :=
  le_sup' (fun i : Option I => i.elim 0 fun j => if ‖s.v g-a j‖ < τ then
    exp (-(8/η^2)*‖s.v g-s.m‖^2) * U j else 0) (mem_univ none)

lemma below (s : State n) (g : Point n) {i : I} (hi : ‖s.v g-a i‖ < τ) :
    exp (-(8/η^2)*‖s.v g-s.m‖^2) * U i ≤ value a τ η U s g := by
  unfold value
  apply le_trans _ (le_sup' _ (mem_univ (some i)))
  simp only [Option.elim_some,ite_eq_left hi,le_refl]

lemma above (s : State n) (g : Point n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖s.v g-a i‖ < τ → exp (-(8/η^2)*‖s.v g-s.m‖^2) * U i ≤ c) :
    value a τ η U s g ≤ c := by
  unfold value
  apply sup'_le
  rintro (_|i) _
  · exact hc
  simp only [Option.elim_some]
  split
  · exact h i ‹_›
  · exact hc

lemma integral_continuous (hs : Continuous s.v) : Integrable (value a τ η U s) (stdGaussian (Point n)) := by
  have hm : Measurable (value a τ η U s) := by
    let f (i : Option I) (g : Point n) := i.elim 0 fun j =>
      if ‖s.v g-a j‖ < τ then exp (-(8/η^2)*‖s.v g-s.m‖^2) * U j else 0
    have he : value a τ η U s = univ.sup' univ_nonempty f := by
      funext g
      rw [Finset.sup'_apply]
      rfl
    rw [he]
    apply Finset.measurable_sup'
    rintro (_|i) _
    · exact measurable_const
    simp only [f,Option.elim_some]
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ i, |U i|) (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg _ _ _ _ _ _)]
  refine above _ _ _ _ _ _ (sum_nonneg fun _ _ => abs_nonneg _) (fun i _ => ?_)
  have he : exp (-(8/η^2)*‖s.v g-s.m‖^2) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans
    ((mul_le_of_le_one_left (abs_nonneg _) he).trans (single_le_sum (f := fun i => |U i|) (fun _ _ => abs_nonneg _) (mem_univ i)))

lemma integrable (hs : Valid W r s) : Integrable (value a τ η U s) (stdGaussian (Point n)) :=
  integral_continuous a τ η U hs.cont

noncomputable def cost (a : I → Point n) (τ η : ℝ) (U : I → ℝ) (s : State n) :=
  ∫ g, value a τ η U s g ∂stdGaussian (Point n)

lemma open_dim (hs : Valid W r s) {x : Point n × Point n} (hx : hits W r x) (hr : 0 < r)
    (hl : 16*r ≤ ‖s.R x.1‖) (hn : 0 < n) (hu : ∀ i, 0 ≤ U i) {c : ℝ}
    (h : ∀ y, cost a τ η U (reveal s x y) ≤ exp (c+n*‖(reveal s x y).z‖^2)) :
    cost a τ η U s ≤ 2 * exp (c+n*‖s.z‖^2) := by
  let u := unit (s.R x.1)
  have he : ‖u‖ = 1 := (unit_facts hs.proj (show 0 < ‖s.R x.1‖ by linarith)).1
  let P := stdGaussian (Point n)
  let f := value a τ η U s
  have hi : Integrable f P := integrable _ _ _ _ hs
  have hm : Measurable (redraw u) := by unfold redraw; fun_prop
  have hp := redraw_map u he
  have hi' : Integrable f ((P.prod P).map (redraw u)) := by rw [hp]; exact hi
  have hi₂ : Integrable (fun z => f (redraw u z)) (P.prod P) :=
    hi'.comp_measurable hm
  have hi₃ := integral_map (μ := P.prod P) hm.aemeasurable hi'.aestronglyMeasurable
  change (∫ g, f g ∂stdGaussian (Point n)) ≤ _
  rw [hp] at hi₃
  rw [hi₃,integral_prod_symm _ hi₂]
  let G (y : Point n) := exp (⟪u,y⟫^2/4)
  have hg := gaussian_projection u
  rw [he,one_pow,Real.toNNReal_one] at hg
  have hQ := OracleTemplate.GaussianVariational.gaussian_exp_quarter
  have hiG : Integrable G P ∧ (∫ y, G y ∂P) = √2 := by
    have hgm : Measurable (fun y => ⟪u,y⟫) := by fun_prop
    rw [← hg] at hQ
    exact ⟨hQ.1.comp_measurable hgm,(integral_map hgm.aemeasurable hQ.1.aestronglyMeasurable).symm.trans hQ.2⟩
  refine le_trans (integral_mono hi₂.integral_prod_right
    (hiG.1.mul_const (exp (c+n*‖s.z‖^2))) ?_) ?_
  swap
  · rw [integral_mul_const,hiG.2]
    exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by positivity)
  intro y
  obtain ⟨hv,hz,hv'⟩ := reveal_valid hs hx hr hl y
  have hv₂ : Integrable (fun g => f (redraw u (g,y))) P := by
    let b := {reveal s x y with m := s.m}
    have hv₃ : Continuous b.v := hv.cont
    exact integral_continuous a τ η U (s := b) hv₃
  refine le_trans (integral_mono hv₂ (integrable a τ η U hv) ?_) ((h y).trans_eq ?_)
  swap
  · change _ = G y * _
    rw [hz,show n * (‖s.z‖^2 + (width n * ⟪y,unit (s.R x.1)⟫)^2) =
      n * ‖s.z‖^2 + ⟪u,y⟫^2/4 by
        rw [mul_add,real_inner_comm u y,width,mul_pow,inv_pow,mul_pow,sq_sqrt (by positivity)]
        field_simp; ring]
    unfold G
    rw [← exp_add]
    congr 1
    ring
  intro g
  apply above _ _ _ _ _ _ (nonneg _ _ _ _ _ _)
  intro i hit
  refine le_trans ?_ (below a τ η U (reveal s x y) g (i := i) hit)
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (hv' g) (neg_nonpos.mpr (by positivity)))) (hu i)

lemma endpoint (hs : Valid W r s) (hτ : τ ≤ 1/64) (hn : 0 < n)
    (x : Point n) (hx : ‖x‖ ≤ 1)
    (h : ∀ i, U i ≤ 1 ∧ (0 < U i → 1/16 ≤ ⟪x,a i⟫)) :
    cost a τ η U s ≤ exp (-(n:ℝ)/1024+n*‖s.z‖^2) := by
  let t := √n/32
  have hg : HasSubgaussianMGF (fun g => ⟪s.R x,g⟫) 1 (stdGaussian (Point n)) := by
    change HasSubgaussianMGF (innerSL ℝ (s.R x)) 1 (stdGaussian (Point n))
    apply CovarianceAcceleratedGaussian.gaussian_dual_subgaussian
    rw [innerSL_apply_norm]
    simpa using pow_le_one₀ (norm_nonneg _) ((projection_le hs x).trans hx) (n := 2)
  let c := -(n:ℝ)/512+n*‖s.z‖^2
  refine le_trans (integral_mono (integrable a τ η U hs) ((hg.integrable_exp_mul t).const_mul (exp c)) ?_) ?_
  · intro g
    change _ ≤ exp c * exp (t*⟪s.R x,g⟫)
    rw [← exp_add]
    apply above _ _ _ _ _ _ (exp_pos _).le
    intro i hi
    rcases le_or_gt (U i) 0 with h'|h'
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h') (exp_pos _).le
    refine le_trans (mul_le_of_le_one_right (exp_pos _).le (h i).1) ?_
    apply exp_le_exp.mpr
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    have hu := (real_inner_le_norm (a i-s.v g) x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ((norm_sub_rev _ _).le.trans (hi.le.trans hτ)))
    rw [inner_sub_left,hs.value,real_inner_comm x (a i),real_inner_comm (s.R x) g] at hu
    have hz := (real_inner_le_norm s.z x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
    have hb : (n:ℝ)/16 * (width n * ⟪s.R x,g⟫) = t * ⟪s.R x,g⟫ := by
      unfold width t
      field_simp
      rw [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]; ring
    rw [← hb]
    unfold c
    nlinarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left ((h i).2 h') (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (‖s.z‖-1/32))]
  · rw [integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (hg.mgf_le t) (exp_pos _).le) ?_
    rw [← exp_add,exp_le_exp]
    simp only [t,c,div_pow,sq_sqrt (Nat.cast_nonneg (α := ℝ) n),NNReal.coe_one]
    linarith

open DuelingBinaryTesting

lemma cost_mix (hs : Valid W r s) {p : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4))
    (V : I → ℝ) {c : ℝ} (hu : cost a τ η U s ≤ c) (hv : cost a τ η V s ≤ c) :
    cost a τ η (fun i => mix p (U i) (V i)) s ≤ c := by
  have hp₀ : 0 ≤ p := by linarith only [hp.1]
  have hp₁ : 0 ≤ 1-p := by linarith only [hp.2]
  have hi := (integrable a τ η U hs).const_mul p
  have hj := (integrable a τ η V hs).const_mul (1-p)
  refine le_trans (integral_mono (integrable _ _ _ _ hs) (hi.add hj) ?_) ?_
  · intro g
    refine above _ _ _ _ _ _ (add_nonneg (mul_nonneg hp₀ (nonneg _ _ _ _ _ _))
      (mul_nonneg hp₁ (nonneg _ _ _ _ _ _))) (fun i h => ?_)
    unfold mix
    rw [mul_add,mul_left_comm _ p,mul_left_comm _ (1-p)]
    exact add_le_add (mul_le_mul_of_nonneg_left (below _ _ _ _ _ _ h) hp₀)
      (mul_le_mul_of_nonneg_left (below _ _ _ _ _ _ h) hp₁)
  · simp only [Pi.add_apply]
    rw [integral_add hi hj,integral_const_mul,integral_const_mul]
    unfold cost at hu hv
    linarith only [mul_le_mul_of_nonneg_left hu hp₀,mul_le_mul_of_nonneg_left hv hp₁]

lemma long_bound (hs : Valid W r s) {x : Point n × Point n} (hx : hits W r x) (hr : 0 < r)
    (hl : 16*r ≤ ‖s.R x.1‖) (hn : 0 < n) {μ : ℝ} (hμ : 0 ≤ μ)
    (V Z : I → ℝ) (hz : ∀ i, 0 ≤ Z i)
    (hd : ∀ i, (1+4*μ)*U i ≤ (1+min μ 8)*(V i + 4*μ*Z i))
    {c : ℝ} (hv : cost a τ η V s ≤ exp (c+n*‖s.z‖^2))
    (h : ∀ y, cost a τ η Z (reveal s x y) ≤ exp (c-8+n*‖(reveal s x y).z‖^2)) :
    cost a τ η U s ≤ exp (c+n*‖s.z‖^2) := by
  have hm := open_dim a τ η Z hs hx hr hl hn hz h
  let w := (1+min μ 8)/(1+4*μ)
  have hw : 0 ≤ w := by unfold w; positivity
  have hi := integrable a τ η V hs
  have hj := (integrable a τ η Z hs).const_mul (4*μ)
  refine le_trans (integral_mono (integrable _ _ _ _ hs) ((hi.add hj).const_mul w) ?_) ?_
  · intro g
    refine above _ _ _ _ _ _ (mul_nonneg hw (add_nonneg (nonneg _ _ _ _ _ _)
      (mul_nonneg (by positivity) (nonneg _ _ _ _ _ _)))) (fun i h' => ?_)
    have hb : U i ≤ w*(V i + 4*μ*Z i) := by
      unfold w
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      exact hd i
    refine le_trans (mul_le_mul_of_nonneg_left hb (exp_pos _).le) ?_
    rw [mul_left_comm _ w,mul_add,mul_left_comm _ (4*μ)]
    exact mul_le_mul_of_nonneg_left (add_le_add (below _ _ _ _ _ _ h')
      (mul_le_mul_of_nonneg_left (below _ _ _ _ _ _ h') (by positivity))) hw
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hi hj,integral_const_mul]
    unfold cost at hv hm
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hv
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*μ))) hw) ?_
    rw [show c-8+n*‖s.z‖^2 = c+n*‖s.z‖^2 + -8 by ring,exp_add _ (-8)]
    have he : exp (-8) ≤ 1/128 := by
      rw [exp_neg,inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      rw [show (8:ℝ) = ↑(8:ℕ)*1 by norm_num,exp_nat_mul]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8)
    have hh : w*(1+8*μ*exp (-8)) ≤ 1 := by
      unfold w
      rw [div_mul_eq_mul_div,div_le_one (by positivity)]
      nlinarith only [min_le_left μ 8, mul_le_mul_of_nonneg_left (min_le_right μ 8)
        (by positivity : 0 ≤ μ * exp (-8)),mul_le_mul_of_nonneg_left he hμ,hμ]
    linarith only [mul_le_mul_of_nonneg_right hh (exp_pos (c+n*‖s.z‖^2)).le]

lemma short_bound (hs : Valid W r s) {δ : ℝ} (hη : 0 < η)
    (V : I → ℝ) (hv : ∀ i, 0 ≤ V i)
    (x : Bool → Point n) (e : I → ℝ)
    (hu : ∀ i, U i ≤ (1+8*(e i)^2)*V i)
    (hh : ∀ i g, ‖s.v g-a i‖ < τ → δ < |e i| →
      ∃ j b t, 1 ≤ t ∧ |e i| ≤ δ*t ∧
        ‖s.v g-(move s (x j) (shift η b)).m‖^2 + t*η^2 ≤ ‖s.v g-s.m‖^2)
    {c : ℝ} (hc : 0 ≤ c) (h₀ : cost a τ η V s ≤ c)
    (h : ∀ j b, cost a τ η V (move s (x j) (shift η b)) ≤ c) :
    cost a τ η U s ≤ exp (12*δ^2) * c := by
  let next := fun i : Bool × Bool => move s (x i.1) (shift η i.2)
  let F (j) := value a τ η V (next j)
  have hF (j) : Integrable (F j) (stdGaussian (Point n)) :=
    integrable a τ η V (move_valid hs _ _)
  have hi := (integrable a τ η V hs).const_mul (1+8*δ^2)
  have hj := (integrable_finsetSum univ fun j _ => hF j).const_mul (δ^2)
  refine le_trans (integral_mono (integrable _ _ _ _ hs) (hi.add hj) ?_) ?_
  · intro g
    let B := fun t : State n => -(8/η^2)*‖s.v g-t.m‖^2
    have hf (j) (_ : j ∈ univ) : 0 ≤ F j g := nonneg _ _ _ _ _ _
    have hsum := sum_nonneg hf
    change _ ≤ (1+8*δ^2)*value a τ η V s g + δ^2 * ∑ j, F j g
    refine above _ _ _ _ _ _ (add_nonneg (mul_nonneg (by positivity) (nonneg _ _ _ _ _ _))
      (mul_nonneg (sq_nonneg _) hsum)) (fun i h' => ?_)
    have hbase := below a τ η V s g h'
    refine le_trans (mul_le_mul_of_nonneg_left (hu i) (exp_pos _).le) ?_
    rcases le_or_gt |e i| δ with he|he
    · rw [mul_left_comm]
      have ht := pow_le_pow_left₀ (abs_nonneg _) he 2
      rw [sq_abs] at ht
      exact le_add_of_le_of_nonneg (mul_le_mul (by gcongr) hbase
        (mul_nonneg (exp_pos _).le (hv i)) (by positivity)) (mul_nonneg (sq_nonneg _) hsum)
    obtain ⟨j,b,t,ht,he',hv'⟩ := hh i g h' he
    have hp : 8*(e i)^2 ≤ δ^2 * exp (B (next (j,b)) - B s) := by
      apply PowerMarginPrediction.pay ht he'
      have hh' := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 8/η^2)
      rw [mul_add,show 8/η^2*(t*η^2) = 8*t by field_simp] at hh'
      unfold B next
      linarith only [hh']
    have hm : exp (B s)*(8*(e i)^2) ≤ δ^2 * exp (B (next (j,b))) := by
      refine le_trans (mul_le_mul_of_nonneg_left hp (exp_pos _).le) ?_
      rw [mul_left_comm,← exp_add,add_sub_cancel]
    have h₁ : exp (B (next (j,b))) * V i ≤ ∑ j, F j g :=
      (below a τ η V (next (j,b)) g (i := i) h').trans (single_le_sum hf (mem_univ _))
    have h₂ := (mul_le_mul_of_nonneg_left h₁ (sq_nonneg δ))
    have h₃ := mul_le_mul_of_nonneg_right hm (hv i)
    have h₄ := le_mul_of_one_le_left (nonneg a τ η V s g) (show 1 ≤ 1+8*δ^2 by nlinarith)
    change exp (B s)*_ ≤ _
    change exp (B s)*_ ≤ _ at hbase
    linarith only [h₂,h₃,hbase,h₄]
  · simp only [Pi.add_apply]
    rw [integral_add hi hj,integral_const_mul,integral_const_mul,integral_finsetSum _ (fun j _ => hF j)]
    have hsum : (∑ j, ∫ g, F j g ∂stdGaussian (Point n)) ≤ 4*c := by
      simpa using sum_le_sum (s := univ) (fun j _ =>
        show (∫ g, F j g ∂stdGaussian (Point n)) ≤ c from h j.1 j.2)
    unfold cost at h₀
    linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 1+8*δ^2),
      mul_le_mul_of_nonneg_left hsum (sq_nonneg δ),mul_le_mul_of_nonneg_right (add_one_le_exp (12*δ^2)) hc]

end LongTails.Proofs.PowerMarginEnvelope
