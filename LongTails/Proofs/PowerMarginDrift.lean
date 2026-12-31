import LongTails.Proofs.PowerMarginFibre

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginDrift

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginResponse

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  (F : Forest n E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma past (i : Fin n) : Past (i.val+1) (F.mark i) := by
  intro t u h
  have he := h.mono (Nat.le_succ i.val)
  unfold Forest.mark Forest.gap
  rw [h i (by omega),F.hv i t u he,F.hb i t u he]

lemma nice (i : Fin n) : Nice (F.mark i) := by
  intro t
  have hp : Continuous (grade F.m (polarity (t i))) :=
    continuous_iff_continuousAt.mpr fun x => (grade_diff F.m (polar _) x).continuousAt
  have hc : Continuous (F.mark i t) := hp.comp (show Continuous (F.gap i t) by
    unfold Forest.gap; fun_prop)
  have hγ := F.m.hγ
  refine MemLp.of_bound hc.aestronglyMeasurable
    (6*(F.m.δ*(F.m.γ^2)^(-F.m.a))) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (grade_bound F.m (polar (t i)) _).trans ?_
  have := F.m.hδ
  unfold mag PowerMarginRegular.scale
  gcongr 6*(F.m.δ*?_)
  exact rpow_le_rpow_of_nonpos (sq_pos_of_pos hγ) (le_add_of_nonneg_left (sq_nonneg _))
    (neg_nonpos.mpr F.m.ha)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma center (i : Fin n) (x : E) {b : Tape n → ℝ} (hb : Past i b) :
    ∑ t, F.likelihood (i.val+1) t x * (F.mark i t x*b t) = 0 := by
  let g (t : Tape n) (z : Bool) := grade F.m (polarity z) (F.gap i t x)*b t
  have hg : Past i g := by
    intro t u h
    unfold g Forest.gap
    rw [hb _ _ h,F.hv _ _ _ h,F.hb _ _ _ h]
  change ∑ t, (F.trial x).mass (i.val+1) t * g t (t i) = 0
  rw [(F.trial x).mean i g hg]
  apply sum_eq_zero
  intro t _
  have he := cancel F.m (F.gap i t x)
  simp only [Forest.trial,g,polarity,ite_true,ite_false,Bool.false_eq_true,
    ← mul_assoc,← add_mul,he,zero_mul,mul_zero]

noncomputable def shock (i : Fin n) (b : Tape n → V) (t : Tape n) (x : E) :=
  F.mark i t x • b t

lemma shock_nice (i : Fin n) (b : Tape n → V) : Nice (shock F i b) :=
  fun t => ((nice F i t).const_smul ‖b t‖).mono
    ((nice F i t).aestronglyMeasurable.smul aestronglyMeasurable_const)
    (ae_of_all _ fun x => by simp [shock,norm_smul,mul_comm])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma shock_past (i : Fin n) {b : Tape n → V} (hb : Past i b) :
    Past (i.val+1) (shock F i b) := by
  intro t u h
  unfold shock
  rw [past F i _ _ h,hb _ _ (h.mono (Nat.le_succ _))]

lemma uncorrelated (i : Fin n) {b : Tape n → V} (hb : Past i b)
    {q : Tape n → E → V} (hq : Nice q) (hp : Past i q) :
    ⟪pack F (shock F i b),pack F q⟫ = 0 := by
  rw [inner_at F i.isLt (shock_nice F i b) hq (shock_past F i hb)
    (hp.mono (Nat.le_succ _))]
  have hi (t : Tape n) (_ : t ∈ univ) : Integrable (fun x =>
      F.likelihood (i.val+1) t x * ⟪shock F i b t x,q t x⟫) (stdGaussian E) := by
    refine weighted F ?_ _ i.isLt _
    have hf := shock_nice F i b t
    exact (hf.norm.integrable_mul (hq t).norm).mono'
      (hf.aestronglyMeasurable.inner (hq t).aestronglyMeasurable)
      (ae_of_all _ fun x => norm_inner_le_norm _ _)
  rw [← integral_finsetSum _ hi]
  have he (x : E) : ∑ t, F.likelihood (i.val+1) t x * ⟪shock F i b t x,q t x⟫ = 0 := by
    simp only [shock,real_inner_smul_left]
    exact center F i x (b:=fun t => ⟪b t,q t x⟫) (fun t u h => by dsimp only; rw [hp _ _ h,hb _ _ h])
  simp only [he,integral_zero]

lemma variance (i : Fin n) {b : Tape n → V} (hb : Past i b)
    {B : ℝ} (hc : ∀ t, (∫ x, F.likelihood (i.val+1) t x * ‖shock F i b t x‖^2 ∂stdGaussian E) ≤
      B * ∫ x, F.likelihood i t x ∂stdGaussian E) :
    ‖pack F (shock F i b)‖^2 ≤ B := by
  rw [← real_inner_self_eq_norm_sq,inner_at F i.isLt (shock_nice F i b) (shock_nice F i b)
    (shock_past F i hb) (shock_past F i hb)]
  simp only [real_inner_self_eq_norm_sq]
  refine (sum_le_sum (fun t _ => hc t)).trans_eq ?_
  rw [← mul_sum,← integral_finsetSum _ (fun t _ => show Integrable (F.likelihood i t) (stdGaussian E) from (F.post i i.isLt.le t).int)]
  have he (x : E) : ∑ t, F.likelihood i t x = 1 := (F.trial x).total i i.isLt.le
  simp [he]

lemma charge (i : Fin n) {b : Tape n → V} (t : Tape n)
    {r C : ℝ} (hr : 0 < r) (hr' : r ≤ 4) (hc : 0 ≤ C) (hd : ‖b t‖^2 ≤ C*r)
    {l : ℕ} (hl : (1/2:ℝ)^l * 4 ≤ F.m.γ)
    (hx : r ≤ F.m.γ ∨ ∃ u, (F.post i i.isLt.le t).Calm u ∧ r ≤ ⟪F.v i t,u⟫) :
    (∫ x, F.likelihood (i.val+1) t x * ‖shock F i b t x‖^2 ∂stdGaussian E) ≤
      (72*C*(F.m.δ^2*(5+32*l))) * ∫ x, F.likelihood i t x ∂stdGaussian E := by
  let p := F.post i i.isLt.le t
  let m := F.m
  have hv := p.hazard m hr hr' (F.b i t) hl hx
  rw [mul_assoc (72*C)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity))
  let G := fun x => mag m (F.gap i t x)
  have hγ := m.hγ
  have hδ := m.hδ
  have hc' : Continuous G := by
    unfold G Forest.gap mag PowerMarginRegular.scale
    exact continuous_const.mul (Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity)))
  have hg : Integrable (fun x => r * G x ^ 2 * p.f x) (stdGaussian E) := by
    refine p.int.bdd_mul (c:=r * (m.δ*(m.γ^2)^(-m.a))^2)
      ((continuous_const.mul (hc'.pow 2)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ r*G x ^ 2)]
    gcongr r*?_ ^ 2
    · exact (hp m _).le
    unfold mag PowerMarginRegular.scale
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (sq_pos_of_pos hγ)
      (le_add_of_nonneg_left (sq_nonneg _)) (neg_nonpos.mpr m.ha)) hδ.le
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg ((F.trial x).pos _ _) (sq_nonneg _)) (hg.const_mul (72*C)) (ae_of_all _ ?_)
  intro x
  change F.likelihood _ t x * ‖F.mark i t x • b t‖^2 ≤ 72*C*(r*G x^2*p.f x)
  rw [norm_smul,Real.norm_eq_abs,mul_pow]
  have hs : |F.mark i t x| ≤ 6*G x := grade_bound m (polar _) _
  have hi : F.likelihood (i.val+1) t x ≤ 2*p.f x := by
    rw [F.change]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (by
        exact le_trans (PowerMarginLogit.possible (polar (t i)) (arg m (F.gap i t x))).2 (by norm_num)))
      (p.hn x)
  refine (mul_le_mul hi (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 2) hd
    (sq_nonneg _) (sq_nonneg _)) (by positivity) (mul_nonneg (by norm_num) (p.hn x))).trans_eq ?_
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma separated (y : Fin n → V) (C : ℝ) (hc : ∀ i, ‖y i‖^2 ≤ C)
    (ht : ∀ i j : Fin n, j < i → ⟪y i,y j⟫ = 0) : Checked y (√(n*C)) := by
  have hz (i j : Fin n) (h : i ≠ j) : ⟪y i,y j⟫ = 0 := by
    rcases lt_or_gt_of_ne h with h|h
    · rw [real_inner_comm]; exact ht _ _ h
    exact ht _ _ h
  intro u hu
  apply le_sqrt_of_sq_le
  rw [gram,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Fin n, C := by
      apply sum_le_sum
      intro i _
      rw [sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq,← sq]
        exact (mul_le_of_le_one_left (sq_nonneg _)
          (by nlinarith [sq_abs (u i),hu i,abs_nonneg (u i)])).trans (hc _)
      · intro j _ h; rw [hz i j h.symm,mul_zero]
      simp
    _ = _ := by simp

lemma martingale {b : Fin n → Tape n → V}
    (hb : ∀ i : Fin n, Past i (b i)) (C : ℝ)
    (hc : ∀ i, ‖pack F (shock F i (b i))‖^2 ≤ C) :
    Checked (fun i => pack F (shock F i (b i))) (√(n*C)) := by
  let y := fun i => pack F (shock F i (b i))
  have ht (i j : Fin n) (h : j < i) : ⟪y i,y j⟫ = 0 :=
    uncorrelated F i (hb i) (shock_nice F j _) ((shock_past F j (hb j)).mono h)
  exact separated y C hc ht

end LongTails.Proofs.PowerMarginDrift
