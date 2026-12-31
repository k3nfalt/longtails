import LongTails.Proofs.PowerMarginWalk
import LongTails.Proofs.PowerMarginQuartic

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginShine

open PowerMarginForest PowerMarginPrefix PowerMarginReserve PowerMarginFibre PowerMarginQuartic
  PowerMarginWalk

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {T : Trial n}

omit [FiniteDimensional ℝ V] in
lemma ray {C : ℝ} {D : V →ₗ[ℝ] V} (hd : D.IsSymmetric)
    (hb : ∀ x, |⟪x,D x⟫| ≤ C*‖x‖^2) (hc : 0 ≤ C) (x : V) :
    ‖D x‖ ≤ C*‖x‖ := by
  have hx (u : V) (hu : ‖u‖ = 1) : ‖D u‖ ≤ C := by
    by_cases h : D u = 0
    · simpa [h]
    let v := ‖D u‖⁻¹ • D u
    have hh := norm_pos_iff.mpr h
    have hv : ‖v‖ = 1 := by simp [v,norm_smul,h]
    have he : ⟪D u,v⟫ = ‖D u‖ := by
      rw [show v = ‖D u‖⁻¹ • D u from rfl,real_inner_smul_right,
        real_inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ hh.ne',one_mul]
    have hs : ⟪u,D v⟫ = ‖D u‖ := (hd _ _).symm.trans he
    have ht : ⟪v,D u⟫ = ‖D u‖ := (real_inner_comm _ _).trans he
    have ha := (abs_le.mp (hb (u+v))).2
    have hb' := (abs_le.mp (hb (u-v))).1
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,norm_add_sq_real,
      hu,hv,hs,ht] at ha
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real,
      hu,hv,hs,ht] at hb'
    linarith only [ha,hb']
  by_cases h : x = 0
  · simp [h]
  have hh := norm_pos_iff.mpr h
  have he := hx (‖x‖⁻¹ • x) (by simp [norm_smul,h])
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_le_iff₀ hh,mul_comm] at he
  exact he

noncomputable def stencil (P : Path T V) (t : Tape n) :=
  ∑ i : Fin n, P.sign i t • beam (P.v i t)

lemma bright (P : Path T V) {L R : ℝ} (t : Tape n)
    (hc : P.risk t ≤ exp L) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hv : ∀ i, ‖P.v i t‖ ≤ 1)
    (hf : ∀ x, (∑ i, (P.b i t)^2*⟪P.v i t,x⟫^2) ≤ R*‖x‖^2)
    (x : V) : ‖stencil P t x‖ ≤ (L+64*R)*‖x‖ := by
  refine ray ?_ ?_ (by positivity) x
  · intro u v
    simp only [stencil,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right,sym _ u v]
  intro u
  simp only [stencil,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,real_inner_smul_left,
    run,real_inner_comm _ u]
  simpa only [sq,mul_assoc,real_inner_comm _ u] using P.both t hc hv hf u

omit [FiniteDimensional ℝ V] in
lemma dull (P : Path T V) (t : Tape n) (hv : ∀ i, ‖P.v i t‖ ≤ 1)
    (hb : ∀ i, |P.b i t| ≤ 1) (x : V) : ‖stencil P t x‖ ≤ n*‖x‖ := by
  simp only [stencil,LinearMap.sum_apply,LinearMap.smul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, ‖x‖ := by
      apply sum_le_sum
      intro i _
      rw [run,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (by positivity) ((P.size i t).trans (hb i))).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (hv i)).trans
          ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv i))))
    _ = _ := by simp

lemma guarded (P : Path T V) {L R W : ℝ} (t : Tape n)
    (hw : 0 < W) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hv : ∀ i, ‖P.v i t‖ ≤ 1) (hb : ∀ i, |P.b i t| ≤ 1)
    (hf : ∀ x, (∑ i, (P.b i t)^2*⟪P.v i t,x⟫^2) ≤ R*‖x‖^2)
    (x : V) : ‖stencil P t x‖^2 ≤ (L+64*R)^2*‖x‖^2 +
      (n:ℝ)^2/W * ‖x‖^4 + (n:ℝ)^2*W/exp L * P.risk t := by
  have h := P.positive t
  rcases le_total (P.risk t) (exp L) with hz|hz
  · refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (bright P t hz hl hr hv hf x) 2) ?_
    rw [mul_pow]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (dull P t hv hb x) 2) ?_
  rw [mul_pow]
  rcases le_total (‖x‖^2) W with hx|hx
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity)) hz (exp_pos _).le (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hw,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq
    (by ring)) (sq_nonneg _)

lemma control (F : Forest n E) (P : ∀ x, Path (F.trial x) V)
    {q r : Tape n → E → V} (hq : Nice q) (hr : Nice r)
    (he : ∀ t x, r t x = stencil (P x) t (q t x))
    {L R W H : ℝ} (hw : 0 < W) (hl : 0 ≤ L) (hR : 0 ≤ R)
    (hv : ∀ x t i, ‖(P x).v i t‖ ≤ 1) (hb : ∀ x t i, |(P x).b i t| ≤ 1)
    (hf : ∀ x t u, (∑ i, ((P x).b i t)^2*⟪(P x).v i t,u⟫^2) ≤ R*‖u‖^2)
    (hi : Light F q H) :
    ‖pack F r‖^2 ≤ (L+64*R)^2*‖pack F q‖^2 +
      (n:ℝ)^2/W * H + (n:ℝ)^2*W/exp L * (2*(1+n)) := by
  let a := (L+64*R)^2
  let b := (n:ℝ)^2/W
  let c := (n:ℝ)^2*W/exp L
  have hs : (∑ t, ∫ x, F.likelihood n t x * ‖q t x‖^4 ∂stdGaussian E) ≤ H := by
    refine (sum_le_sum (fun t _ => (hi t).2)).trans_eq ?_
    rw [← mul_sum,mass_one F n le_rfl,mul_one]
  have hh {f : Tape n → E → V} (h : Nice f) (t : Tape n) (_ : t ∈ univ) :
      Integrable (fun x => F.likelihood n t x * ‖f t x‖^2) (stdGaussian E) :=
    weighted F ((h t).integrable_norm_pow' (p:=2)) n le_rfl t
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ b))) le_rfl)
  have hx := integrable_finsetSum univ (hh hq)
  have hy := integrable_finsetSum univ (fun t _ => (hi t).1)
  rw [square F hr,square F hq,← integral_finsetSum _ (hh hr),
    ← integral_finsetSum _ (hh hq),← integral_finsetSum _ (fun t _ => (hi t).1)]
  have hh' := ((hx.const_mul a).add (hy.const_mul b)).add (integrable_const (c*(2*(1+n))))
  have hz := integral_mono (integrable_finsetSum univ (hh hr)) hh'
  have hab := (hx.const_mul a).add (hy.const_mul b)
  simp only [Pi.add_apply] at hz
  change Integrable (fun x => a*(∑ t, F.likelihood n t x * ‖q t x‖^2) +
    b*(∑ t, F.likelihood n t x * ‖q t x‖^4)) (stdGaussian E) at hab
  rw [integral_add hab (integrable_const _),
    integral_add (hx.const_mul a) (hy.const_mul b),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul] at hz
  apply hz
  intro x
  simp only [Pi.add_apply]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((P x).total)
    (by unfold c; positivity : 0 ≤ c)))
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [he]
  have ht := mul_le_mul_of_nonneg_left
    (guarded (P x) t hw hl hR (hv x t) (hb x t) (hf x t) (q t x)) (present F n le_rfl t x).le
  exact ht.trans_eq (by unfold a b c Forest.likelihood; ring)

end LongTails.Proofs.PowerMarginShine
