import LongTails.Proofs.PowerMarginRail

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginAxle

open PowerMarginRail PowerMarginQuartic PowerMarginBlocks PowerMarginWeave PowerMarginSpin PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} {Z : Auxiliary S}

variable {D : Fin n → Tape n → V →ₗ[ℝ] V} {B M R : ℝ} {l : ℕ}

noncomputable def err (S : Shelf F V) (D : Fin n → Tape n → V →ₗ[ℝ] V) :=
  back S (mat D)

lemma err_good (S : Shelf F V) (D : Fin n → Tape n → V →ₗ[ℝ] V) (i : Fin n) :
    Nice (err S D i) :=
  PowerMarginAmplify.nice (D i) (Auxiliary.regular S (i.val+1))

lemma loss_scale (hl : n ≤ 2^l) (hd : Ready S D) (hb : 0 ≤ B)
    (hs : Checked (strike S) M) (hf : ∀ t, Family (fun i => D i t) B) :
    Checked (fun i => pack F (applyOp (D i) (S.row (i.val+1)))) ((l+1)*(B*M)) := by
  simp_rw [fun i => cut_row S i (D i) (hd.cold i)]
  exact hs.operator hl (amplify hb hf) hb

lemma err_scale (hl : n ≤ 2^l) (hd : Ready S D) (hb : 0 ≤ B)
    (hs : Checked (strike S) M) (hf : ∀ t, Family (fun i => D i t) B)
    (hr : Checked (fun i => enlist F (D i)) R) :
    Checked (fun i => pack F (err S D i)) (R+(2*l+2)*((l+1)*(B*M))) := by
  have h := adaptive S hl hb hd.past hd.cold hs hr hf
  have he (i : Fin n) : pack F (err S D i) =
      pack F (draw S (D i)) + (-1:ℝ) • pack F (applyOp (D i) (S.row (i.val+1))) := by
    have hh := PowerMarginAmplify.nice (D i) (S.nice (i.val+1))
    rw [← by_scalar F hh,← plus F (draw_nice S _) (hh.scale _)]
    congr 1
    funext t x
    change D i t (latent S x - S.row (i.val+1) t x) =
      D i t (latent S x) + (-1:ℝ) • D i t (S.row (i.val+1) t x)
    rw [map_sub,neg_one_smul,sub_eq_add_neg]
  simp_rw [he]
  have hn := loss_scale hl hd hb hs hf
  have hh : Checked (fun i => (-1:ℝ) • pack F (applyOp (D i) (S.row (i.val+1))))
      ((l+1)*(B*M)) := by
    intro u hu
    simp only [combine,neg_one_smul,smul_neg,sum_neg_distrib,norm_neg]
    exact hn u hu
  exact (h.add hh).mono (le_of_eq (by ring))

omit [FiniteDimensional ℝ V] in
lemma single (hf : ∀ t, Family (fun i => D i t) B) (i : Fin n) (t : Tape n) (x : V) :
    ‖D i t x‖ ≤ B*‖x‖ := by
  let u := fun k : ℕ => if k = i.val then (1:ℝ) else 0
  have hh := hf t x u (PowerMarginTriangle.either (fun k => k = i.val))
  simpa [combine,u,ite_smul,Fin.val_inj] using hh

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma mark_bound (F : Forest n E) (i : Fin n) (t : Tape n) (x : E) :
    |F.mark i t x| ≤ 6*(F.m.δ*(F.m.γ^2)^(-F.m.a)) := by
  refine (PowerMarginResponse.grade_bound F.m (polar _) _).trans ?_
  unfold PowerMarginResponse.mag PowerMarginRegular.scale
  have hδ := F.m.hδ
  have hγ := F.m.hγ
  gcongr 6*(F.m.δ*?_)
  exact rpow_le_rpow_of_nonpos (sq_pos_of_pos hγ) (le_add_of_nonneg_left (sq_nonneg _))
    (neg_nonpos.mpr F.m.ha)

noncomputable def steep (F : Forest n E) :=
  n*(6*(F.m.δ*(F.m.γ^2)^(-F.m.a)) * 4)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
lemma row_size (S : Shelf F V) (ha : ∀ i t, ‖S.a i t‖ ≤ 4) (k : ℕ) (t : Tape n) (x : E) :
    ‖S.row k t x‖ ≤ steep F := by
  have hδ := F.m.hδ
  have hγ := F.m.hγ
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _ : Fin n, 6*(F.m.δ*(F.m.γ^2)^(-F.m.a)) * 4 := by
      apply sum_le_sum
      intro i _
      split
      · rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (mark_bound F _ _ _) (ha i t) (norm_nonneg _) (by positivity)
      rw [norm_zero]; positivity
    _ = _ := by simp [steep]

omit [FiniteDimensional ℝ V] in
lemma fixed (L : V →ₗ[ℝ] V) (h : L.IsSymmetric) {U : Submodule ℝ V}
    [U.HasOrthogonalProjection] (hu : ∀ x, L x ∈ U) (v : V) :
    L (U.starProjection v) = L v := by
  apply ext_inner_right ℝ
  intro x
  rw [h,h v,Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (hu x)]

lemma fine (hd : Ready S D) (hb : 0 ≤ B)
    (hf : ∀ t, Family (fun i => D i t) B) {U : Tape n → Submodule ℝ V}
    (hu : ∀ i t x, D i t x ∈ U t) (hr : ∀ t, (finrank ℝ (U t) : ℝ) ≤ R)
    (ha : ∀ i t, ‖S.a i t‖ ≤ 4) {v : ℕ → ℝ} (hv : PowerMarginTriangle.Test v) :
    Light F (mix v (err S D)) (8*(B^4*R^2*(16*(n+1))^4+(n*(B*steep F))^4)) := by
  refine estimate F S.J U (nice_mix (err_good S D) v) hr ?_
  intro t x
  let y := (U t).starProjection (read S.J x)
  have he : mix v (err S D) t x =
      combine v (fun i => D i t y) - combine v (fun i => D i t (S.row (i.val+1) t x)) := by
    simp only [mix,Finset.sum_apply,Pi.smul_apply,combine,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    change v i • D i t (latent S x - S.row (i.val+1) t x) = _
    rw [map_sub,smul_sub]
    unfold y
    rw [fixed _ (hd.sym i t) (hu i t)]
    rfl
  rw [he]
  apply (norm_sub_le _ _).trans
  refine add_le_add (hf t y v hv) ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin n, B*steep F := by
      apply sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans
        ((single hf _ _ _).trans (mul_le_mul_of_nonneg_left (row_size S ha _ _ _) hb))
    _ = _ := by simp

end LongTails.Proofs.PowerMarginAxle
namespace LongTails.Proofs.PowerMarginAxle


open PowerMarginRail PowerMarginQuartic PowerMarginBlocks PowerMarginWeave PowerMarginSpin PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} {Z : Auxiliary S}

variable {D : Fin n → Tape n → V →ₗ[ℝ] V} {B R : ℝ} {l : ℕ}

lemma gram (hd : Ready S D) (i j : Fin n) :
    ⟪pack F (PowerMarginWeave.gauge (mat D) i),pack F (PowerMarginWeave.gauge (mat D) j)⟫ =
    ⟪enlist F (D i),enlist F (D j)⟫ := by
  have hn (k : Fin n) : Nice (E:=E) (PowerMarginWeave.gauge (mat D) k) := fun t =>
    memLp_const (columns (D k t).toContinuousLinearMap)
  rw [PowerMarginFibre.inner F (hn i) (hn j),entries]
  apply sum_congr rfl
  intro t _
  have he (k : Fin n) : LinearMap.adjoint (D k t) = D k t := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left,hd.sym k t x y]
  simp only [PowerMarginWeave.gauge,mat,columns,PiLp.inner_apply,he,
    integral_mul_const,weight]
  rfl

lemma random (hd : Ready S D) (Z : Auxiliary S) (hl : n ≤ 2^l)
    (hr : Checked (fun i => enlist F (D i)) R) :
    Checked (fun i => pack F (out Z (mat D) i)) R := by
  have h : Checked (fun i => pack F (PowerMarginWeave.gauge (mat D) i)) R := by
    intro u hu
    have he := pow_le_pow_left₀ (norm_nonneg _) (hr u hu) 2
    apply le_of_sq_le_sq _ hr.nonneg
    rw [PowerMarginImpulse.gram] at he ⊢
    simp_rw [gram hd]
    exact he
  simpa only [zero_mul,mul_zero,add_zero] using
    handle hl (hd.plain Z 0) le_rfl h (check_max _)

lemma random_light (Z : Auxiliary S) (hd : Ready S D)
    (hf : ∀ t, Family (fun i => D i t) B) {U : Tape n → Submodule ℝ V}
    (hu : ∀ i t x, D i t x ∈ U t) (hr : ∀ t, (finrank ℝ (U t) : ℝ) ≤ R)
    {v : ℕ → ℝ} (hv : PowerMarginTriangle.Test v) :
    Light F (mix v (out Z (mat D))) (8*(B^4*R^2*(16*(n+1))^4+0^4)) := by
  refine estimate F Z.I U (nice_mix ((hd.plain Z 0).good) v) hr ?_
  intro t x
  rw [add_zero]
  refine le_trans (le_of_eq ?_) (hf t ((U t).starProjection (read Z.I x)) v hv)
  congr 1
  simp only [mix,Finset.sum_apply,Pi.smul_apply,combine]
  apply sum_congr rfl
  intro i _
  rw [fixed _ (hd.sym i t) (hu i t)]
  rfl

end LongTails.Proofs.PowerMarginAxle
