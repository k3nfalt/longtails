import LongTails.Proofs.PowerMarginBlocks
import LongTails.Proofs.PowerMarginShine

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRail

open PowerMarginBlocks PowerMarginWeave PowerMarginSpin PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)

variable {A : Loom n E V} {D : Fin n → Tape n → V →ₗ[ℝ] V}

structure Ready (S : Shelf F V) (D : Fin n → Tape n → V →ₗ[ℝ] V) : Prop where
  past : ∀ i : Fin n, Past (i.val+1) (D i)
  cold : ∀ i t x, D i t (proj (S.space t) i x) = D i t x
  sym : ∀ i t, (D i t).IsSymmetric

structure Current (s : ℝ) (A : Loom n E V) : Prop where
  bounded : ∀ i t, Stable (A i t)
  latest : ∀ i : Fin n, Past (i.val+1) (A i)
  still : ∀ (i : Fin n) t v, v ∈ S.space t i → Flow (Z.shift s v) (A i t) (fun _ => 0)

noncomputable def mat (D : Fin n → Tape n → V →ₗ[ℝ] V) : Loom n E V :=
  fun i t _ => (D i t).toContinuousLinearMap

noncomputable def attach (A : Tape n → E → V →L[ℝ] V) (D : Tape n → V →ₗ[ℝ] V)
    (t : Tape n) (x : E) := (A t x).comp (D t).toContinuousLinearMap

noncomputable def stack (A : Loom n E V) (D : Fin n → Tape n → V →ₗ[ℝ] V) : Loom n E V :=
  fun j => attach (row A j) (D j)

variable {Z} {s : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma attach_stable {a : Tape n → E → V →L[ℝ] V} (d : Tape n → V →ₗ[ℝ] V) {t : Tape n}
    (ha : Stable (a t)) : Stable (attach a d t) := by
  obtain ⟨h,c,hc⟩ := ha
  exact ⟨h.clm_comp continuous_const,c*‖(d t).toContinuousLinearMap‖,fun x =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))⟩

omit [BorelSpace E] in
lemma Ready.plain (h : Ready S D) (Z : Auxiliary S) (s : ℝ) : Woven Z s (mat D) := by
  constructor
  · exact fun i t => ⟨continuous_const,‖(D i t).toContinuousLinearMap‖,fun _ => le_rfl⟩
  · intro i t u he
    unfold mat
    rw [h.past _ _ _ he]
  · exact fun i t _ => h.cold i t
  exact fun _ _ _ _ => Flow.const _ _

lemma Current.trace (ha : Current Z s A) (hd : Ready S D) : Woven Z s (stack A D) := by
  constructor
  · intro j t
    apply attach_stable
    let u := fun k : ℕ => if k ≤ j.val then (1:ℝ) else 0
    have he : row A j = mix u A := by
      exact sum_congr rfl fun i _ => by
        by_cases hi : i ≤ j
        · simp [u,hi,show i.val ≤ j.val from hi]
        simp [u,hi,show ¬ i.val ≤ j.val from hi]
    rw [he]
    exact stable_mix ha.bounded u t
  · intro j t u h
    funext x
    unfold stack attach
    rw [hd.past _ _ _ h]
    congr 1
    simp only [row,Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    split
    · next hi => rw [ha.latest _ _ _ (h.mono (Nat.succ_le_succ hi))]
    rfl
  · intro i t x v
    change row A i t x (D i t (proj (S.space t) i v)) = row A i t x (D i t v)
    rw [hd.cold]
  intro j t v hv
  let a (i : Fin n) := if i ≤ j then A i t else 0
  have hf : Flow (Z.shift s v) (row A j t) (fun _ => 0) := by
    have he : row A j t = (fun x => ∑ i, a i x) := by
      funext x
      simp only [row,Finset.sum_apply]
      exact sum_congr rfl fun i _ => by unfold a; split <;> rfl
    rw [he]
    apply Flow.frozen_sum
    intro i _
    unfold a
    split
    · next hi => exact ha.still i t v (S.nested t hi hv)
    exact Flow.const _ _
  intro x
  obtain ⟨L,hL,he⟩ := hf x
  refine ⟨_,hL.clm_comp (hasFDerivAt_const (D j t).toContinuousLinearMap x),?_⟩
  ext w
  simp [he]


lemma right_size (G : V →L[ℝ] V) (d : V →ₗ[ℝ] V) {B : ℝ}
    (hs : d.IsSymmetric) (hb : ∀ y, ‖d y‖ ≤ B*‖y‖) :
    ‖columns (G.comp d.toContinuousLinearMap)‖^2 ≤ B^2*‖columns G‖^2 := by
  let X := basis V
  let H := ContinuousLinearMap.adjoint G
  have he (L : V →L[ℝ] V) : ‖columns L‖^2 = ∑ i, ∑ j, ⟪X i,L (X j)⟫^2 := by
    rw [sum_comm,PiLp.norm_sq_eq_of_L2]
    exact sum_congr rfl fun j _ => (X.sum_sq_inner_right _).symm
  rw [he,he,mul_sum]
  apply sum_le_sum
  intro i _
  have eq j : ⟪X i,(G.comp d.toContinuousLinearMap) (X j)⟫ = ⟪d (H (X i)),X j⟫ := by
    rw [hs]
    exact (ContinuousLinearMap.adjoint_inner_left G (d (X j)) (X i)).symm
  have eq' j : ⟪X i,G (X j)⟫ = ⟪H (X i),X j⟫ :=
    (ContinuousLinearMap.adjoint_inner_left G (X j) (X i)).symm
  simp_rw [eq,eq',X.sum_sq_inner_left,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E] in
lemma expand (u v : ℕ → ℝ) (A : Loom n E V) (D : Fin n → Tape n → V →ₗ[ℝ] V) :
    mix v (fun j => mix u (fun i => fun t x => columns (attach (A i) (D j) t x))) =
      fun t x => columns (attach (mix u A) (mix v D) t x) := by
  funext t x
  apply PiLp.ext
  intro k
  let ev := PiLp.projₗ (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin (finrank ℝ V) => V) k
  change ev _ = _
  simp only [mix,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]
  have hh (d : V →ₗ[ℝ] V) (y : V) : d.toContinuousLinearMap y = d y := rfl
  simp only [ev,PiLp.projₗ_apply,columns,WithLp.ofLp_toLp,attach,ContinuousLinearMap.comp_apply,
    hh,Finset.sum_apply,Pi.smul_apply,
    _root_.sum_apply,_root_.smul_apply,map_sum,map_smul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E] in
lemma project (A : Loom n E V) (D : Fin n → Tape n → V →ₗ[ℝ] V) (j : Fin n) :
    gauge (stack A D) j =
      row (fun i => fun t x => columns (attach (A i) (D j) t x)) j := by
  funext t x
  apply PiLp.ext
  intro k
  let ev := PiLp.projₗ (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin (finrank ℝ V) => V) k
  rw [row]
  change _ = ev _
  simp only [Finset.sum_apply,map_sum]
  simp only [PowerMarginWeave.gauge,stack,row,attach,ev,PiLp.projₗ_apply,columns,WithLp.ofLp_toLp,
    ContinuousLinearMap.comp_apply,Finset.sum_apply,_root_.sum_apply]
  exact sum_congr rfl fun i _ => by split <;> rfl

lemma multiply (A : Loom n E V) (D : Fin n → Tape n → V →ₗ[ℝ] V)
    (ha : ∀ i t, Stable (A i t)) (hd : Ready S D) {l : ℕ} (hl : n ≤ 2^l)
    {B R : ℝ} (hb : 0 ≤ B) (hf : ∀ t, Family (fun i => D i t) B)
    (hr : Checked (fun i => pack F (gauge A i)) R) :
    Checked (fun j => pack F (gauge (stack A D) j)) ((l+1)*(B*R)) := by
  simp_rw [project]
  let b (i j : Fin n) := fun t x => columns (attach (A i) (D j) t x)
  refine PowerMarginBlocks.restrict F (b:=b) hl
    (fun i j t => (attach_stable _ (ha i t)).cols) ?_
  intro u v hu hv
  unfold b
  rw [expand]
  have he (t : Tape n) (y : V) : ‖mix v D t y‖ ≤ B*‖y‖ := by
    simpa only [mix,combine,Finset.sum_apply,Pi.smul_apply,LinearMap.sum_apply,
      LinearMap.smul_apply] using hf t y v hv
  have hs (t : Tape n) : (mix v D t).IsSymmetric := by
    intro y z
    simp only [mix,Finset.sum_apply,Pi.smul_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,sum_inner,inner_sum,real_inner_smul_left,
      real_inner_smul_right,hd.sym _ _ y z]
  have hn : Nice (fun t x => columns (attach (mix u A) (mix v D) t x)) :=
    fun t => (attach_stable _ (stable_mix ha u t)).cols
  have hi : Nice (fun t x => columns (mix u A t x)) := fun t => (stable_mix ha u t).cols
  have hg : mix u (gauge A) = fun t x => columns (mix u A t x) := by
    funext t x
    apply PiLp.ext
    intro k
    let ev := PiLp.projₗ (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin (finrank ℝ V) => V) k
    change ev _ = _
    simp only [mix,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]
    simp only [ev,PowerMarginWeave.gauge,columns,PiLp.projₗ_apply,WithLp.ofLp_toLp,_root_.sum_apply,_root_.smul_apply]
  have hz := hr u hu
  rw [← pack_mix F (a:=gauge A) (fun i t => (ha i t).cols) u,hg] at hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz hb)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,square F hn,square F hi,mul_sum]
  apply sum_le_sum
  intro t _
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (present F n le_rfl t x).le (sq_nonneg _))
    ((weighted F ((hi t).integrable_norm_pow' (p:=2)) n le_rfl t).const_mul _) (ae_of_all _ ?_)
  intro x
  dsimp only
  rw [mul_left_comm (B^2)]
  exact mul_le_mul_of_nonneg_left (right_size _ _ (hs t) (he t)) (present F n le_rfl t x).le

end LongTails.Proofs.PowerMarginRail
