import LongTails.Proofs.SeparableLogisticRowSpan
import LongTails.Proofs.SeparableLogisticExecution
import LongTails.Proofs.SeparableLogisticStable
import LongTails.Proofs.SeparableLogisticCalibratedOrbit
import Mathlib.Analysis.Complex.Exponential

namespace LongTails.Proofs.SeparableLogisticGroupedData

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticStable
open scoped RealInnerProductSpace

variable {ι J : Type*} [Fintype ι] [Fintype J] {p : Params}

noncomputable def index (c : ι → ℕ) (hc : ∑ i,c i=(p.n:ℕ)) : (Σ i,Fin (c i)) ≃ Fin p.n :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sigma,hc])

lemma sums {A : Type*} [AddCommMonoid A] (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n) (f : ι → A) :
    (∑ j : Fin p.n,f (e.symm j).1)=∑ i,c i • f i := by
  rw [← Equiv.sum_comp e (fun j => f (e.symm j).1)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

noncomputable def data (p : Params) (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n)
    (I : EuclideanSpace ℝ J →ₗ[ℝ] Point p) (x : ι → EuclideanSpace ℝ J) : Data p :=
  ⟨fun i => p.R • I (x (e.symm i).1),fun _ => true⟩

omit [Fintype ι] [Fintype J] in
lemma signed_at (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n)
    (I : EuclideanSpace ℝ J →ₗ[ℝ] Point p) (x : ι → EuclideanSpace ℝ J) (j : Fin p.n) :
    signed (data p c e I x) j=p.R • I (x (e.symm j).1) := rfl

omit [Fintype J] in
lemma spare (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n)
    (I : EuclideanSpace ℝ J →ₗ[ℝ] Point p) (x : ι → EuclideanSpace ℝ J) (h : Fintype.card ι < p.n) :
    Spare (data p c e I x) :=
  SeparableLogisticExecution.spare_of_factor _ (fun j => (e.symm j).1) (fun i => p.R • I (x i)) h
    (fun _ => rfl)

omit [Fintype ι] in
lemma exact (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n) (hc : ∀ i,0 < c i)
    (I : EuclideanSpace ℝ J →ₗ[ℝ] Point p) (x : ι → EuclideanSpace ℝ J) (u : EuclideanSpace ℝ J)
    (a r : ι) {g : ℝ} (hR : 0 < p.R) (hg : 0 < g) (hγ : p.R*g=p.γ)
    (hu : ‖I u‖=1) (hkeep : ∀ i,‖I (x i)‖=‖x i‖) (hdot : ∀ w i,⟪I w,I (x i)⟫=⟪w,x i⟫)
    (hx : ∀ i,‖x i‖ ≤ 1) (hs : ∀ i,g ≤ ⟪u,x i⟫) (ha : x a=g • u) (hr : ‖x r‖=1) :
    margin (data p c e I x)=p.γ ∧ radius (data p c e I x)=p.R := by
  let A := fun i : ι => e ⟨i,⟨0,hc i⟩⟩
  constructor
  · rw [← hγ]; apply margin_of_barycenter (data p c e I x) (I u) (fun _ : Unit => A a) (fun _ => 1)
      (mul_nonneg hR.le hg.le) hu
    · intro i; rw [signed_at,real_inner_smul_right,hdot]
      exact mul_le_mul_of_nonneg_left (hs _) hR.le
    · intro _; norm_num
    · simp
    · simp only [Finset.sum_const,Fintype.card_unique,Finset.card_univ,one_smul,A,signed_at,
        Equiv.symm_apply_apply,ha,map_smul,smul_smul,one_mul]
  · refine radius_of_witness _ ?_ (A r) ?_
    · intro i; change ‖p.R • I (x _)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,hkeep]
      simpa using mul_le_mul_of_nonneg_left (hx (e.symm i).1) hR.le
    · change p.R ≤ ‖p.R • I (x (e.symm (e ⟨r,⟨0,hc r⟩⟩)).1)‖
      rw [Equiv.symm_apply_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hR,hkeep,hr,mul_one]

omit [Fintype ι] in
lemma score_at (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n) (I : EuclideanSpace ℝ J →ₗ[ℝ] Point p)
    (x : ι → EuclideanSpace ℝ J) (hdot : ∀ w i,⟪I w,I (x i)⟫=⟪w,x i⟫) (hR : 0 < p.R) (w : EuclideanSpace ℝ J) (j : Fin p.n) :
    ⟪p.R⁻¹ • I w,signed (data p c e I x) j⟫=⟪w,x (e.symm j).1⟫ := by
  rw [signed_at,real_inner_smul_left,real_inner_smul_right,hdot,← mul_assoc,inv_mul_cancel₀ hR.ne',one_mul]

lemma risk (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n) (I : EuclideanSpace ℝ J →ₗ[ℝ] Point p)
    (x : ι → EuclideanSpace ℝ J) (hdot : ∀ w i,⟪I w,I (x i)⟫=⟪w,x i⟫) (hR : 0 < p.R) (w : EuclideanSpace ℝ J) :
    loss (data p c e I x) (p.R⁻¹ • I w)=∑ i,(c i/(p.n:ℝ))*term ⟪w,x i⟫ := by
  rw [loss]
  simp_rw [score_at c e I x hdot hR w]
  rw [sums c e (fun i => Real.log (1+Real.exp (-⟪w,x i⟫))),Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  rw [nsmul_eq_mul]; dsimp only [term]; ring

lemma update (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n) (I : EuclideanSpace ℝ J →ₗ[ℝ] Point p)
    (x : ι → EuclideanSpace ℝ J) (hdot : ∀ w i,⟪I w,I (x i)⟫=⟪w,x i⟫) (hR : 0 < p.R) (η h : ℝ) (hh : h=η*p.R^2) (w : EuclideanSpace ℝ J) :
    step (data p c e I x) η (p.R⁻¹ • I w)=p.R⁻¹ • I (w+
      ∑ i,(h*(c i/(p.n:ℝ))*Real.sigmoid (-⟪w,x i⟫)) • x i) := by
  rw [step,gradient,smul_neg,sub_neg_eq_add,map_add,smul_add]
  congr 1
  simp_rw [score_at c e I x hdot hR w,signed_at]
  rw [sums c e (fun i => Real.sigmoid (-⟪w,x i⟫) • (p.R • I (x i))),map_sum,Finset.smul_sum,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul]
  simp only [smul_smul,hh]
  congr 1; field_simp [hR.ne']

end LongTails.Proofs.SeparableLogisticGroupedData

namespace LongTails.Proofs.SeparableLogisticWeightedWitness

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticAuxSpace
open LongTails.Proofs.SeparableLogisticReplayRange
open LongTails.Proofs.SeparableLogisticForcingWeights
open LongTails.Proofs.SeparableLogisticFullOrbit
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

variable {k T : ℕ} {F : Model k} {B : Batch F} {p : Params}

lemma realize (N : Nominal B T) (hsmall : E B*T*L N ≤ 1/256) (η : ℝ)
    (hR : 0 < p.R) (hγ : p.R*B.g=p.γ) (hh : B.h=η*p.R^2)
    (hε : p.ε < F.b*F.M/(16*B.h)) (he : p.ε < Real.log 2)
    (c : Group k → ℕ) (hc : ∀ i,0 < c i) (hn : ∑ i,c i=(p.n:ℕ)) (hk : 2*k+4 < (p.n:ℕ))
    (hw : ∀ i,c i/(p.n:ℝ)=weight B i) :
    ∃ I : Hard p,∀ t ≤ T,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨q,y,hq,hy,hcal,hforce⟩ := SeparableLogisticExactShooting.solve N hsmall
  let e' := SeparableLogisticGroupedData.index c (p := p) hn
  have geom' := geometry B q hq
  have geom₀ := geom F B.norm
  let S := Submodule.span ℝ (Set.range (rows B q))
  have huS : separator F ∈ S := by
    have ha : B.g • separator F ∈ S := Submodule.subset_span (Set.mem_range_self (.inr false) (f := rows B q))
    simpa [smul_smul,B.hg.ne'] using S.smul_mem B.g⁻¹ ha
  obtain ⟨I,hu,hnorm,hdot⟩ := SeparableLogisticRowSpan.compress p (rows B q) (separator F) geom₀.2.2.2.1 huS c hc hn
  let D := SeparableLogisticGroupedData.data p c e' I (rows B q)
  have hD : margin D=p.γ ∧ radius D=p.R := by
    apply SeparableLogisticGroupedData.exact c e' hc I (rows B q) (separator F) (.inr false)
      (.inl (0,true)) hR B.hg hγ hu hnorm hdot
    · intro i; cases i with
      | inl i => exact (unit_length F i).le
      | inr j => exact geom'.1 j
    · intro i; cases i with
      | inl i =>
        change B.g ≤ ⟪separator F,rowVec F i⟫; rw [geom₀.2.2.2.2,root B]; linarith
      | inr j =>
        cases j
        · change B.g ≤ ⟪separator F,B.g • separator F⟫
          rw [real_inner_smul_right,real_inner_self_eq_norm_sq,geom₀.2.2.2.1,one_pow,mul_one]
        · change B.g ≤ ⟪separator F,helper B q⟫; linarith only [B.small,geom'.2.2.1]
    · rfl
    · exact unit_length F _
  have hrisk (w : Space (Site k)) : loss D (p.R⁻¹ • I w)=empirical B q w := by
    rw [SeparableLogisticGroupedData.risk c e' I _ hdot hR]; simp only [hw,empirical]
  have hstep (w : Space (Site k)) : step D η (p.R⁻¹ • I w)=p.R⁻¹ • I (gdStep B q w) := by
    rw [SeparableLogisticGroupedData.update c e' I _ hdot hR η B.h hh]; simp only [hw,gdStep]
  have hpath (j : ℕ) : (step D η)^[j] 0=p.R⁻¹ • I ((gdStep B q)^[j] 0) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (gdStep B q),ih,hstep]
  have hplain (t : ℕ) (ht : t ≤ T) : p.ε < loss D ((step D η)^[t] 0) := by
    rw [hpath,hrisk]
    cases t with
    | zero => simpa only [Function.iterate_zero,Function.id_def,(zero B q).2] using he
    | succ t =>
      rw [at_time (update N q y hq hcal hforce) t (by omega)]
      have heq : T-t=T-(t+1)+1 := by omega
      rw [heq]
      exact hε.trans_le (loss_lower N q y hq hy hcal (T-(t+1)) (by omega))
  refine ⟨⟨D,hD.1,hD.2,SeparableLogisticGroupedData.spare c e' I _ (by simp [SeparableLogisticFullOrbit.Group,SeparableLogisticPriority.Site]; omega)⟩,?_⟩
  intro t ht
  change p.ε < loss D ((stoppedStep D η)^[t] 0)
  rw [stopped_of_miss D η t (fun j hj => hplain j (by omega))]
  exact hplain t ht

end LongTails.Proofs.SeparableLogisticWeightedWitness
