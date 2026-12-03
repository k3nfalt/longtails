import LongTails.Proofs.SeparableLogisticReplication
import LongTails.Proofs.SeparableLogisticExecution
import LongTails.Proofs.SeparableLogisticStable
import LongTails.Proofs.SeparableLogisticCalibratedOrbit
import Mathlib.Analysis.Complex.Exponential

namespace LongTails.Proofs.SeparableLogisticGroupedData

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticStable
open scoped RealInnerProductSpace

variable {ι J : Type*} [Fintype ι] [Fintype J] {p : Params}

noncomputable def embedding [Nonempty J] (p : Params) (hd : Fintype.card J ≤ (p.n : ℕ)) :
    EuclideanSpace ℝ J →ₗᵢ[ℝ] Point p :=
  let d : ℕ+ := ⟨Fintype.card J,Fintype.card_pos⟩
  let p₀ : Params := ⟨d,p.ε,p.γ,p.R⟩
  (SeparableLogisticReplication.embed (p := p₀) (p' := p) (Fin.castLEEmb hd)).comp
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin J)).toLinearIsometry

noncomputable def index (c : ι → ℕ) (hc : ∑ i,c i=(p.n:ℕ)) : (Σ i,Fin (c i)) ≃ Fin p.n :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sigma,hc])

lemma sums {A : Type*} [AddCommMonoid A] (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n) (f : ι → A) :
    (∑ j : Fin p.n,f (e.symm j).1)=∑ i,c i • f i := by
  rw [← Equiv.sum_comp e (fun j => f (e.symm j).1)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

noncomputable def data (p : Params) (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n)
    (I : EuclideanSpace ℝ J →ₗᵢ[ℝ] Point p) (x : ι → EuclideanSpace ℝ J) : Data p :=
  ⟨fun i => p.R • I (x (e.symm i).1),fun _ => true⟩

omit [Fintype ι] in
lemma signed_at (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n)
    (I : EuclideanSpace ℝ J →ₗᵢ[ℝ] Point p) (x : ι → EuclideanSpace ℝ J) (j : Fin p.n) :
    signed (data p c e I x) j=p.R • I (x (e.symm j).1) := rfl

omit [Fintype ι] in
lemma exact (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n) (hc : ∀ i,0 < c i)
    (I : EuclideanSpace ℝ J →ₗᵢ[ℝ] Point p) (x : ι → EuclideanSpace ℝ J) (u : EuclideanSpace ℝ J)
    (a r : ι) {g : ℝ} (hR : 0 < p.R) (hg : 0 < g) (hγ : p.R*g=p.γ)
    (hu : ‖u‖=1) (hx : ∀ i,‖x i‖ ≤ 1) (hs : ∀ i,g ≤ ⟪u,x i⟫) (ha : x a=g • u) (hr : ‖x r‖=1) :
    margin (data p c e I x)=p.γ ∧ radius (data p c e I x)=p.R := by
  let A := fun i : ι => e ⟨i,⟨0,hc i⟩⟩
  constructor
  · rw [← hγ]; apply margin_of_barycenter (data p c e I x) (I u) (fun _ : Unit => A a) (fun _ => 1)
      (mul_nonneg hR.le hg.le) (by simpa using hu)
    · intro i; rw [signed_at,real_inner_smul_right,LinearIsometry.inner_map_map]
      exact mul_le_mul_of_nonneg_left (hs _) hR.le
    · intro _; norm_num
    · simp
    · simp only [Finset.sum_const,Fintype.card_unique,Finset.card_univ,one_smul,A,signed_at,
        Equiv.symm_apply_apply,ha,map_smul,smul_smul,one_mul]
  · refine radius_of_witness _ ?_ (A r) ?_
    · intro i; change ‖p.R • I (x _)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,LinearIsometry.norm_map]
      simpa using mul_le_mul_of_nonneg_left (hx (e.symm i).1) hR.le
    · change p.R ≤ ‖p.R • I (x (e.symm (e ⟨r,⟨0,hc r⟩⟩)).1)‖
      rw [Equiv.symm_apply_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hR,LinearIsometry.norm_map,hr,mul_one]

omit [Fintype ι] in
lemma score_at (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n) (I : EuclideanSpace ℝ J →ₗᵢ[ℝ] Point p)
    (x : ι → EuclideanSpace ℝ J) (hR : 0 < p.R) (w : EuclideanSpace ℝ J) (j : Fin p.n) :
    ⟪p.R⁻¹ • I w,signed (data p c e I x) j⟫=⟪w,x (e.symm j).1⟫ := by
  rw [signed_at,real_inner_smul_left,real_inner_smul_right,LinearIsometry.inner_map_map,← mul_assoc,inv_mul_cancel₀ hR.ne',one_mul]

lemma risk (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n) (I : EuclideanSpace ℝ J →ₗᵢ[ℝ] Point p)
    (x : ι → EuclideanSpace ℝ J) (hR : 0 < p.R) (w : EuclideanSpace ℝ J) :
    loss (data p c e I x) (p.R⁻¹ • I w)=∑ i,(c i/(p.n:ℝ))*term ⟪w,x i⟫ := by
  rw [loss]
  simp_rw [score_at c e I x hR w]
  rw [sums c e (fun i => Real.log (1+Real.exp (-⟪w,x i⟫))),Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  rw [nsmul_eq_mul]; dsimp only [term]; ring

lemma update (c : ι → ℕ) (e : (Σ i,Fin (c i)) ≃ Fin p.n) (I : EuclideanSpace ℝ J →ₗᵢ[ℝ] Point p)
    (x : ι → EuclideanSpace ℝ J) (hR : 0 < p.R) (η h : ℝ) (hh : h=η*p.R^2) (w : EuclideanSpace ℝ J) :
    step (data p c e I x) η (p.R⁻¹ • I w)=p.R⁻¹ • I (w+
      ∑ i,(h*(c i/(p.n:ℝ))*Real.sigmoid (-⟪w,x i⟫)) • x i) := by
  rw [step,gradient,smul_neg,sub_neg_eq_add,map_add,smul_add]
  congr 1
  simp_rw [score_at c e I x hR w,signed_at]
  rw [sums c e (fun i => Real.sigmoid (-⟪w,x i⟫) • (p.R • I (x i))),map_sum,Finset.smul_sum,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul]
  simp only [smul_smul,hh]
  congr 1; field_simp [hR.ne']

end LongTails.Proofs.SeparableLogisticGroupedData

namespace LongTails.Proofs.SeparableLogisticWeightedWitness

open LongTails.Setups.SeparableLogisticLossGD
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

lemma realize (N : Nominal B T) (hsmall : E B*K T*L N ≤ 1/2) (η : ℝ)
    (hR : 0 < p.R) (hγ : p.R*B.g=p.γ) (hh : B.h=η*p.R^2)
    (hε : p.ε < F.b*F.M/(16*B.h)) (he : p.ε < Real.log 2)
    (c : Group k → ℕ) (hc : ∀ i,0 < c i) (hn : ∑ i,c i=(p.n:ℕ))
    (hw : ∀ i,c i/(p.n:ℝ)=weight B i)
    (hd : (2*(k+1))+(2*(k+1))^2+1 ≤ (p.n:ℕ)) :
    ∃ I : Instance p,∀ t ≤ T,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨q,e,y,cube,_,hy,hforce,hcal,hweak⟩ := SeparableLogisticExactShooting.solve N hsmall
  let e' := SeparableLogisticGroupedData.index c (p := p) hn
  let J := Site k ⊕ (Site k × Site k) ⊕ Unit
  have hdim : Fintype.card J ≤ (p.n:ℕ) := by
    dsimp only [J,Site]; simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_unique]
    nlinarith only [hd]
  let I := SeparableLogisticGroupedData.embedding (J := J) p hdim
  let D := SeparableLogisticGroupedData.data p c e' I (rows B q)
  have geom' := geometry B q cube.1
  have geom₀ := geom F B.norm
  have hD : margin D=p.γ ∧ radius D=p.R := by
    apply SeparableLogisticGroupedData.exact c e' hc I (rows B q) (separator F) (.inr false)
      (.inl (0,true)) hR B.hg hγ geom₀.2.2.2.1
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
    rw [SeparableLogisticGroupedData.risk c e' I _ hR]; simp only [hw,empirical]
  have hstep (w : Space (Site k)) : step D η (p.R⁻¹ • I w)=p.R⁻¹ • I (gdStep B q w) := by
    rw [SeparableLogisticGroupedData.update c e' I _ hR η B.h hh]; simp only [hw,gdStep]
  have hpath (j : ℕ) : (step D η)^[j] 0=p.R⁻¹ • I ((gdStep B q)^[j] 0) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (gdStep B q),ih,hstep]
  have hplain (t : ℕ) (ht : t ≤ T) : p.ε < loss D ((step D η)^[t] 0) := by
    rw [hpath,hrisk]
    cases t with
    | zero => simpa only [Function.iterate_zero,Function.id_def,(zero B q).2] using he
    | succ t =>
      rw [at_time (update N q e y cube.1 hcal hforce hweak) t (by omega)]
      have heq : T-t=T-(t+1)+1 := by omega
      rw [heq]
      exact hε.trans_le (loss_lower N q y cube.1 hy hcal (T-(t+1)) (by omega))
  refine ⟨⟨D,hD⟩,?_⟩
  intro t ht
  change p.ε < loss D ((stoppedStep D η)^[t] 0)
  rw [stopped_of_miss D η t (fun j hj => hplain j (by omega))]
  exact hplain t ht

end LongTails.Proofs.SeparableLogisticWeightedWitness

namespace LongTails.Proofs.SeparableLogisticUniformShooting

open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticReplayRange
open LongTails.Proofs.SeparableLogisticForcingWeights

lemma scales {h g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hh : 0 < h) (hsize : 2^1024 ≤ h*g^4) :
    2^128 ≤ h ∧ 2^24 ≤ h*g^2 ∧ 2^24 ≤ h*g ∧ Real.log h ≤ h*g/2048 := by
  have hbase : 2^128 ≤ h*g^4 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 128 ≤ 1024)).trans hsize
  have hp : g^2 ≤ 1 := pow_le_one₀ hg.le hg'
  have hp' : g^4 ≤ g^2 := by simpa only [show 4=2+2 by decide,pow_add,mul_one] using
    (mul_le_mul_of_nonneg_left hp (sq_nonneg g))
  have hh₀ := mul_le_mul_of_nonneg_left (hp'.trans hp) hh.le
  have hh₁ := mul_le_mul_of_nonneg_left hp' hh.le
  have hh₂ := mul_le_mul_of_nonneg_left (show g^2 ≤ g by nlinarith only [mul_le_mul_of_nonneg_left hg' hg.le]) hh.le
  have hsq : (4096:ℝ)^2 ≤ (Real.sqrt h*g)^2 := by rw [mul_pow,Real.sq_sqrt hh.le]; nlinarith only [hh₁,hbase]
  have ht : 0 ≤ Real.sqrt h*g := mul_nonneg (Real.sqrt_nonneg _) hg.le
  have hr : 4096 ≤ Real.sqrt h*g := by nlinarith only [hsq,ht]
  have hl : Real.log h ≤ 2*Real.sqrt h := by
    conv_lhs => rw [← Real.sq_sqrt hh.le,Real.log_pow]
    norm_num; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hh)]
  have hscale := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg h)
  have heq : Real.sqrt h*g*Real.sqrt h=h*g := by rw [mul_right_comm,← sq,Real.sq_sqrt hh.le]
  rw [heq] at hscale
  norm_num1
  exact ⟨by nlinarith only [hh₀,hbase],by nlinarith only [hh₁,hbase],by nlinarith only [hh₂,hh₁,hbase],by linarith only [hl,hscale]⟩

lemma noise {h g : ℝ} (hh : 2^128 ≤ h) (hg : 0 < g) (hscale : 1 ≤ h*g^2) :
    (2^15*h^5)*Real.exp (-(h*g/128)) ≤ 1 := by
  let z := h*g/128
  have hp : 0 < h := by linarith
  have hzp : 0 < z := by dsimp only [z]; positivity
  have hz2 : h ≤ 2^14*z^2 := by dsimp only [z]; nlinarith only [mul_le_mul_of_nonneg_left hscale hp.le]
  have hz12 := pow_le_pow_left₀ hp.le hz2 6
  have hE := Real.pow_div_factorial_le_exp z hzp.le 12
  have H : 2^15*h^5 ≤ Real.exp z := by
    have hcoeff : (2:ℝ)^15*(2^14)^6*Nat.factorial 12 ≤ h := by norm_num at hh ⊢; linarith only [hh]
    have h₁ := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hp.le 5)
    norm_num [mul_pow,← pow_mul] at hz12
    norm_num at hE h₁
    nlinarith only [h₁,hE,hz12]
  change _*Real.exp (-z) ≤ _
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos z)]
  exact H

lemma fits {k T : ℕ} {F : Model k} {B : Batch F} (N : Nominal B T)
    (hh : 2^128 ≤ B.h) (hsc : 1 ≤ B.h*B.g^2) (hT : (T:ℝ) ≤ B.h^2) (hM : N.M ≤ B.h^2) :
    E B*K T*L N ≤ 1/2 := by
  have hpos := B.hh
  have hH : 1 ≤ B.h := by linarith
  have hh₂ : B.h ≤ B.h^2 := by nlinarith only [mul_le_mul_of_nonneg_left hH B.hh.le]
  have hinv : 1/B.g ≤ B.h := (div_le_iff₀ B.hg).mpr (by
    nlinarith only [hsc,mul_le_mul_of_nonneg_left (show B.g^2 ≤ B.g by nlinarith only [mul_le_mul_of_nonneg_left B.small B.hg.le,B.hg.le]) hpos.le])
  have hK : K T ≤ 2048*B.h^2 := by dsimp only [K]; linarith only [hT,hH,hh₂]
  have hL : L N ≤ 8*B.h^2 := by
    dsimp only [L]; nlinarith only [hM,hinv,hh₂,hH,show 2/B.g=2*(1/B.g) by ring]
  have hLp : 0 ≤ L N := by dsimp only [L]; positivity [Mpos N,B.hh,B.hg]
  have h := mul_le_mul hK hL hLp (by positivity)
  have H := mul_le_mul_of_nonneg_left h (Epos B).le
  have he := noise hh B.hg hsc
  dsimp only [E] at H ⊢
  nlinarith only [H,he]

end LongTails.Proofs.SeparableLogisticUniformShooting
