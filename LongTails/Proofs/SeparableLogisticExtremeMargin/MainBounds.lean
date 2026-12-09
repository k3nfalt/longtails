import LongTails.Proofs.SeparableLogisticExtremeMargin.AxialReduction
import LongTails.Proofs.SeparableLogisticExtremeMargin.TraceResponse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticIncidence LongTails.Proofs.SeparableLogisticTimerLift
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle
open scoped RealInnerProductSpace
variable {k : ℕ}

noncomputable def blend (F : Model k) : (ℝ × centerSpace F) →ₗ[ℝ] Space (Site k) where
  toFun p := (p.1/Real.sqrt F.s) • axis F + p.2.val
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_div,add_smul,Submodule.coe_add];abel
  map_smul' a b := by simp [smul_add,smul_smul,mul_div_assoc]

lemma reproject (F : Model k) (h : (∑ i : Site k,F.π i.1)=1) (i : Site k) :
    blend F (F.s,centeredRow F h i)=rowVec F i := by
  have sq := Real.sq_sqrt F.hs.le
  have D := (Real.sqrt_pos.mpr F.hs).ne'
  have e : F.s/Real.sqrt F.s = Real.sqrt F.s := by rw [div_eq_iff D]; linarith only [sq,pow_two (Real.sqrt F.s)]
  change (F.s/Real.sqrt F.s) • axis F+(rowVec F i-Real.sqrt F.s • axis F)=_
  rw [e]; abel

lemma scalar (F : Model k) (h : (∑ i : Site k,F.π i.1)=1) (p : ℝ × centerSpace F) (i : Site k) :
    ⟪blend F p,rowVec F i⟫=p.1+⟪p.2,centeredRow F h i⟫ := by
  change ⟪(p.1/Real.sqrt F.s) • axis F+p.2.val,rowVec F i⟫=p.1+⟪p.2.val,rowVec F i-Real.sqrt F.s • axis F⟫
  rw [inner_add_left,real_inner_smul_left,(projected F h).2 i,div_mul_cancel₀ _ (Real.sqrt_pos.mpr F.hs).ne',
    inner_sub_right,real_inner_smul_right,p.2.property.2,mul_zero,sub_zero]

lemma visible (F : Model k) (h : (∑ i : Site k,F.π i.1)=1) (p : ℝ × centerSpace F) :
    |p.1|≤Real.sqrt F.s*‖blend F p‖ := by
  have e : Real.sqrt F.s*⟪blend F p,axis F⟫=p.1 := by
    change Real.sqrt F.s*⟪(p.1/Real.sqrt F.s) • axis F+p.2.val,axis F⟫=_
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,(projected F h).1,p.2.property.2]
    field_simp [(Real.sqrt_pos.mpr F.hs).ne']; ring
  rw [←e,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (by simpa only [(projected F h).1,mul_one] using abs_real_inner_le_norm (blend F p) (axis F)) (Real.sqrt_nonneg _)

noncomputable def delta (F : Model k) (h : (∑ i : Site k,F.π i.1)=1) (a : Site k→ℝ) (p : ℝ × centerSpace F) :=
  p - ∑ i,(a i*(p.1+⟪p.2,centeredRow F h i⟫)) • (F.s,centeredRow F h i)

lemma conjugate (F : Model k) (h : (∑ i : Site k,F.π i.1)=1) (a : Site k→ℝ) (p : ℝ × centerSpace F) :
    blend F (delta F h a p)=blend F p-∑ i,(a i*⟪blend F p,rowVec F i⟫) • rowVec F i := by
  simp only [delta,map_sub,map_sum,map_smul,reproject,scalar F h]

lemma pure (F : Model k) (h : (∑ i : Site k,F.π i.1)=1) (r : ℝ) :
    Real.sqrt F.s*‖blend F (r,0)‖=|r| := by
  change Real.sqrt F.s*‖(r/Real.sqrt F.s) • axis F+0‖=_
  rw [add_zero,norm_smul,Real.norm_eq_abs,(projected F h).1,mul_one,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  field_simp [(Real.sqrt_pos.mpr F.hs).ne']

lemma axial_forcing (F : Model k) (h : (∑ i : Site k,F.π i.1)=1) (x : ℕ → Node F) {T : ℕ}
    (hm : ∀ t<T,Move F (x t) (x (t+1))) (p : ℕ → ℝ × centerSpace F) (r : ℕ → ℝ)
    (hstart : (p 0).2=0) (he : ∀ t<T,p t+(F.s*r t,0)=delta F h (d F x t) (p (t+1))) :
    ∀ j≤T,|(p j).1|≤4*(|(p 0).1|+F.s*(∑ t ∈ Finset.range T,|r t|)) := by
  let e := fun t : ℕ => blend F (F.s*r t,0)
  have H := LongTails.Proofs.SeparableLogisticCoreDifferential.stable F x T (fun t => w F (x t))
    (fun t => blend F (p t)) e hm (fun t _ => scores F (x t)) (fun t ht => by
      have H := congrArg (blend F) (he t ht)
      simpa only [map_add,conjugate,e,d] using H)
  have base : blend F (p 0)=blend F ((p 0).1,0) := congrArg (blend F) (Prod.ext rfl hstart)
  have sum : Real.sqrt F.s*(∑ t ∈ Finset.range T,‖e t‖)=F.s*(∑ t ∈ Finset.range T,|r t|) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    simp only [e,pure F h,abs_mul,abs_of_pos F.hs]
  intro j hj
  apply (visible F h (p j)).trans
  have W := mul_le_mul_of_nonneg_left (H j hj) (Real.sqrt_nonneg F.s)
  rw [base] at W
  nlinarith only [W,pure F h (p 0).1,sum]

end LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticIncidence LongTails.Proofs.SeparableLogisticTimerLift
open LongTails.Proofs.SeparableLogisticWarmTransition
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle
open scoped RealInnerProductSpace
variable {k : ℕ}

noncomputable def off (F : Model k) (hm : (∑ i : Site k,F.π i.1)=1) (a : Site k→ℝ) := ∑ i,a i • centeredRow F hm i

noncomputable def linear (F : Model k) (hm : (∑ i : Site k,F.π i.1)=1) (a : Site k→ℝ) : centerSpace F→ₗ[ℝ]ℝ where
  toFun v := ⟪v,off F hm a⟫
  map_add' := by intro x y; exact inner_add_left ..
  map_smul' := by intro c x; exact real_inner_smul_left ..

lemma coordinate (F : Model k) (hm : (∑ i : Site k,F.π i.1)=1) (a : Site k→ℝ) (u : ℝ) (v : centerSpace F) :
    delta F hm a (u,v)=(u-F.s*((∑ i,a i)*u+linear F hm a v),matrix (centeredRow F hm) a v-u • off F hm a) := by
  have decomp (i : Site k) : (a i*(u+⟪v,centeredRow F hm i⟫)) • centeredRow F hm i =
    u • (a i • centeredRow F hm i)+(a i*⟪v,centeredRow F hm i⟫) • centeredRow F hm i := by rw [smul_smul,←add_smul];congr 1;ring
  apply Prod.ext
  · have innerOff : ⟪v,off F hm a⟫=∑ i,a i*⟪v,centeredRow F hm i⟫ := by
      rw [off,inner_sum];apply Finset.sum_congr rfl; intro i _
      change ⟪v.val,(a i) • (centeredRow F hm i).val⟫=a i*⟪v.val,(centeredRow F hm i).val⟫
      exact real_inner_smul_right ..
    change u - (∑ i,(a i*(u+⟪v,centeredRow F hm i⟫)) • (F.s,centeredRow F hm i)).1 = u-F.s*((∑ i,a i)*u+⟪v,off F hm a⟫)
    rw [innerOff,Prod.fst_sum,Finset.sum_mul,mul_add,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change a i*(u+⟪v,centeredRow F hm i⟫)*F.s=_
    ring
  · simp only [delta,Prod.snd_sub,Prod.snd_sum,Prod.smul_snd,decomp,Finset.sum_add_distrib,
      ←Finset.smul_sum,matrix,LinearMap.coe_mk,AddHom.coe_mk,off]
    abel

lemma matrix_center (F : Model k) (hm : (∑ i : Site k,F.π i.1)=1) (hs : F.s<1) (a : Site k→ℝ) (v : centerSpace F) :
    matrix (unitRow F hm) (fun i => (1-F.s)*a i) v=matrix (centeredRow F hm) a v := by
  change v-_ = v-_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let q := (Real.sqrt (1-F.s))⁻¹
  have read : ⟪v,q • centeredRow F hm i⟫=q*⟪v,centeredRow F hm i⟫ := by
    change ⟪v.val,q • (centeredRow F hm i).val⟫=q*⟪v.val,(centeredRow F hm i).val⟫
    exact real_inner_smul_right ..
  rw [unitRow,read,smul_smul]
  dsimp only [q]
  congr 1
  have he := Real.sq_sqrt (sub_pos.mpr hs).le
  have hq : ((Real.sqrt (1-F.s))⁻¹)^2*(1-F.s)=1 := by rw [inv_pow,he,inv_mul_cancel₀ (sub_pos.mpr hs).ne']
  calc _ = (((Real.sqrt (1-F.s))⁻¹)^2*(1-F.s))*(a i*⟪v,centeredRow F hm i⟫) := by ring
       _ = _ := by rw [hq,one_mul]

lemma off_bound (F : Model k) (hm : (∑ i : Site k,F.π i.1)=1) (a : Site k→ℝ)
    (ha : ∀ i,0≤a i) : ‖off F hm a‖≤ ∑ i,a i := by
  unfold off
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha i),centered_length]
  apply mul_le_of_le_one_right (ha i)
  apply Real.sqrt_le_one.mpr
  linarith only [F.hs]

lemma split_step (F : Model k) (hm : (∑ i : Site k,F.π i.1)=1) (a : Site k→ℝ)
    (x y r : ℝ) (z w e : centerSpace F) :
    (x,z)+(F.s*r,e)=delta F hm a (y,w) ↔
    x+F.s*r=y-F.s*((∑ i,a i)*y+linear F hm a w) ∧
      matrix (centeredRow F hm) a w=z+e+y • off F hm a := by
  rw [coordinate,Prod.ext_iff]
  constructor
  · rintro ⟨h,h'⟩; refine ⟨h,?_⟩
    change z+e=matrix (centeredRow F hm) a w-y • off F hm a at h'
    exact ((eq_sub_iff_add_eq).mp h').symm
  · rintro ⟨h,h'⟩; refine ⟨h,?_⟩
    change z+e=_;rw [h'];abel

end LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticIncidence LongTails.Proofs.SeparableLogisticTimerLift
open LongTails.Proofs.SeparableLogisticWarmTransition
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle
open scoped RealInnerProductSpace
variable {k : ℕ}

lemma coupled (F : Model k) (x : ℕ → Node F) {T : ℕ} (hm : ∀ t<T,Move F (x t) (x (t+1)))
    (hn : (∑ i : Site k,F.π i.1)=1) (hs : F.s≤1/2) {p : ℝ} (hp : 0<p) (hπ : ∀ i,p≤F.π i)
    {m b : ℕ} (hm' : 0<m) (hb : ∀ i,F.m i/4<drift F.env i*(b:ℝ))
    (hc : 4*(8:ℝ)^2*(2*(2*(4*((2*k+1:ℕ):ℝ)/(p^2*F.b/8)))*((b:ℝ)+1))*64 ≤ (m:ℝ))
    (A r : ℕ → ℝ) (z e : ℕ → centerSpace F) (B h J : ℝ) (hB : 0≤B) (hh : 0≤h) (hJ : 0≤J)
    (hT : F.s*(T:ℝ)≤J) (hcap : ∀ t<T,(∑ i,d F x t i)≤h)
    (he : ∀ t<T,‖e t‖≤B) (hr : ∀ t<T,|r t|≤B)
    (hpath : ∀ t<T,(A t,z t)+(F.s*r t,e t)=delta F hn (d F x t) (A (t+1),z (t+1))) :
    let K := 32*((m*(b+1):ℕ):ℝ)
    let D := K*(‖z 0‖+B)
    let X := 4*(|A 0|+J*(B+h*D))
    ∀ j≤T,|A j|≤X ∧ ‖z j‖≤K*(‖z 0‖+B+X*h) := by
  let K := 32*((m*(b+1):ℕ):ℝ)
  let Q := fun t => matrix (centeredRow F hn) (d F x t)
  have hs' : F.s<1 := by linarith
  obtain ⟨cert,cold⟩ := certified F x hm hn hs
  obtain ⟨I,hI⟩ : ∃ I : ℕ→(centerSpace F→ₗ[ℝ]centerSpace F),∀ t<T,∀ v,Q t (I t v)=v := by
    have H (t : ℕ) : ∃ J : centerSpace F→ₗ[ℝ]centerSpace F, t<T → ∀ v,Q t (J v)=v := by
      by_cases ht : t<T
      · obtain ⟨J,hJ⟩ := inverse_exists (unitRow F hn) (fun i => (1-F.s)*d F x t i) (x (t+1)).p
          cert.normalized (cert.positive t ht) (show 2≤_ by linarith only [cert.hot t ht]) (cold t ht)
        exact ⟨J,fun _ v => ((matrix_center F hn hs' _ _).symm.trans (hJ v))⟩
      · exact ⟨LinearMap.id,fun q => (ht q).elim⟩
    choose I hI using H
    exact ⟨I,hI⟩
  let z₀ (t : ℕ) : centerSpace F := Nat.rec (motive:=fun _ => centerSpace F) (z 0) (fun t v => I t (v+e t)) t
  have hbase (t : ℕ) (ht : t<T) : Q t (z₀ (t+1))=z₀ t+e t := hI t ht _
  have positive (t i) : 0≤d F x t i := mul_nonneg (F.positive i).le (LongTails.Proofs.SeparableLogisticSecants.positive _).le
  have hvec (t : ℕ) (ht : t<T) : ‖off F hn (d F x t)‖≤h := (off_bound F hn _ (positive t)).trans (hcap t ht)
  have hlin (t : ℕ) (ht : t<T) (v : centerSpace F) : |linear F hn (d F x t) v|≤h*‖v‖ := by
    exact (abs_real_inner_le_norm v _).trans (by simpa only [mul_comm h] using mul_le_mul_of_nonneg_left (hvec t ht) (norm_nonneg v))
  have steps (t : ℕ) (ht : t<T) := (split_step F hn _ _ _ _ _ _ _).mp (hpath t ht)
  have inc : (1:ℝ) ≤ ((m*(b+1):ℕ):ℝ) := by exact_mod_cast (show 1≤m*(b+1) from Nat.mul_pos hm' (by omega))
  have center (u f : ℕ→centerSpace F) (D : ℝ) (hD : 0≤D) (hu : ∀ t<T,‖f t‖ ≤ D)
      (hu' : ∀ t<T,Q t (u (t+1))=u t+f t) (j : ℕ) (hj : j≤T) : ‖u j‖≤K*(‖u 0‖+D) := by
    have H := center_stability F x hm hn hs hp hπ hm' hb hc u hD (fun t ht => by
      rw [matrix_center F hn hs'];change ‖Q t _-u t‖≤_;rw [hu' t ht,add_sub_cancel_left];exact hu t ht) j hj
    dsimp only [K]
    nlinarith only [H,mul_le_mul_of_nonneg_right inc (norm_nonneg (u 0)),norm_nonneg (u 0)]
  have full (v : ℕ→centerSpace F) (r' : ℕ→ℝ) (hz : v 0=0)
      (hA : ∀ t<T,A t+F.s*r' t=A (t+1)-F.s*((∑ i,d F x t i)*A (t+1)+linear F hn (d F x t) (v (t+1))))
      (hv : ∀ t<T,Q t (v (t+1))=v t+A (t+1) • off F hn (d F x t))
      (j : ℕ) (hj : j≤T) : |A j|≤4*(|A 0|+F.s*∑ t ∈ Finset.range T,|r' t|) := by
    apply axial_forcing F hn x hm (fun t => (A t,v t)) r' hz _ j hj
    intro t ht
    apply (split_step F hn _ _ _ _ _ _ _).mpr
    exact ⟨hA t ht,by simpa using hv t ht⟩
  exact LongTails.Proofs.SeparableLogisticExtremeMargin.Axial.split T Q (fun t => linear F hn (d F x t)) (fun t => ∑ i,d F x t i)
    r A (fun t => off F hn (d F x t)) z z₀ e F.s K h J B F.hs.le (by dsimp [K];positivity)
    hh hJ hB hT hvec hlin hr he (fun t ht => (steps t ht).1) (fun t ht => (steps t ht).2) rfl hbase center full

end LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticIncidence LongTails.Proofs.SeparableLogisticTimerLift
open LongTails.Proofs.SeparableLogisticPhysicalCurvature LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle
open scoped RealInnerProductSpace
variable {k : ℕ}

lemma blend_inj (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) : Function.Injective (blend F) := by
  intro p q he
  have zero : blend F (p-q)=0 := by rw [map_sub,he,sub_self]
  have hp := visible F hn (p-q)
  rw [zero,norm_zero,mul_zero,abs_nonpos_iff] at hp
  have hv : (p-q).2.val=0 := by
    change ((p-q).1/Real.sqrt F.s) • axis F + (p-q).2.val=0 at zero
    simpa only [hp,zero_div,zero_smul,zero_add] using zero
  apply Prod.ext
  · exact sub_eq_zero.mp hp
  · apply Subtype.ext; exact sub_eq_zero.mp hv

noncomputable def jac (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (a : Site k→ℝ) :
    (ℝ × centerSpace F)→ₗ[ℝ](ℝ × centerSpace F) where
  toFun := delta F hn a
  map_add' u v := by
    apply blend_inj F hn
    simp only [map_add,conjugate,inner_add_left,mul_add,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    apply blend_inj F hn
    simp only [map_smul,conjugate,real_inner_smul_left,smul_sub,Finset.smul_sum,smul_smul]
    congr 1;apply Finset.sum_congr rfl;intro i _;rw [mul_left_comm];rfl

lemma jac_bij (F : Model k) (x : ℕ→Node F) (t : ℕ) (hstep : Move F (x t) (x (t+1)))
    (hn : (∑ i : Site k,F.π i.1)=1) : Function.Bijective (jac F hn (d F x t)) := by
  let i := (x (t+1)).p
  have hguard := guards F x t hstep _ (scores F (x (t+1)))
  have hi : 2≤d F x t i := by have H : 16≤d F x t i := hguard.1;linarith
  have hc : ∑ j∈Finset.univ.erase i,d F x t j≤1/2 := hguard.2.2.2.trans (by norm_num)
  have hp (j) : 0≤d F x t j := mul_nonneg (F.positive j).le (LongTails.Proofs.SeparableLogisticSecants.positive _).le
  have hinj : Function.Injective (jac F hn (d F x t)) := by
    intro u v he
    apply blend_inj F hn
    have hz : jac F hn (d F x t) (u-v)=0 := by rw [map_sub,he,sub_self]
    change delta F hn (d F x t) (u-v)=0 at hz
    have ez := congrArg (blend F) hz
    rw [conjugate,map_zero] at ez
    have H := inverse_norm (rowVec F) (d F x t) i (unit_length F) hp hi hc (blend F (u-v))
    change matrix (rowVec F) (d F x t) (blend F (u-v))=0 at ez
    rw [ez,norm_zero,mul_zero,map_sub] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  exact ⟨hinj,LinearMap.surjective_of_injective hinj⟩

lemma drive (F : Model k) (x : ℕ→Node F) {T : ℕ} (hm : ∀ t<T,Move F (x t) (x (t+1)))
    (hn : (∑ i : Site k,F.π i.1)=1) :
    ∃ J : ℕ→(ℝ × centerSpace F)→ₗ[ℝ](ℝ × centerSpace F),∀ t<T,∀ p,delta F hn (d F x t) (J t p)=p := by
  classical
  let J := fun t => if ht : t<T then (LinearEquiv.ofBijective (jac F hn (d F x t)) (jac_bij F x t (hm t ht) hn)).symm.toLinearMap else LinearMap.id
  refine ⟨J,fun t ht p => ?_⟩
  rw [show J t=(LinearEquiv.ofBijective (jac F hn (d F x t)) (jac_bij F x t (hm t ht) hn)).symm.toLinearMap by simp [J,ht]]
  exact (LinearEquiv.ofBijective (jac F hn (d F x t)) (jac_bij F x t (hm t ht) hn)).apply_symm_apply p

noncomputable def run (F : Model k)
    (J : ℕ→(ℝ × centerSpace F)→ₗ[ℝ](ℝ × centerSpace F))
    (r : ℕ → ℝ) (e : ℕ → centerSpace F) (t : ℕ) : ℝ × centerSpace F :=
  Nat.rec (motive:=fun _ => ℝ × centerSpace F) 0 (fun j v => J j (v+(F.s*r j,e j))) t

lemma run_zero (F : Model k) (J r e) : run F J r e 0=0 := rfl

lemma run_step (F : Model k) (x : ℕ→Node F) (hn : (∑ i : Site k,F.π i.1)=1)
    (J : ℕ→(ℝ × centerSpace F)→ₗ[ℝ](ℝ × centerSpace F)) (r e) (t : ℕ)
    (hj : ∀ v,delta F hn (d F x t) (J t v)=v) :
    run F J r e t+(F.s*r t,e t)=delta F hn (d F x t) (run F J r e (t+1)) :=
  (hj _).symm

lemma run_sub (F : Model k) (J r r' e e') (j : ℕ) :
    run F J r e j-run F J r' e' j=run F J (r-r') (e-e') j := by
  induction j with
  | zero => simp only [run_zero,sub_self]
  | succ j ih =>
    change J j (_+_)-J j (_+_)=J j (_+_)
    rw [←map_sub]
    congr 1
    change run F J r e j+(F.s*r j,e j)-(run F J r' e' j+(F.s*r' j,e' j))=run F J (r-r') (e-e') j+(F.s*(r j-r' j),e j-e' j)
    rw [show run F J r e j+(F.s*r j,e j)-(run F J r' e' j+(F.s*r' j,e' j))=
      (run F J r e j-run F J r' e' j)+(F.s*r j-F.s*r' j,e j-e' j) by
       apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> abel]
    rw [ih,mul_sub]

end LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticIncidence LongTails.Proofs.SeparableLogisticTimerLift
open LongTails.Proofs.SeparableLogisticWarmTransition
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle
open scoped RealInnerProductSpace
variable {k : ℕ}

lemma output_scale {K h B : ℝ} (hh : 2≤h) (hK : 1≤K) (hB : 0≤B) :
    4*(h*(B+h*(K*B)))≤8*h^2*K*B ∧ K*(B+4*(h*(B+h*(K*B)))*h)≤16*h^3*K^2*B := by
  have h0 : 0≤h := by linarith
  have k0 : 0≤K := by linarith
  have hp := mul_le_mul (show 1≤h by linarith only [hh]) hK (by norm_num) (by linarith only [hh])
  have hr : h ≤ h^2*K := by nlinarith only [mul_le_mul_of_nonneg_left hp (show 0≤h by linarith only [hh])]
  have h₂ : K≤h^3*K^2 := by
    have H : 1≤h^3 := one_le_pow₀ (by linarith only [hh])
    nlinarith only [mul_le_mul H hK (by norm_num) (by positivity : 0≤h^3),mul_le_mul_of_nonneg_left (show 1≤h^3*K by nlinarith only [mul_le_mul H hK (by norm_num) (by positivity : 0≤h^3)]) (show 0≤K by linarith)]
  have h' : K*h^2 ≤ h^3*K^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hp (show 0≤K*h^2 by positivity)]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_right hr hB,mul_le_mul_of_nonneg_right h₂ hB,mul_le_mul_of_nonneg_right h' hB,show 0≤h^3*K^2*B by positivity]

lemma solution {T : ℕ} (F : Model k) (x : ℕ→Node F) (hm : ∀ t<T,Move F (x t) (x (t+1)))
    (hn : (∑ i : Site k,F.π i.1)=1) (hs : F.s≤1/2) {p : ℝ} (hp : 0<p) (hπ : ∀ i,p≤F.π i)
    {m b : ℕ} (hm' : 0<m) (hb : ∀ i,F.m i/4<drift F.env i*(b:ℝ))
    (hc : 4*(8:ℝ)^2*(2*(2*(4*((2*k+1:ℕ):ℝ)/(p^2*F.b/8)))*((b:ℝ)+1))*64 ≤ (m:ℝ))
    {h : ℝ} (hh : 2≤h) (hT : F.s*(T:ℝ)≤h) (hcap : ∀ t<T,(∑ i,d F x t i)≤h) :
    ∃ J : ℕ→(ℝ × centerSpace F)→ₗ[ℝ](ℝ × centerSpace F),
      (∀ t<T,∀ v,delta F hn (d F x t) (J t v)=v) ∧
      ∀ (r : ℕ→ℝ) (e : ℕ→centerSpace F) (B : ℝ),0≤B →
        (∀ t<T,|r t|≤B) → (∀ t<T,‖e t‖≤B) →
        let K := 32*((m*(b+1):ℕ):ℝ)
        ∀ j≤T,|(run F J r e j).1|≤8*h^2*K*B ∧ ‖(run F J r e j).2‖≤16*h^3*K^2*B := by
  obtain ⟨J,hJ⟩ := drive F x hm hn
  refine ⟨J,hJ,?_⟩
  intro r e B hB hr he K
  let v := run F J r e
  have H := coupled F x hm hn hs hp hπ hm' hb hc (fun t => (v t).1) r (fun t => (v t).2) e
    B h h hB (by linarith) (by linarith) hT hcap he hr (fun t ht => run_step F x hn J r e t (hJ t ht))
  have hnat : 1≤m*(b+1) := Nat.mul_pos hm' (by omega)
  have hK : 1≤K := by
    have : 1≤((m*(b+1):ℕ):ℝ) := by exact_mod_cast hnat
    dsimp only [K];linarith
  have hsc := output_scale hh hK hB
  intro j hj
  have H' := H j hj
  change |(v j).1|≤_ ∧ ‖(v j).2‖≤_ at H'
  have init : v 0=0 := rfl
  rw [init] at H'
  simp only [Prod.fst_zero,Prod.snd_zero,abs_zero,norm_zero,zero_add] at H'
  exact ⟨H'.1.trans hsc.1,H'.2.trans hsc.2⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
