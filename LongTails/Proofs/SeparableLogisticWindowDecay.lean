import LongTails.Proofs.SeparableLogisticSelectedMass

namespace LongTails.Proofs.SeparableLogisticWindowDecay

open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticPrefixCharge
open LongTails.Proofs.SeparableLogisticSelectedMass
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

noncomputable def capped (a : ℕ → ℝ) (b : ℝ) (T : ℕ) :=
  b+accum (fun i => min (a i) b) T

lemma reduce {S g : ℝ} {d : ℕ} (hg : 0<g) (hd : 0<d) (hdepth : 2^23 ≤ g^2*(d:ℝ)^3)
    (henergy : (g*S)^2 ≤ 32*d) : S ≤ (d:ℝ)^2/512 := by
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  have hh := mul_le_mul_of_nonneg_right hdepth hdp.le
  by_contra! h
  have hs := mul_lt_mul_of_pos_left h hg
  have hh' := pow_lt_pow_left₀ hs (by positivity : 0≤g*((d:ℝ)^2/512)) (by decide : 2≠0)
  nlinarith only [henergy,hh,hh']

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma window (x : ι → E) (u : E) {B A g b : ℝ} (hB : 0<B) (hA : 0≤A) (hg : 0<g)
    (hb : 0<b) (hb' : b<1/2) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) (hs : ∀ i,g≤⟪u,x i⟫)
    {d : ℕ} (hd : 2≤d) (hdepth : 2^23 ≤ g^2*(d:ℝ)^3)
    (hscale : 2^d*(2*(A/B)) ≤ b) (T : ℕ)
    (hcut : ∀ j<T,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B j)^2) :
    capped (mass x B) (b/(2^d)^2) T ≤ capped (mass x B) b T/2 := by
  let a := mass x B
  let D := (2:ℝ)^d
  let w := fun t => if D*a t ≤ b then a t else 0
  have ha (t : ℕ) : 0≤a t := Finset.sum_nonneg fun _ _ => Real.sigmoid_nonneg _
  have hw (t : ℕ) : 0≤w t := by dsimp only [w]; split <;> first | exact ha t | rfl
  have hwa (t : ℕ) : w t≤a t := by dsimp only [w]; split <;> first | rfl | exact ha t
  let e := fun i => 3*(a i)^2+2*(A/B)*a i
  have hP (t : ℕ) (ht : t<T) (hw' : 0<w t) :
      (∑ j ∈ Finset.range d,prefixMass a (accum e) a (b/2^j) t) ≤ (d:ℝ)^2/512 := by
    have hm : D*a t ≤ b := by by_contra h; simp [w,h] at hw'
    have h := angular x u hB hA hg.le hb hb' hu hx hs d t (fun j hj => hcut j (by omega)) hscale hm
    let P := fun j : ℕ => prefixMass a (accum e) a (b/2^j) t
    change ∑ j ∈ Finset.range d,(g*P j)^2 ≤ 32 at h
    have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range d) (fun _ => (1:ℝ)) (fun j => g*P j)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hC
    rw [← Finset.mul_sum] at hC
    apply reduce hg (by omega) hdepth
    exact hC.trans (by simpa only [mul_comm (d:ℝ)] using mul_le_mul_of_nonneg_left h (by positivity : 0≤(d:ℝ)))
  have H := aggregate a w hw hwa hb (by positivity : 0≤2*(A/B)) d T hscale (q:=(d:ℝ)/256) hP
  let M := accum (fun t => min (a t) b) T
  have hM : 0≤M := Finset.sum_nonneg fun i _ => le_min (ha i) hb.le
  have hdp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hwM : accum w T ≤ (b+M)/8 := by
    apply le_of_mul_le_mul_left (a:=(d:ℝ)^2) _ (sq_pos_of_pos hdp)
    change _ ≤ 2*((d:ℝ)^2/512)*accum w T+((d:ℝ)/256)^2*(2*b+13*M) at H
    nlinarith only [H,mul_nonneg (sq_nonneg (d:ℝ)) hM,mul_nonneg (sq_nonneg (d:ℝ)) hb.le]
  have hD : 4 ≤ D := by
    simpa only [D,show (2:ℝ)^2=4 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd
  have hD' : 0<D := by positivity
  have hdb : b/D^2 ≤ b/4 := by
    apply div_le_div_of_nonneg_left hb.le (by norm_num)
    nlinarith only [hD,sq_nonneg (D-2)]
  have hpart (t : ℕ) : min (a t) (b/D^2) ≤ w t+min (a t) b/4 := by
    dsimp only [w]
    by_cases h : D*a t ≤ b
    · rw [ite_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity [le_min (ha t) hb.le]))
    · rw [ite_eq_right h,zero_add]
      apply (min_le_right _ _).trans
      rw [le_div_iff₀ (by norm_num),le_min_iff]
      constructor
      · rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hD')]
        nlinarith only [mul_le_mul_of_nonneg_right hD (mul_nonneg hD'.le (ha t)),le_of_not_ge h]
      · linarith only [hdb]
  have htotal := Finset.sum_le_sum (s:=Finset.range T) fun t _ => hpart t
  simp only [Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul] at htotal
  change capped a (b/D^2) T ≤ capped a b T/2
  unfold capped
  change _ ≤ (b+M)/2
  have htotal' : accum (fun i => min (a i) (b/D^2)) T ≤ accum w T+M/4 := by
    simpa only [accum,M,div_eq_mul_inv] using htotal
  linarith only [htotal',hwM,hdb,hM,hb]

end LongTails.Proofs.SeparableLogisticWindowDecay
