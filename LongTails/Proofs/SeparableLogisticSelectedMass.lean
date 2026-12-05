import LongTails.Proofs.SeparableLogisticScaleCharge
import LongTails.Proofs.SeparableLogisticSuffixPacking

namespace LongTails.Proofs.SeparableLogisticSelectedMass

open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticPrefixCharge
open LongTails.Proofs.SeparableLogisticScaleCharge
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

lemma aggregate (a w : ℕ → ℝ) (hw : ∀ t,0≤w t) (hwa : ∀ t,w t≤a t)
    {b K q L : ℝ} (hb : 0<b) (hK : 0≤K) (d T : ℕ) (hcut : 2^d*K ≤ b)
    (hP : ∀ t<T,0<w t →
      (∑ j ∈ Finset.range d,prefixMass a (accum (fun i => 3*(a i)^2+K*a i)) a (b/2^j) t) ≤ L) :
    2*q*d*accum w T ≤ 2*L*accum w T+q^2*(2*b+13*accum (fun i => min (a i) b) T) := by
  let e := fun i => 3*(a i)^2+K*a i
  have ha (t : ℕ) : 0≤a t := (hw t).trans (hwa t)
  have he (t : ℕ) : 0≤e t := by dsimp only [e]; specialize ha t; positivity
  let z := fun j : ℕ => b/2^j
  have H := Finset.sum_le_sum (s:=Finset.range d) fun j _ =>
    selected a e w hw hwa he (show 0<z j by dsimp only [z]; positivity) q T
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at H
  have HR := resource a ha hb hK d T hcut
  change (∑ j ∈ Finset.range d,(z j+accum (fun t => charge a e (z j) t/z j) T)) ≤ _ at HR
  have HP : (∑ j ∈ Finset.range d,accum (fun t => w t*prefixMass a (accum e) a (z j) t) T) ≤ L*accum w T := by
    change (∑ j ∈ Finset.range d, ∑ t ∈ Finset.range T, w t*prefixMass a (accum e) a (z j) t) ≤ L*∑ t ∈ Finset.range T,w t
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum; intro t ht
    rw [← Finset.mul_sum,mul_comm L]
    by_cases h : 0<w t
    · exact mul_le_mul_of_nonneg_left (hP t (Finset.mem_range.mp ht) h) (hw t)
    · simp [le_antisymm (le_of_not_gt h) (hw t)]
  rw [Finset.sum_add_distrib] at HR
  nlinarith only [H,HP,mul_le_mul_of_nonneg_left HR (sq_nonneg q)]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma acc_mass (x : ι → E) (B : ℝ) (t : ℕ) : accum (mass x B) t=total x B t := by
  induction t with
  | zero => simp [accum,total,coeff]
  | succ t ih => rw [accum_succ,ih,total_succ]; rfl

lemma feasible (x : ι → E) {B : ℝ} (hB : 0<B) {t : ℕ} (hm : mass x B t<1/2)
    (i : ι) : 0 ≤ ⟪point x B t,x i⟫ := by
  by_contra! h
  have hi := Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB.le h.le))
  have he : 1/2 ≤ weight x B t i := by simpa only [Real.sigmoid_zero,weight,one_div] using hi
  exact hm.not_ge (he.trans (Finset.single_le_sum (f:=weight x B t) (fun j _ => Real.sigmoid_nonneg _) (Finset.mem_univ i)))

lemma angular (x : ι → E) (u : E) {B A g b : ℝ} (hB : 0<B) (hA : 0≤A) (hg : 0≤g)
    (hb : 0<b) (hb' : b<1/2) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) (hs : ∀ i,g≤⟪u,x i⟫)
    (d t : ℕ) (hcut : ∀ j<t+1,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B j)^2)
    (hscale : 2^d*(2*(A/B)) ≤ b) (hm : 2^d*mass x B t ≤ b) :
    ∑ j ∈ Finset.range d,(g*prefixMass (mass x B) (SeparableLogisticSuffixPacking.energy x B A)
      (mass x B) (b/2^j) t)^2 ≤ 32 := by
  let a := mass x B
  let en := SeparableLogisticSuffixPacking.energy x B A
  let z := fun j : Fin d => b/2^(j:ℕ)
  let s := fun j => start a en (z j) t
  have hz (j : Fin d) : 0<z j := by dsimp [z]; positivity
  have hpow (j : Fin d) : (2:ℝ)^(j:ℕ) ≤ 2^d := pow_le_pow_right₀ (by norm_num) j.isLt.le
  have hmass : 0≤a t := Finset.sum_nonneg fun _ _ => Real.sigmoid_nonneg _
  have hlow (j : Fin d) : a t ≤ z j := (le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right (hpow j) hmass).trans hm)
  have hK : 0≤2*(A/B) := by positivity
  have hsmall (j : Fin d) : 2*(A/B) ≤ z j := (le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right (hpow j) hK).trans hscale)
  have hz' (j : Fin d) : z j ≤ b := div_le_self hb.le (one_le_pow₀ (by norm_num))
  have h := SeparableLogisticSuffixPacking.bound x u hB hg hb hu hx hs (t+1) d s
    (fun j => (start_le a en (z j) t).trans (Nat.le_succ t))
    (fun j _ => feasible x hB (((active (hz j) t (hlow j)).trans (hz' j)).trans_lt hb')) (by
      intro j
      have hE := (retained a en (hz j) t).1
      have heq : en (t+1)=en t+(3*(a t)^2+2*(A/B)*a t) := Finset.sum_range_succ _ _
      change en (t+1)-en (start a en (z j) t) ≤ 8*(z j)^2
      nlinarith only [hE,heq,pow_le_pow_left₀ hmass (hlow j) 2,
        mul_le_mul (hsmall j) (hlow j) hmass (hz j).le,sq_nonneg (z j)]) hcut
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [prefixMass,acc_mass,s,z,a,en,mul_div_assoc] using h

end LongTails.Proofs.SeparableLogisticSelectedMass
