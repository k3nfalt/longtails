import LongTails.Proofs.SeparableLogisticGridCost
import LongTails.Proofs.SeparableLogisticCellWeights

namespace LongTails.Proofs.SeparableLogisticGridEpoch

open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticEnergyGrid
open LongTails.Proofs.SeparableLogisticCellPrefix
open LongTails.Proofs.SeparableLogisticGridCost

lemma cheap {d : ℕ} (hd : 64≤d) (a E P : ℕ → ℝ) {K b : ℝ} (ha : ∀ t,0≤a t)
    (hK : 0≤K) (hb : 0<b) (hm : Monotone E) (hn : ∀ t,0≤E t)
    (hs : ∀ t,E (t+1)=E t+(3*(a t)^2+K*a t)) (T : ℕ) (hcut : 2^d*K≤b)
    (hP : ∀ t<T,(∑ j ∈ Finset.range d,before a (cell E (b/2^j)) (b/2^j) t) ≤ P t) :
    accum (fun t => if 2^d*a t≤b ∧ P t≤(d:ℝ)^2/4096 then a t else 0) T ≤
      (b+accum (fun i => min (a i) b) T)/8 := by
  let D := (2:ℝ)^d
  let L := (d:ℝ)^2/4096
  let w := fun t => if D*a t≤b ∧ P t≤L then a t else 0
  have hw (t : ℕ) : 0≤w t := by dsimp only [w]; split <;> first | exact ha t | rfl
  have hwa (t : ℕ) : w t≤a t := by dsimp only [w]; split <;> first | rfl | exact ha t
  have hsmall (t : ℕ) : D*w t≤b := by
    dsimp only [w]; split
    next h => exact h.1
    next _ => simpa using hb.le
  have hp (t : ℕ) (ht : t<T) (h : 0<w t) : _ ≤ L := (hP t ht).trans (by
    by_contra! hn'
    change 0<(if D*a t≤b ∧ P t≤L then a t else 0) at h
    rw [ite_eq_right (fun ⟨_,h₂⟩ => hn'.not_ge h₂)] at h
    exact h.false)
  have H := selected a E w hw hwa hK hb hm hn hs d T hcut (fun t _ => hsmall t) hp (q:=(d:ℝ)/512)
  have hd' : (64:ℝ)≤d := by exact_mod_cast hd
  have hdsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤64) hd' 2
  have hw' : 0≤accum w T := Finset.sum_nonneg fun t _ => hw t
  let M := accum (fun t => min (a t) b) T
  have hM : 0≤M := Finset.sum_nonneg fun t _ => le_min (ha t) hb.le
  change accum w T ≤ (b+M)/8
  apply le_of_mul_le_mul_left (a:=(d:ℝ)^2) _ (sq_pos_of_pos (by linarith only [hd']))
  change _ ≤ 2*((d:ℝ)^2/4096+1)*accum w T+2*((d:ℝ)/512)^2*(2*b+13*M) at H
  nlinarith only [H,mul_le_mul_of_nonneg_right hdsq hw',
    mul_nonneg (sq_nonneg (d:ℝ)) hM,mul_nonneg (sq_nonneg (d:ℝ)) hb.le]

lemma point_cost {b x v : ℝ} (hb : 0<b) (hx : 0≤x) (hv : 0≤v) {d : ℕ} (hd : 64≤d) :
    Real.exp (-(16384/(d:ℝ)^2)*v)*min x (b/((2:ℝ)^d)^2) ≤
      (if 2^d*x≤b ∧ v≤(d:ℝ)^2/4096 then x else 0)+min x b/16 := by
  let D := (2:ℝ)^d
  have hD : 16≤D := by
    simpa only [D,show (2:ℝ)^4=16 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 4≤d by omega)
  have hD' : 0<D := by positivity
  have hdp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  let tau := 16384/(d:ℝ)^2
  have htau : 0≤tau := by positivity
  have hev : Real.exp (-tau*v)≤1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg htau hv])
  have hbase : b/D^2 ≤ b := div_le_self hb.le (by nlinarith only [hD,sq_nonneg (D-1)])
  have h₀ := le_min hx hb.le
  have hmn : 0≤min x (b/D^2) := le_min hx (by positivity)
  change Real.exp (-tau*v)*min x (b/D^2) ≤ (if D*x≤b ∧ v≤_ then x else 0)+_
  split
  next _ =>
    apply (mul_le_of_le_one_left hmn hev).trans
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  next h =>
    rw [zero_add]
    by_cases hbig : b<D*x
    · apply (mul_le_of_le_one_left hmn hev).trans
      apply (min_le_right _ _).trans
      rw [le_div_iff₀ (by norm_num),le_min_iff,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hD')]
      constructor
      · nlinarith only [hbig,mul_le_mul_of_nonneg_right hD (mul_nonneg hD'.le hx)]
      · rw [div_le_iff₀ (sq_pos_of_pos hD')]
        nlinarith only [mul_le_mul_of_nonneg_right (show 16≤D^2 by nlinarith only [hD,sq_nonneg (D-1)]) hb.le]
    · have hload : (d:ℝ)^2/4096<v := lt_of_not_ge (fun hh => h ⟨le_of_not_gt hbig,hh⟩)
      have ht : 4≤tau*v := by
        dsimp only [tau]; rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hdp)]
        linarith only [hload]
      have h2 : 2≤Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
      have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 4
      have h4' : 16≤Real.exp 4 := by
        simpa only [← Real.exp_nat_mul, Nat.cast_ofNat,mul_one,show (2:ℝ)^4=16 by norm_num] using h4
      have hExp : Real.exp (-tau*v)≤1/16 := by
        rw [neg_mul,Real.exp_neg,inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (h4'.trans (Real.exp_le_exp.mpr ht))
      apply (mul_le_mul_of_nonneg_right hExp hmn).trans
      nlinarith only [min_le_min_left x hbase]

lemma epoch {d : ℕ} (hd : 64≤d) (a E P h : ℕ → ℝ) {K b : ℝ} (ha : ∀ t,0≤a t)
    (hK : 0≤K) (hb : 0<b) (hm : Monotone E) (hn : ∀ t,0≤E t)
    (hs : ∀ t,E (t+1)=E t+(3*(a t)^2+K*a t)) (T : ℕ) (hcut : 2^d*K≤b)
    (hP₀ : ∀ t,0≤P t) (hP : ∀ t<T,(∑ j ∈ Finset.range d,before a (cell E (b/2^j)) (b/2^j) t) ≤ P t)
    (hhead : ∀ t,0≤h t) (hh : accum h T ≤ 1+accum (jump (cell E (b/2^(d-1)))) T) :
    accum (fun t => Real.exp (-(16384/(d:ℝ)^2)*P t)*(min (a t) (b/(2^d)^2)+(b/(2^d)^2)*h t)) T ≤
      (b+accum (fun t => min (a t) b) T)/2 := by
  let D := (2:ℝ)^d
  let z := b/2^(d-1)
  let b' := b/D^2
  let M := accum (fun t => min (a t) b) T
  have hM : 0≤M := Finset.sum_nonneg fun t _ => le_min (ha t) hb.le
  have hD : (512:ℝ)≤D := by
    simpa only [D,show (2:ℝ)^9=512 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 9≤d by omega)
  have hD' : 0<D := by positivity
  have hz : 0<z := by positivity
  have hb' : 0<b' := by positivity
  let w := fun t => if D*a t≤b ∧ P t≤(d:ℝ)^2/4096 then a t else 0
  have hw := cheap hd a E P ha hK hb hm hn hs T hcut hP
  change accum w T ≤ (b+M)/8 at hw
  have hC := scale_resource a E ha hK hb hm hn hs d T hcut
  have hrow (i : ℕ) : 0≤(b/2^i)*(1+accum (jump (cell E (b/2^i))) T) := by
    have h₀ : 0≤accum (jump (cell E (b/2^i))) T := by
      apply Finset.sum_nonneg; intro j _; unfold jump; split <;> norm_num
    positivity
  have hj := (Finset.single_le_sum (s:=Finset.range d) (fun i _ => hrow i)
    (Finset.mem_range.mpr (show d-1<d by omega))).trans hC
  have hJ := (mul_le_mul_of_nonneg_left hh hz.le).trans hj
  have hratio : 512*b'≤z := by
    have hlow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le d 1)
    have h' : b/D≤z := div_le_div_of_nonneg_left hb.le (by positivity) hlow
    apply le_trans _ h'
    change 512*(b/D^2) ≤ b/D
    rw [mul_div_assoc',div_le_div_iff₀ (sq_pos_of_pos hD') hD']
    nlinarith only [mul_le_mul_of_nonneg_right hD (mul_nonneg hb.le hD'.le)]
  have hh' : 0≤accum h T := Finset.sum_nonneg fun t _ => hhead t
  have hboundary : b'*accum h T ≤ (b+M)/8 := by
    change z*accum h T≤2*(2*b+13*M) at hJ
    nlinarith only [hJ,mul_le_mul_of_nonneg_right hratio hh',hM,hb]
  let f := fun t => Real.exp (-(16384/(d:ℝ)^2)*P t)
  have hterm (t : ℕ) : f t*(min (a t) b'+b'*h t) ≤ w t+min (a t) b/16+b'*h t := by
    have h₁ := point_cost hb (ha t) (hP₀ t) hd
    change f t*min (a t) b' ≤ w t+min (a t) b/16 at h₁
    have hf : f t≤1 := by
      apply Real.exp_le_one_iff.mpr
      rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg (by positivity) (hP₀ t))
    change f t*_≤_
    rw [mul_add]
    exact add_le_add h₁ (mul_le_of_le_one_left (mul_nonneg hb'.le (hhead t)) hf)
  have hsum := Finset.sum_le_sum (s:=Finset.range T) fun t _ => hterm t
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,div_eq_mul_inv,← Finset.sum_mul] at hsum
  change accum (fun t => f t*(min (a t) b'+b'*h t)) T ≤ (b+M)/2
  have htot : accum (fun t => f t*(min (a t) b'+b'*h t)) T ≤ accum w T+M/16+b'*accum h T := hsum
  linarith only [htot,hw,hboundary,hb,hM]

end LongTails.Proofs.SeparableLogisticGridEpoch
