import LongTails.Proofs.SeparableLogisticCellPrefix
import LongTails.Proofs.SeparableLogisticScaleCharge

namespace LongTails.Proofs.SeparableLogisticGridCost

open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticEnergyGrid
open LongTails.Proofs.SeparableLogisticCellPrefix
open LongTails.Proofs.SeparableLogisticScaleCharge

lemma count (a e E : ℕ → ℝ) (he : ∀ t,0≤e t) (hm : Monotone E) (hn : ∀ t,0≤E t)
    (hs : ∀ t,E (t+1)=E t+e t) {z : ℝ} (hz : 0<z) (T : ℕ) :
    z*accum (jump (cell E z)) T ≤ z+2*accum (fun t => charge a e z t/z) T := by
  have H : ∀ t,z^2*accum (jump (cell E z)) t+residual E z t ≤
      residual E z 0+2*accum (charge a e z) t := by
    intro t; induction t with
    | zero => simp [accum]
    | succ t ih =>
      have h := one_cut (a:=a) hz hm hn t (hs t)
      change z^2*jump (cell E z) t+_ ≤ _ at h
      have hp : (if z<a t then 2*z^2 else e t) ≤ 2*charge a e z t := by
        dsimp only [charge]; split
        · rfl
        · linarith only [he t]
      rw [accum_succ,accum_succ]
      nlinarith only [ih,h,hp]
  have hq : accum (fun t => charge a e z t/z) T=accum (charge a e z) T/z := by
    simp only [accum,div_eq_mul_inv,Finset.sum_mul]
  rw [hq]
  apply le_of_mul_le_mul_right (a:=z) _ hz
  rw [add_mul,mul_assoc 2,div_mul_cancel₀ _ hz.ne']
  nlinarith only [H T,(remainder hz T (hn T)).1,(remainder hz 0 (hn 0)).2]

lemma scale_resource (a E : ℕ → ℝ) {K b : ℝ} (ha : ∀ t,0≤a t) (hK : 0≤K) (hb : 0<b)
    (hm : Monotone E) (hn : ∀ t,0≤E t) (hs : ∀ t,E (t+1)=E t+(3*(a t)^2+K*a t))
    (d T : ℕ) (hcut : 2^d*K≤b) :
    (∑ j ∈ Finset.range d,(b/2^j)*(1+accum (jump (cell E (b/2^j))) T)) ≤
      2*(2*b+13*accum (fun t => min (a t) b) T) := by
  let e := fun t => 3*(a t)^2+K*a t
  have he (t : ℕ) : 0≤e t := by dsimp [e]; specialize ha t; positivity
  let z := fun j : ℕ => b/2^j
  have hh (j : ℕ) : z j*(1+accum (jump (cell E (z j))) T) ≤
      2*(z j+accum (fun t => charge a e (z j) t/z j) T) := by
    linarith only [count a e E he hm hn hs (show 0<z j by dsimp [z]; positivity) T]
  have h := Finset.sum_le_sum (s:=Finset.range d) fun j _ => hh j
  rw [← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (resource a ha hb hK d T hcut) (by norm_num))

lemma selected (a E w : ℕ → ℝ) {b K q L : ℝ} (hw : ∀ t,0≤w t) (hwa : ∀ t,w t≤a t)
    (hK : 0≤K) (hb : 0<b) (hm : Monotone E) (hn : ∀ t,0≤E t)
    (hs : ∀ t,E (t+1)=E t+(3*(a t)^2+K*a t)) (d T : ℕ) (hcut : 2^d*K≤b)
    (hsmall : ∀ t<T,2^d*w t ≤ b)
    (hP : ∀ t<T,0<w t → (∑ j ∈ Finset.range d,before a (cell E (b/2^j)) (b/2^j) t) ≤ L) :
    2*q*d*accum w T ≤ 2*(L+1)*accum w T+2*q^2*(2*b+13*accum (fun t => min (a t) b) T) := by
  let z := fun j : ℕ => b/2^j
  let P := fun j t => before a (cell E (z j)) (z j) t
  have ha (t : ℕ) : 0≤a t := (hw t).trans (hwa t)
  have H := Finset.sum_le_sum (s:=Finset.range d) fun j _ =>
    weighted a w hw hwa _ (monotone E hm (z j)) (show 0<z j by dsimp [z]; positivity) q T
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at H
  have hc := scale_resource a E ha hK hb hm hn hs d T hcut
  have hcost : (∑ j ∈ Finset.range d,q^2*z j*(1+accum (jump (cell E (z j))) T)) ≤
      2*q^2*(2*b+13*accum (fun t => min (a t) b) T) := by
    simp_rw [mul_assoc (q^2),← Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg q)]
  have hp : (∑ j ∈ Finset.range d,accum (fun t => w t*(P j t+w t/z j)) T) ≤ (L+1)*accum w T := by
    unfold accum
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum; intro t ht
    rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_comm (L+1)]
    by_cases hh : 0<w t
    · apply mul_le_mul_of_nonneg_left _ (hw t)
      apply add_le_add (hP t (Finset.mem_range.mp ht) hh)
      have hl := inverse_threshold hb d
      have hq : (∑ j ∈ Finset.range d,w t/z j)=w t*(∑ j ∈ Finset.range d,1/z j) := by
        simp only [div_eq_mul_inv,one_mul,Finset.mul_sum]
      rw [hq]
      apply (mul_le_mul_of_nonneg_left hl (hw t)).trans
      rw [← mul_div_assoc,div_le_one hb,mul_comm]
      exact hsmall t (Finset.mem_range.mp ht)
    · simp [le_antisymm (le_of_not_gt hh) (hw t)]
  nlinarith only [H,hcost,hp]

end LongTails.Proofs.SeparableLogisticGridCost
