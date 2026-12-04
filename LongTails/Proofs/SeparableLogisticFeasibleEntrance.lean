import LongTails.Proofs.SeparableLogisticAngles
import LongTails.Proofs.SeparableLogisticFeasibleCount
import LongTails.Proofs.SeparableLogisticQuantileEntrance

namespace LongTails.Proofs.SeparableLogisticFeasibleEntrance

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticNormalization SeparableLogisticTrajectory SeparableLogisticExecution

lemma enters {p : Params} (D : Instance p) {g c h V : ℝ} (hR : 0<p.R) (hγ : 0<p.γ)
    (hg : g=p.γ/(2*p.R)) (hc : c=(p.R/p.γ)^2) (hh : (p.n:ℝ)≤h) (hV : 0<V)
    (hw : ∃ d j : ℕ,64≤d ∧ (2:ℝ)^(2*d*j)*(1/(16*h))≤1/4 ∧
      2^(2*d*j)*(2*(Real.log (256*h)/(h/1)))≤1/4 ∧
      Real.exp ((16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g))*V^2≤2*(2:ℝ)^j) :
    ∃ j≤⌊16384*c*((p.n:ℝ)+h/V^2)⌋₊,h*loss D.val ((step D.val (h/p.R^2))^[j] 0)≤1/8 := by
  obtain ⟨_,x,u,hu,hx,hs,hr⟩ := rows_scaled D hγ
  let n := (p.n:ℝ)
  let B := h/n
  let m := n/(16*h)
  let A := Real.log (256*h)
  let T := ⌊16384*c*(n+h/V^2)⌋₊+1
  have hn : 1≤n := by dsimp [n]; exact_mod_cast p.n.pos
  have hn' : 0<n := zero_lt_one.trans_le hn
  have hp := hn'.trans_le hh
  have hgp : 0<g := hg ▸ (by positivity)
  have hB : 0<B := div_pos hp hn'
  have hm : 0<m := div_pos hn' (by positivity)
  have hcap : p.γ≤p.R := by
    have h := (SeparableLogisticAngles.pair_margin D 0 0).trans (norm_add_le _ _)
    have H := (SeparableLogisticComparator.norm_signed_le D.val 0).trans_eq D.property.2
    linarith only [h,H]
  have hc₁ : 1≤c := by rw [hc]; exact one_le_pow₀ ((one_le_div hγ).mpr hcap)
  have hn₁ : 1≤c*n := one_le_mul_of_one_le_of_one_le hc₁ hn
  have hgc : g^2*c=1/4 := by rw [hg,hc]; field_simp; ring
  by_contra! miss
  obtain ⟨pre,cut,aa,U⟩ := SeparableLogisticQuantileEntrance.prefix_bound D x u hR hgp hh hu hx
    (by simpa only [hg] using hs) hr T (fun j hj => miss j (Nat.le_of_lt_succ hj))
  have Ud : total x B T≤132*c*n := U.trans_eq (by rw [div_eq_iff (by positivity : g^2≠0)]; linear_combination -132*n*hgc)
  obtain ⟨d,j,hd,hm',hscale,hgain⟩ := hw
  have hms : (2:ℝ)^(2*d*j)*m≤n/4 := by
    convert mul_le_mul_of_nonneg_right hm' hn'.le using 1 <;> first | rfl | (dsimp only [m]; ring) | ring
  have hsB : (2:ℝ)^(2*d*j)*(2*(A/B))≤n/4 := by
    convert mul_le_mul_of_nonneg_right hscale hn'.le using 1 <;> first | rfl | (dsimp only [A,B]; simp only [div_div_eq_mul_div,div_one]; ring) | ring
  have hbound := SeparableLogisticFeasibleCount.duration x u hB aa hgp (by positivity : 0<n/4) hu hx
    (by simpa only [hg] using hs) hm hV hd hms hsB hgain T pre cut
  have hnum : n/4+total x B T≤133*c*n := by
    nlinarith only [Ud,mul_le_mul_of_nonneg_right hc₁ hn'.le,hn']
  have right : 2*(n/4+total x B T)/(V^2*m)≤5000*c*(h/V^2) := by
    rw [div_le_iff₀ (by positivity)]
    have eq : 5000*c*(h/V^2)*(V^2*m)=5000*c*n/16 := by dsimp only [m]; field_simp
    rw [eq]
    nlinarith only [hnum,hn₁]
  have Tbig : 16384*c*(n+h/V^2)<(T:ℝ) := by
    simpa only [T,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (16384*c*(n+h/V^2)))
  nlinarith only [hbound,Ud,right,Tbig,hn₁,mul_nonneg (zero_le_one.trans hc₁) (div_nonneg hp.le (sq_nonneg V))]

end LongTails.Proofs.SeparableLogisticFeasibleEntrance
