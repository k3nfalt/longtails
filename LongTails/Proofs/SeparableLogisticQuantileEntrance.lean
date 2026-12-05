import LongTails.Proofs.SeparableLogisticGainCount
import LongTails.Proofs.SeparableLogisticStableTail

namespace LongTails.Proofs.SeparableLogisticQuantileEntrance

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticDistributionRate
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open scoped RealInnerProductSpace

lemma prefix_bound {p : Params} (D : Instance p) (x : Fin p.n → Point p) (u : Point p) {g h : ℝ}
    (hR : 0<p.R) (hgp : 0<g) (hh : (p.n:ℝ)≤h) (hu : ‖u‖=1)
    (hx : ∀ i,‖x i‖≤1) (hs : ∀ i,g≤⟪u,x i⟫) (hr : ∀ i,signed D.val i=p.R • x i) (T : ℕ)
    (hf : ∀ t<T,1/8<h*loss D.val ((step D.val (h/p.R^2))^[t] 0)) :
    let n := (p.n:ℝ)
    let B := h/n
    let m := n/(16*h)
    let A := Real.log (256*h)
    (∀ t<T,m≤mass x B t) ∧ (∀ t<T,(Fintype.card (Fin p.n):ℝ)*Real.exp (-A)≤B*(mass x B t)^2) ∧
      0≤A ∧ total x B T≤33*n/g^2 := by
  intro n B m A
  have hn : 0<n := by dsimp only [n]; exact_mod_cast p.n.pos
  have hhp := hn.trans_le hh
  have hB : 0<B := div_pos hhp hn
  have hm : 0<m := div_pos hn (by positivity)
  have heta : B*(p.n:ℝ)/p.R^2=h/p.R^2 := by dsimp only [B,n]; rw [div_mul_cancel₀ _ hn.ne']
  have pre (t : ℕ) (ht : t<T) : m ≤ mass x B t := by
    have ht' := hf t ht
    rw [← heta,path_scaled D.val x hR.ne' hr B t] at ht'
    unfold loss at ht'
    simp_rw [score_scaled D.val x hR.ne' hr B] at ht'
    have hsum : (Fintype.card (Fin p.n):ℝ)*(1/(8*h)) <
        ∑ i,Real.log (1+Real.exp (-(B*⟪point x B t,x i⟫))) := by
      rw [Fintype.card_fin]
      rw [← mul_div_assoc,lt_div_iff₀ hn] at ht'
      rw [mul_one_div,div_lt_iff₀ (by positivity)]
      linarith only [ht']
    have hl := mass_of_failure x B (1/(8*h)) t hsum
    have hmin : m ≤ 1/2 := by dsimp only [m]; rw [div_le_iff₀ (by positivity)]; linarith only [hh,hn]
    simpa only [Fintype.card_fin,show (p.n:ℝ)*(1/(8*h))/2=m by dsimp only [m,n]; ring,
      min_eq_right hmin,mass] using hl
  have he : (Fintype.card (Fin p.n):ℝ)*Real.exp (-A)=B*m^2 := by
    rw [Fintype.card_fin,Real.exp_neg,Real.exp_log (by positivity : 0<256*h)]
    dsimp only [m,B,n]; field_simp; ring
  have h1 : (1:ℝ)≤h := (show 1≤(p.n:ℝ) by exact_mod_cast p.n.pos).trans hh
  have hA : 0≤A := Real.log_nonneg (by linarith only [h1] : 1≤256*h)
  have hBm : 2 ≤ 32*(B*m) := by dsimp only [B,m]; field_simp; norm_num
  have hupper := total_bound_factor (c:=32) x u B hgp hu hs hx hm hB
    (by norm_num) hBm T pre
  rw [Fintype.card_fin] at hupper
  refine ⟨pre,fun t ht => he.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (pre t ht) 2) hB.le),hA,?_⟩
  norm_num only [show (1:ℝ)+32=33 by norm_num] at hupper
  exact hupper

lemma enters {p : Params} (D : Instance p) {g c h : ℝ} (hR : 0 < p.R) (hγ : 0 < p.γ)
    (hg : g=p.γ/(2*p.R)) (hc : c=(p.R/p.γ)^2) (hg' : g ≤ 1)
    (hh : (p.n:ℝ) ≤ h) {V : ℝ} (hV : 0<V)
    (hw : SeparableLogisticGainCount.Certificate g (1/4) ((p.n:ℝ)/(16*h))
      (2*(Real.log (256*h)/(h/(p.n:ℝ)))) V) :
    ∃ j ≤ ⌊16384*c*h/V^2⌋₊, h*loss D.val ((step D.val (h/p.R^2))^[j] 0) ≤ 1/8 := by
  obtain ⟨_,x,u,hu,hx,hs,hr⟩ := rows_scaled D hγ
  let n := (p.n:ℝ)
  let B := h/n
  let m := n/(16*h)
  let A := Real.log (256*h)
  let T := ⌊16384*c*h/V^2⌋₊+1
  have hn : 0<n := by dsimp [n]; exact_mod_cast p.n.pos
  have hhp := hn.trans_le hh
  have hgp : 0<g := hg ▸ (by positivity)
  have hB : 0<B := div_pos hhp hn
  have hm : 0<m := div_pos hn (by positivity)
  have hgc : g^2*c=1/4 := by rw [hg,hc]; field_simp; ring
  by_contra! hf
  obtain ⟨pre,hcut,hA,hupper⟩ := prefix_bound D x u hR hgp hh hu hx (by simpa only [hg] using hs) hr T
    (fun t ht => hf t (by change t<_+1 at ht; omega))
  have his := SeparableLogisticGainCount.trajectory x u hB hA hgp hg' (b:=(1/4:ℝ)) (by norm_num)
    (by norm_num) hu hx (by simpa only [hg] using hs) hm.le hw T pre
    hcut
  have hrpow : 0 < V^2 := by positivity
  have ht : 16384*c*h/V^2 < (T:ℝ) := by
    simpa only [T,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (16384*c*h/V^2)
  have hU : 4*(total x B T+1/4) ≤ 134*n/g^2 := by
    have hn' : 1 ≤ n := by dsimp [n]; exact_mod_cast p.n.pos
    have hgs : g^2 ≤ 1 := pow_le_one₀ hgp.le hg'
    rw [le_div_iff₀ (sq_pos_of_pos hgp)]
    have hh' := (le_div_iff₀ (sq_pos_of_pos hgp)).mp hupper
    change total x B T*g^2 ≤ 33*n at hh'
    nlinarith only [hh',hn',hgs]
  have h₂ := (mul_lt_mul_of_pos_right ((div_lt_iff₀ hrpow).mp ht) hm)
  have h₃ : 16384*c*h*m < 134*n/g^2 := h₂.trans_le (his.trans hU)
  have h₄ := (lt_div_iff₀ (sq_pos_of_pos hgp)).mp h₃
  have hm' : h*m=n/16 := by dsimp only [m]; field_simp
  nlinarith only [h₄,congrArg (fun y : ℝ => 16384*y*(h*m)) hgc,hm',hn]

end LongTails.Proofs.SeparableLogisticQuantileEntrance
