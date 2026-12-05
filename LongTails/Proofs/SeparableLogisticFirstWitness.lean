import LongTails.Proofs.SeparableLogisticFirstScore
import LongTails.Proofs.SeparableLogisticTwoTypes

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticActiveData
open LongTails.Proofs.SeparableLogisticPlane
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Algorithms.SeparableLogisticFirstRate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticFirstWitness

lemma hard {p : Params} (hn : 2≤(p.n:ℕ)) (hR : 0<p.R) (hγ : 0<p.γ)
    (hc : limit p≤(p.R/p.γ)^2) (he : (p.n:ℝ)*p.ε≤Real.log 2)
    (h0 : p.ε<Real.log 2) (η : ℝ) (hη : 0<η) :
    ∃ I : Instance p,p.ε<loss I.val (stoppedStep I.val η 0) := by
  let k := (p.n:ℕ)-1
  let N := (p.n:ℝ)
  let e : Fin 2 ↪ Fin p.n := Fin.castLEEmb hn
  let index : (Fin k ⊕ Unit) ≃ Fin p.n := Fintype.equivOfCardEq (by simp [k]; omega)
  let g := p.γ/p.R
  let b := Real.sqrt (1-g^2)
  let s := if (p.n:ℕ)≤2 then b/2 else b
  let y := plane e g b
  let z := plane e g (-s)
  let a := fun _ : Fin k => y
  let D := two index e g b s p.R
  have hN : 2≤N := by dsimp only [N]; exact_mod_cast hn
  have hk : 0<k := by dsimp only [k]; omega
  have hK : (k:ℝ)=N-1 := by dsimp only [k,N]; rw [Nat.cast_sub p.n.pos]; norm_num
  have hg : 0<g := div_pos hγ hR
  have hcg : (p.R/p.γ)^2*g^2=1 := by dsimp only [g]; field_simp
  have hh := mul_le_mul_of_nonneg_right ((SeparableLogisticFirstScore.above_two p).le.trans hc) (sq_nonneg g)
  have hb₁ : 0<1-g^2 := by nlinarith only [hh,hcg]
  have hb : 0<b := Real.sqrt_pos.mpr hb₁
  have hbb : b^2=1-g^2 := Real.sq_sqrt hb₁.le
  have hs : 0<s ∧ s≤b := by dsimp only [s]; split <;> constructor <;> linarith
  have hp := exact_params index e hk hg hb hs.1 hs.2 (by linarith only [hbb]) hR
  let I : Instance p := ⟨D,hp.1.trans (by dsimp only [g]; field_simp),hp.2⟩
  have hsc : (k:ℝ)*(g^2-b*s)+(g^2+s^2)≤0 := by
    rw [hK]
    have H := (mul_le_mul_of_nonneg_right hc (sq_nonneg g)).trans_eq hcg
    unfold limit at H
    dsimp only [s]
    split
    next ht =>
      rw [ite_eq_left ht] at H
      have hN₂ : N=2 := by dsimp only [N]; exact_mod_cast (by omega : (p.n:ℕ)=2)
      rw [hN₂]; nlinarith only [hbb,H]
    next ht =>
      rw [ite_eq_right ht] at H
      have hp : 0<N-2 := by
        have hN₃ : 3≤N := by dsimp [N]; exact_mod_cast (by omega : 3≤(p.n:ℕ))
        linarith
      change (2+2/(N-2))*g^2≤1 at H
      have h := mul_le_mul_of_nonneg_right H hp.le
      have heq : (2+2/(N-2))*g^2*(N-2)=2*(N-1)*g^2 := by field_simp; ring
      rw [heq] at h
      nlinarith only [h,congrArg (fun v : ℝ => (N-1)*v) hbb,hbb]
  let W := step I.val η 0
  let j := index (.inr ())
  have hd : ⟪W,signed I.val j⟫≤0 := by
    rw [show W=step I.val η 0 from rfl,SeparableLogisticFirstScore.readout]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    change (∑ l,⟪signed (data index a z p.R) l,signed (data index a z p.R) (index (.inr ()))⟫)≤0
    simp only [signed_row,normalized,Equiv.symm_apply_apply,Sum.elim_inr,real_inner_smul_left,real_inner_smul_right,
      ← Finset.mul_sum]
    apply mul_nonpos_of_nonneg_of_nonpos hR.le
    apply mul_nonpos_of_nonneg_of_nonpos hR.le
    have hsum := sum_rows index a z (fun w => ⟪w,z⟫)
    change ∑ l,⟪normalized index a z l,z⟫≤0
    rw [hsum]
    simp only [a,y,z,inner_plane,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    nlinarith only [hsc]
  refine ⟨I,?_⟩
  rw [stoppedStep,ite_eq_right (by simpa [loss_zero] using not_le.mpr h0)]
  change p.ε<loss I.val W
  unfold loss
  rw [lt_div_iff₀ (by exact_mod_cast p.n.pos : 0<(p.n:ℝ))]
  let f := fun i => Real.log (1+Real.exp (-⟪W,signed I.val i⟫))
  change p.ε*p.n<∑ i,f i
  have hp (l) : 0<f l := Real.log_pos (by linarith only [Real.exp_pos (-⟪W,signed I.val l⟫)])
  have hj : Real.log 2≤f j := by
    apply Real.log_le_log (by norm_num)
    linarith only [Real.one_le_exp (neg_nonneg.mpr hd)]
  have hsum : f j<∑ i,f i := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)]
    apply lt_add_of_pos_right
    let l : Fin p.n := index (.inl (⟨0,hk⟩ : Fin k))
    have hne : l≠j := by
      intro h
      cases index.injective h
    exact (hp l).trans_le (Finset.single_le_sum (s:=Finset.univ.erase j) (fun i _ => (hp i).le) (by simp [hne]))
  linarith only [he,hj,hsum]

noncomputable def count (p : Params) : ℕ :=
  if 2≤(p.n:ℕ) ∧ limit p≤(p.R/p.γ)^2 ∧ (p.n:ℝ)*p.ε≤Real.log 2 then 1 else 0

lemma at_budget {p : Params} (P : Instance p) (hR : 0<p.R) (hγ : 0<p.γ)
    (he : p.ε<Real.log 2) (η : ℝ) (hη : 0<η) (j : ℕ) (hb : j≤count p) :
    ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  by_cases hz : j=0
  · exact ⟨P,by simpa only [hz,Function.iterate_zero_apply,loss_zero] using he⟩
  unfold count at hb
  split at hb
  next h =>
    obtain ⟨I,hI⟩ := hard h.1 hR hγ h.2.1 h.2.2 he η hη
    exact ⟨I,by simpa only [show j=1 by omega,Function.iterate_one] using hI⟩
  next _ => omega

end LongTails.Proofs.SeparableLogisticFirstWitness
