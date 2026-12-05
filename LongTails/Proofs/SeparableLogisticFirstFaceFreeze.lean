import LongTails.Proofs.SeparableLogisticFirstFaceRadial

namespace LongTails.Proofs.SeparableLogisticFirstFaceFreeze

open SeparableLogisticTrajectory SeparableLogisticFirstFaceConcentration SeparableLogisticFirstFaceEnergy
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma freeze {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {B θ : ℝ} (bp : 0<B) (tp : 0<θ)
    (window : 1/(B*θ)≤1/128) {t : ℕ} (ht : 1≤t) {i j : Fin n} (ij : i≠j)
    (large : (10:ℝ)^6≤n) :
    let w:=point x B t
    let S:=total x B t
    ⟪w,x i⟫≤1/64 → ⟪w,x j⟫≤1/64 → S-n/2≤n/100 → 19*S/20≤‖w‖ → S-‖w‖≤6/5 →
    coeff x B t i+coeff x B t j≤2 ∧
    ∀ k,i≠k → j≠k → (∀ s,1≤s → s≤t → weight x B s k≤θ) ∧ coeff x B t k≤1/2+(t:ℝ)*θ := by
  intro w S ci cj short radial deficit
  let q:=coeff x B t
  let h:=fun k=>⟪w,x k⟫/‖w‖
  have first:=initial x B
  rw [Fintype.card_fin] at first
  have sw : (n:ℝ)/2≤S := first ▸ total_mono x B ht
  have wp : 2≤‖w‖ := by linarith only [large,sw,radial]
  have positive : 0<‖w‖ := by linarith only [wp]
  have qp k : 1/2≤q k := SeparableLogisticTriple.initial_weight x B t ht k
  have hb k : h k≤1 := (div_le_one positive).mpr ((real_inner_le_norm _ _).trans (by
    simpa using mul_le_mul_of_nonneg_left (hx k) positive.le))
  have hweak k (s : ⟪w,x k⟫≤1/64) : h k≤1/100 :=
    (div_le_iff₀ positive).mpr (by linarith only [wp,s])
  have ip : (∑ k,q k*⟪w,x k⟫)=‖w‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    conv_rhs => rhs;rw [show w=∑ k,q k • x k from point_eq x B t]
    simp only [inner_sum,real_inner_smul_right]
  have loss : (∑ k,q k*(1-h k))≤6/5 := by
    simp only [h,mul_sub,mul_one,Finset.sum_sub_distrib,←mul_div_assoc,←Finset.sum_div,ip,
      sq, mul_div_cancel_right₀ _ positive.ne']
    exact deficit
  have non (k : Fin n) : 0≤q k*(1-h k) := mul_nonneg (by linarith only [qp k]) (sub_nonneg.mpr (hb k))
  have sub:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k=>q k*(1-h k))
    (Finset.subset_univ ({i,j}:Finset (Fin n))) (fun k _ _=>non k)
  simp only [Finset.sum_insert (show i∉({j}:Finset (Fin n)) by simp [ij]),Finset.sum_singleton] at sub
  have lower (k : Fin n) (s : h k≤1/100) := mul_le_mul_of_nonneg_left (show 99/100≤1-h k by linarith only [s])
    (show 0≤q k by linarith only [qp k])
  constructor
  · change q i+q j≤2
    linarith only [sub,loss,lower i (hweak _ ci),lower j (hweak _ cj)]
  intro k ik jk
  have z:=exposed q h ij ik jk qp hb (hweak i ci) (hweak j cj) loss
  have exposed' : ‖w‖/2≤⟪w,x k⟫ := by
    have := (le_div_iff₀ positive).mp z
    linarith only [this]
  have cold s (hs : 1≤s) (st : s≤t) : weight x B s k≤θ := by
    by_contra! hot
    have score:=margin_touched x bp tp s k hot.le
    have total':=(total_mono x B hs)
    rw [first] at total'
    have move:=(abs_le.mp (margin_move x B hx st k)).2
    change ⟪w,x k⟫-⟪point x B s,x k⟫≤S-total x B s at move
    linarith only [move,total',window,exposed',large,sw,radial,short,score]
  refine ⟨cold,?_⟩
  have amount:=coeff_interval_le x B θ 1 t ht k (fun s hs st=>cold s hs st.le)
  have initCoeff : coeff x B 1 k=1/2 := by simp [coeff,weight,point]
  rw [initCoeff,Nat.cast_sub ht,Nat.cast_one] at amount
  linarith only [amount,tp]

end LongTails.Proofs.SeparableLogisticFirstFaceFreeze
