import LongTails.Proofs.SeparableLogisticGridLayers
import LongTails.Proofs.SeparableLogisticAngularCount

namespace LongTails.Proofs.SeparableLogisticGridDuration

open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticEnergyGrid
open LongTails.Proofs.SeparableLogisticCellPrefix
open LongTails.Proofs.SeparableLogisticCellWeights
open LongTails.Proofs.SeparableLogisticGridPacking
open LongTails.Proofs.SeparableLogisticGridLayers
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open LongTails.Proofs.SeparableLogisticSuffixPacking
open LongTails.Proofs.SeparableLogisticSelectedMass
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

lemma geom (a E : ℕ → ℝ) {b K : ℝ} (ha : ∀ t,0≤a t) (hb : 0<b) (hK : 0≤K)
    (hm : Monotone E) (hn : ∀ t,0≤E t) (hs : ∀ t,E (t+1)=E t+(3*(a t)^2+K*a t))
    {d : ℕ} (hd : 64≤d) (j T : ℕ) (hcut : 2^(2*d*j)*K≤b) :
    (2:ℝ)^j*resource a E b d j T ≤ b+accum a T := by
  induction j with
  | zero =>
    have hh := heads (fun _ : ℕ => 0) monotone_const 0 T
    simp only [jump,Nat.zero_add,ite_true,accum,Finset.sum_const_zero,add_zero] at hh
    have hf (t : ℕ) : density a E b d 0 t=1 := by simp [density,spent]
    simp only [resource,tag,hf,one_mul,Nat.mul_zero,level,pow_zero,div_one,accum,SeparableLogisticGridTransfer.cost,
      Finset.sum_add_distrib,← Finset.mul_sum]
    have h' := Finset.sum_le_sum (s:=Finset.range T) fun t _ => min_le_left (a t) b
    linarith only [h',mul_le_mul_of_nonneg_left hh hb.le]
  | succ j ih =>
    have hi : 2*d*j ≤ 2*d*(j+1) := Nat.mul_le_mul_left _ (Nat.le_succ j)
    have hj := ih ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi) hK).trans hcut)
    have hji : 2*d*j+d ≤ 2*d*(j+1) := by rw [Nat.mul_succ]; omega
    have hk := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hji) hK).trans hcut
    rw [pow_add] at hk
    have hscale : 2^d*K≤level b (2*d*j) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hk])
    have h := shrink a E ha hb hK hm hn hs hd j T hscale
    rw [pow_succ]
    nlinarith only [hj,mul_le_mul_of_nonneg_left h (by positivity : 0≤(2:ℝ)^j)]

lemma length (a : ℕ → ℝ) {K g b m : ℝ} (ha : ∀ t,0≤a t) (hK : 0≤K)
    (hg : 0<g) (hb : 0<b) {d : ℕ} (hd : 64≤d) (j T : ℕ) (hm : 0≤m)
    (hpre : ∀ t<T,m≤a t) (hscale : 2^(2*d*j)*K≤b) (hmin : 2^(2*d*j)*m≤b)
    (hload : let E := accum (fun t => 3*(a t)^2+K*a t)
      ∀ t<T, g*load a E b (2*d*j) t≤Real.sqrt (32*(2*d*j:ℕ))) :
    (T:ℝ)*2^j*m ≤ Real.exp ((16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g))*(b+accum a T) := by
  let E := accum (fun t => 3*(a t)^2+K*a t)
  let tau := 16384/(d:ℝ)^2
  let S := Real.sqrt (32*(2*d*j:ℕ))/g
  have he (t) : 0≤3*(a t)^2+K*a t := by positivity [ha t]
  have hmE : Monotone E := accum_mono he
  have hnE (t : ℕ) : 0≤E t := Finset.sum_nonneg (s:=Finset.range t) fun i _ => he i
  have H := geom a E ha hb hK hmE hnE (fun i => accum_succ _ i) hd j T hscale
  have htau : 0≤tau := by positivity
  have hbound (t : ℕ) (ht : t<T) : spent a E b d j t≤S := by
    apply (spent_le a E ha hb d j t).trans
    apply (le_div_iff₀ hg).mpr
    rw [mul_comm]
    exact hload t ht
  have h₀ : m≤level b (2*d*j) := (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hmin)
  have hone (t : ℕ) (ht : t<T) : Real.exp (-tau*S)*m ≤
      density a E b d j t*SeparableLogisticGridTransfer.cost a (level b (2*d*j)) (tag E b d j) t := by
    apply mul_le_mul _ _ hm (Real.exp_pos _).le
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (hbound t ht) (neg_nonpos.mpr htau)
    · apply (le_min (hpre t ht) h₀).trans
      exact le_add_of_nonneg_right (mul_nonneg (by dsimp [level]; positivity) (head_nonneg _ _))
  have ht := Finset.sum_le_sum (s:=Finset.range T) fun t hi => hone t (Finset.mem_range.mp hi)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  change (T:ℝ)*(Real.exp (-tau*S)*m) ≤ resource a E b d j T at ht
  have H' := (mul_le_mul_of_nonneg_left ht (by positivity : 0≤(2:ℝ)^j)).trans H
  rw [neg_mul,Real.exp_neg] at H'
  change _ ≤ Real.exp (tau*S)*(b+accum a T)
  rw [← div_le_iff₀' (Real.exp_pos _)]
  simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using H'

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

lemma count (x : ι → V) (u : V) {B A g b m : ℝ} (hB : 0<B) (hA : 0≤A) (hg : 0<g)
    (hb : 0<b) (hb' : b<1/2) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) (hs : ∀ i,g≤⟪u,x i⟫)
    {d : ℕ} (hd : 64≤d) (j T : ℕ) (hm : 0≤m) (hpre : ∀ t<T,m≤mass x B t)
    (hcut : ∀ t<T,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B t)^2)
    (hscale : 2^(2*d*j)*(2*(A/B))≤b) (hmin : 2^(2*d*j)*m≤b) :
    (T:ℝ)*2^j*m ≤ Real.exp ((16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g))*(b+total x B T) := by
  rw [← acc_mass]
  exact length (mass x B) (fun t => Finset.sum_nonneg fun i _ => Real.sigmoid_nonneg _)
    (by positivity) hg hb hd j T hm hpre hscale hmin fun t ht =>
      terminal x u hB hA hg.le hb hb' hu hx hs _ t (fun i hi => hcut i (by omega))

end LongTails.Proofs.SeparableLogisticGridDuration
