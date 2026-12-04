import LongTails.Proofs.SeparableLogisticGridDuration
import LongTails.Proofs.SeparableLogisticGridScales
import LongTails.Proofs.SeparableLogisticQuantileScales

namespace LongTails.Proofs.SeparableLogisticGainCount

open LongTails.Algorithms.SeparableLogisticDistributionRate
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

def Certificate (g b m K V : ℝ) : Prop :=
  (∃ k : ℕ,2^k*m≤b ∧ K≤effective g*(b/2^k) ∧ V^2≤2*(1+effective g/32)^k) ∨
  (∃ d j : ℕ,64≤d ∧ 2^(2*d*j)*m≤b ∧ 2^(2*d*j)*K≤b ∧
    Real.exp ((16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g))*V^2≤2*(2:ℝ)^j)

lemma calibrated {g n H : ℝ} (hg : 0<g) (hg' : g≤1) (hn : 1≤n) (hH : n≤H) :
    let V := gain g n H
    let h := H*V
    1≤V ∧ (V=1 ∨ Certificate g (1/4) (n/(16*h)) (2*(Real.log (256*h)/(h/n))) V) := by
  let u := effective g
  let V₁ := scale u n H
  let V₂ := gridScale g n H
  have hu := SeparableLogisticAngularCount.effective_pos hg
  have hu' := SeparableLogisticAngularCount.effective_le hg hg'
  by_cases h : V₂≤V₁
  · rw [show gain g n H=V₁ from max_eq_left h]
    obtain ⟨hV,hcase⟩ := SeparableLogisticQuantileScales.calibration hu hu' hn hH
    refine ⟨hV,hcase.imp_right ?_⟩
    rintro ⟨k,hgain,hk,hcut⟩
    refine Or.inl ⟨2*k,hk,hcut,?_⟩
    have h₁ := pow_le_pow_left₀ (show 0≤V₁ by exact zero_le_one.trans hV) hgain 2
    have h₂ := pow_le_pow_left₀ (show 0≤1+u/32 by positivity) (show 1+u/32≤33/32 by linarith only [hu']) 2
    rw [mul_pow] at h₁
    rw [Nat.mul_comm 2 k,pow_mul]
    nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg ((1+u/32)^k)),sq_nonneg ((1+u/32)^k)]
  · rw [show gain g n H=V₂ from max_eq_right (le_of_not_ge h)]
    obtain ⟨hV,hcase⟩ := SeparableLogisticGridScales.calibration hg hn hH
    exact ⟨hV,hcase.imp_right Or.inr⟩

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma trajectory (x : ι → E) (u : E) {B A g b m V : ℝ} (hB : 0<B) (hA : 0≤A)
    (hg : 0<g) (hg' : g≤1) (hb : 0<b) (hb' : b<1/2) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1)
    (hs : ∀ i,g≤⟪u,x i⟫) (hm : 0≤m) (hw : Certificate g b m (2*(A/B)) V) (T : ℕ)
    (hpre : ∀ t<T,m≤mass x B t)
    (hcut : ∀ t<T,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B t)^2) :
    (T:ℝ)*V^2*m ≤ 4*(total x B T+b) := by
  rcases hw with ⟨k,hk,hscale,hgain⟩|⟨d,j,hd,hk,hscale,hgain⟩
  · have hi := SeparableLogisticAngularCount.trajectory x u hB hA hg hg' hu hx hs hb hb' hm k T hk hscale hcut hpre
    nlinarith only [hi,mul_le_mul_of_nonneg_right hgain (mul_nonneg (Nat.cast_nonneg T) hm)]
  · have hi := SeparableLogisticGridDuration.count x u hB hA hg hb hb' hu hx hs hd j T hm hpre hcut hscale hk
    let S := Real.exp ((16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g))
    have hp : 0<S := Real.exp_pos _
    change (T:ℝ)*2^j*m ≤ S*(b+total x B T) at hi
    change S*V^2≤2*(2:ℝ)^j at hgain
    have hM : 0≤total x B T := Finset.sum_nonneg fun i _ => coeff_nonneg x B T i
    apply le_of_mul_le_mul_left (a:=S) _ hp
    nlinarith only [hi,mul_le_mul_of_nonneg_right hgain (mul_nonneg (Nat.cast_nonneg T) hm),
      mul_nonneg hp.le (add_nonneg hM hb.le)]

end LongTails.Proofs.SeparableLogisticGainCount
