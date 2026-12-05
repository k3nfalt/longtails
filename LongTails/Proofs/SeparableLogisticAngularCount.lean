import LongTails.Proofs.SeparableLogisticRepeatedWindows
import LongTails.Proofs.SeparableLogisticDistributionCount
import LongTails.Algorithms.SeparableLogisticDistributionRate

namespace LongTails.Proofs.SeparableLogisticAngularCount

open LongTails.Algorithms.SeparableLogisticDistributionRate
open LongTails.Proofs.SeparableLogisticWindowDecay
open LongTails.Proofs.SeparableLogisticRepeatedWindows
open LongTails.Proofs.SeparableLogisticSelectedMass
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

lemma effective_pos {g : ℝ} (hg : 0<g) : 0<effective g := lt_max_of_lt_left hg

lemma effective_le {g : ℝ} (hg : 0<g) (hg' : g≤1) : effective g ≤ 1 :=
  max_le hg' (width hg hg').2.1

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma trajectory (x : ι → E) (u : E) {B A g b m : ℝ} (hB : 0<B) (hA : 0≤A) (hg : 0<g)
    (hg' : g≤1) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) (hs : ∀ i,g≤⟪u,x i⟫)
    (hb : 0<b) (hb' : b<1/2) (hm : 0≤m) (k T : ℕ) (hk : (2:ℝ)^k*m≤b)
    (hscale : 2*(A/B) ≤ effective g*(b/2^k))
    (hcut : ∀ j<T,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B j)^2)
    (hpre : ∀ j<T,m ≤ mass x B j) :
    (T:ℝ)*(1+effective g/32)^k*m ≤ 2*(total x B T+b) := by
  let v := g^(2/3:ℝ)/1024
  by_cases h : v≤g
  · have he : effective g=g := max_eq_left h
    rw [he] at hscale ⊢
    have hi := SeparableLogisticDistributionCount.trajectory x u hB hg hg' hu hx hs hb hb' hm k T hk hscale hcut hpre
    linarith only [hi,hb]
  · have he : effective g=v := max_eq_right (le_of_not_ge h)
    rw [he] at hscale ⊢
    obtain ⟨hv,hv',d,hd,hdepth,hpow⟩ := width hg hg'
    have hK : 0≤2*(A/B) := by positivity
    have hscale' := hscale.trans (mul_le_of_le_one_left (by positivity) hv')
    have hk' : (2:ℝ)^k*(2*(A/B)) ≤ b := by
      rw [mul_comm,← le_div_iff₀ (by positivity)]; exact hscale'
    have hi := count (a:=mass x B) hb hK hv (by omega : 0<d) hpow hk' hk hm hpre
      (fun z hz hz' hKz => window x u hB hA hg hz (hz'.trans_lt hb') hu hx hs hd hdepth hKz T hcut)
    simpa only [acc_mass,add_comm b] using hi

end LongTails.Proofs.SeparableLogisticAngularCount
