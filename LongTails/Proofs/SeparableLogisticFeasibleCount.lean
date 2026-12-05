import LongTails.Proofs.SeparableLogisticFeasibleGrid
import LongTails.Proofs.SeparableLogisticGridScales

namespace LongTails.Proofs.SeparableLogisticFeasibleCount

open SeparableLogisticTrajectory SeparableLogisticIntervalEnergy SeparableLogisticEnergyBlocks SeparableLogisticFeasibleGrid
open scoped RealInnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

lemma duration (x : ι → V) (u : V) {B A g b m G : ℝ} (hB : 0<B) (hA : 0≤A) (hg : 0<g)
    (hb : 0<b) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) (hs : ∀ i,g≤⟪u,x i⟫) (hm : 0<m) (hG : 0<G)
    {d j : ℕ} (hd : 64≤d) (hm' : 2^(2*d*j)*m≤b) (hscale : 2^(2*d*j)*(2*(A/B))≤b)
    (hgain : Real.exp ((16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g))*G^2≤2*(2:ℝ)^j)
    (T : ℕ) (hpre : ∀ t<T,m≤mass x B t)
    (hcut : ∀ t<T,(Fintype.card ι:ℝ)*Real.exp (-A)≤B*(mass x B t)^2) :
    (T:ℝ)≤2*total x B T+1+2*(b+total x B T)/(G^2*m) := by
  let U := total x B T
  let P := 2*(b+U)/(G^2*m)
  let F := ⌊P⌋₊+1
  have hU : 0≤U := Finset.sum_nonneg (s:=Finset.univ) fun i _ => coeff_nonneg x B T i
  have hP : 0≤P := by dsimp only [P]; positivity
  have hF : (F:ℝ)≤P+1 := by dsimp only [F]; push_cast; linarith only [Nat.floor_le hP]
  by_contra! bad
  obtain ⟨σ,hσ,hend,hv⟩ := SeparableLogisticFeasibleTimes.selected x hB.le T F
    (by change 2*U+F<T; change 2*U+1+P<T at bad; linarith only [bad,hF])
  let a := blockMass x B σ
  have ha t : 0≤a t := sub_nonneg.mpr (total_mono x B (hσ.monotone (Nat.le_succ t)))
  have hmin (t) (ht : t<F) : m≤a t := by
    have ht' : σ t<T := (hσ ht).trans_le hend
    have hstep := total_mono x B (Nat.succ_le_of_lt (hσ (Nat.lt_succ_self t)))
    rw [total_succ] at hstep
    dsimp only [a,blockMass]
    exact (hpre (σ t) ht').trans (by change mass x B (σ t)≤_; change total x B (σ t)+mass x B (σ t)≤_ at hstep; linarith only [hstep])
  have hclock := SeparableLogisticGridDuration.length a ha (show 0≤2*(A/B) by positivity) hg hb hd j F hm.le hmin
    hscale hm' (fun t ht => terminal x u σ hσ hB hA hg.le hb hu hx hs _ t
      (fun v hvv => hcut v (hvv.trans_le ((hσ.monotone ht.le).trans hend)))
      (fun v hvv => hv _ ((hvv.trans ht).le)))
  have hsum : accum a F≤U := by
    rw [show accum a F=_ from sum_mass x B σ F]
    exact (sub_le_self _ (Finset.sum_nonneg (s:=Finset.univ) fun i _ => coeff_nonneg x B (σ 0) i)).trans
      (total_mono x B hend)
  let E := Real.exp ((16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g))
  have hE : 0<E := Real.exp_pos _
  have Fbound : (F:ℝ)≤P := by
    apply (le_div_iff₀ (by positivity : 0<G^2*m)).mpr
    apply le_of_mul_le_mul_left (a:=E) _ hE
    change E*G^2≤2*(2:ℝ)^j at hgain
    change (F:ℝ)*2^j*m≤E*(b+accum a F) at hclock
    nlinarith only [hclock,mul_le_mul_of_nonneg_right hgain (mul_nonneg (Nat.cast_nonneg F) hm.le),
      mul_le_mul_of_nonneg_left hsum hE.le]
  have hf := Nat.lt_floor_add_one P
  exact hf.not_ge (by simpa only [F,Nat.cast_add,Nat.cast_one] using Fbound)

end LongTails.Proofs.SeparableLogisticFeasibleCount
