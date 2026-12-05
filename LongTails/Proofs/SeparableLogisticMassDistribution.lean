import LongTails.Proofs.SeparableLogisticIntervalEnergy

namespace LongTails.Proofs.SeparableLogisticMassDistribution

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open scoped RealInnerProductSpace

lemma interval_sum (P : ℕ → Prop) (w : ℕ → ℝ) (F : ℝ) (T : ℕ)
    (hbad : ∀ j<T,¬P j → w j ≤ -F)
    (hgood : ∀ s l,s+l ≤ T → (∀ i<l,P (s+i)) → (∑ i ∈ Finset.range l,w (s+i)) ≤ F) :
    (∑ i ∈ Finset.range T,w i) ≤ F := by
  classical
  suffices h : ∀ l s,s+l ≤ T → (∑ i ∈ Finset.range l,w (s+i)) ≤ F by simpa using h T 0 (by omega)
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro s hend
    by_cases ok : ∀ i<l,P (s+i)
    · exact hgood s l hend ok
    · push Not at ok
      let j := Nat.find ok
      have hj := Nat.find_spec ok
      change j<l ∧ ¬P (s+j) at hj
      have hleft := hgood s j (by omega) (fun i hi => by
        by_contra! hf
        exact (Nat.find_min ok hi) ⟨by omega,hf⟩)
      let r := l-(j+1)
      have hlen : j+1+r=l := by dsimp [r]; omega
      have htail := ih r (by dsimp [r]; omega) (s+(j+1)) (by omega)
      rw [← hlen,Finset.sum_range_add,Finset.sum_range_succ]
      simp only [← Nat.add_assoc] at *
      linarith only [hleft,hbad (s+j) (by omega) hj.2,htail]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma threshold (x : ι → E) (u : E) {B A g z : ℝ} (hB : 0 < B) (hg : 0 ≤ g)
    (hu : ‖u‖=1) (hx : ∀ i,‖x i‖ ≤ 1) (hs : ∀ i,g ≤ ⟪u,x i⟫)
    (_hz : 0 < z) (hz' : z<1/2) (hscale : 2*(A/B) ≤ g*z)
    (T : ℕ) (hcut : ∀ j<T,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B j)^2) :
    (∑ t ∈ Finset.range T,if mass x B t ≤ z then g*z*mass x B t-3*(mass x B t)^2 else -z^2) ≤ z^2 := by
  apply interval_sum (fun j => mass x B j ≤ z)
  · intro j _ hj; rw [ite_eq_right hj]
  · intro s l hend hgood
    by_cases hl : l=0
    · simpa [hl] using sq_nonneg z
    have hm : mass x B s < 1/2 := (by simpa using hgood 0 (by omega) : mass x B s ≤ z).trans_lt hz'
    have hv (i : ι) : 0 ≤ ⟪point x B s,x i⟫ := by
      by_contra! h
      have hi := Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB.le h.le))
      have he : 1/2 ≤ weight x B s i := by simpa only [Real.sigmoid_zero,weight,one_div] using hi
      exact hm.not_ge (he.trans (Finset.single_le_sum (f:=weight x B s) (fun j _ => Real.sigmoid_nonneg _) (Finset.mem_univ i)))
    let M := fun i => mass x B (s+i)
    have hS : (∑ j ∈ Finset.range l,M j)=total x B (s+l)-total x B s := by
      suffices ∀ k,(∑ j ∈ Finset.range k,M j)=total x B (s+k)-total x B s by exact this l
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ,ih,Nat.add_succ,total_succ]; unfold M mass; ring
    have he := interval x u hB hg hu hx hs s l hv (fun j hj => hcut (s+j) (by omega))
    rw [← hS] at he
    change (g*∑ j ∈ Finset.range l,M j)^2 ≤ ∑ j ∈ Finset.range l,(3*(M j)^2+2*(A/B)*M j) at he
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at he
    have hS₀ : 0 ≤ ∑ j ∈ Finset.range l,M j :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg (fun i _ => Real.sigmoid_nonneg _)
    have hw : (∑ i ∈ Finset.range l,if mass x B (s+i) ≤ z then g*z*mass x B (s+i)-3*(mass x B (s+i))^2 else -z^2)
        = g*z*(∑ i ∈ Finset.range l,M i)-∑ i ∈ Finset.range l,3*(M i)^2 := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_left (hgood j (Finset.mem_range.mp hj))]
    rw [hw,← Finset.mul_sum]
    nlinarith only [he,sq_nonneg (g*(∑ j ∈ Finset.range l,M j)-z),mul_le_mul_of_nonneg_right hscale hS₀]

end LongTails.Proofs.SeparableLogisticMassDistribution
