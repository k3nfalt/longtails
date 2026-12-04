import LongTails.Proofs.SeparableLogisticPairTransfer
import LongTails.Proofs.SeparableLogisticLowBlocks

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPairRun

open SeparableLogisticTrajectory SeparableLogisticTriple SeparableLogisticPairTransfer

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq ι] in
lemma feasible (x : ι → E) {B : ℝ} (hB : 0<B) (t : ℕ) (h : (∑ l,weight x B t l)<1/2)
    (i : ι) : 0≤score x B t i := by
  by_contra! hn
  have H := Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB.le hn.le))
  rw [Real.sigmoid_zero] at H
  have hi := Finset.single_le_sum (fun j _ => show 0≤weight x B t j from Real.sigmoid_nonneg _) (Finset.mem_univ i)
  change (2:ℝ)⁻¹≤weight x B t i at H
  linarith only [hi,h,H]

lemma duration (x : ι → E) {i j k : ι} (C : Triple i j k) (s N : ℕ)
    {B θ δ m ρ U : ℝ} (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (he : 1/(B*θ)≤δ)
    (hd : δ≤m/100) (ho : θ≤m/100) (hp : 0<ρ) (hr : ρ<1/2)
    (hX : 19/20≤‖x i‖^2) (hY : 19/20≤‖x j‖^2) (hxy : -ρ≤⟪x i,x j⟫)
    (hzx : -1≤⟪x k,x i⟫) (hzy : -1≤⟪x k,x j⟫)
    (hb : ∀ v,s≤v → v≤s+N+1 → m≤∑ l,weight x B v l)
    (hl : ∀ v,s≤v → v≤s+N+1 → (∑ l,weight x B v l)<1/2)
    (hc : ∀ v,s≤v → v≤s+N+1 → weight x B v k≤θ)
    (hghost : ((N+1:ℕ):ℝ)*θ≤δ) (hU : total x B (s+N+1)≤U) :
    (N:ℝ)≤Real.log (U/(m/2))/Real.log (1/(2*ρ)) := by
  let S := fun v => mass x B s v i+mass x B s v j
  have hmono : Monotone S := fun u v h => add_le_add (sub_le_sub_right (coeff_mono x B i h) _)
    (sub_le_sub_right (coeff_mono x B j h) _)
  have base : m/2≤S (s+1) := by
    have H := hb s le_rfl (by omega)
    rw [C.sum] at H
    have eq (l) : mass x B s (s+1) l=weight x B s l := by dsimp [mass,coeff]; rw [Finset.sum_range_succ]; ring
    dsimp only [S]; rw [eq,eq]
    linarith only [H,hc s le_rfl (by omega),hm,ho]
  have upper : S (s+N+1)≤U := by
    apply le_trans _ hU
    dsimp only [S,total,mass]; rw [C.sum]
    linarith only [coeff_nonneg x B s i,coeff_nonneg x B s j,coeff_nonneg x B (s+N+1) k]
  have hu : m/2≤U := (base.trans (hmono (show s+1≤s+N+1 by omega))).trans upper
  have r : 1<1/(2*ρ) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  apply SeparableLogisticLowBlocks.growth_length (A:=fun j => S (s+j+1)) (by positivity) r hu _ _ upper
  · simpa using base
  · intro a ha
    let v := s+a+1
    have hs : s≤v := by dsimp [v]; omega
    have ht : v+1≤s+N+1 := by dsimp [v]; omega
    have hms := coeff_interval_le x B θ s (v+1) (by omega) k (fun b lo hi => hc b lo (by omega))
    have hcast : ((v+1-s:ℕ):ℝ)≤(N+1:ℕ) := by exact_mod_cast (show v+1-s≤N+1 by omega)
    have hdiff : mass x B s (v+1) k≤δ := (hms.trans (mul_le_mul_of_nonneg_right hcast hθ.le)).trans hghost
    have H := growth x C hs hB hθ hm he hd ho hp.le (by linarith) hX hY hxy hzx hzy
      (feasible x hB _ (hl s le_rfl (by omega)) i) (feasible x hB _ (hl s le_rfl (by omega)) j)
      (feasible x hB _ (hl v hs (by omega)) i) (feasible x hB _ (hl v hs (by omega)) j)
      (hb v hs (by omega)) (hb (v+1) (by omega) ht) (hc v hs (by omega)) (hc (v+1) (by omega) ht) hdiff
      (base.trans (hmono (show s+1≤v by dsimp [v]; omega)))
    change S v/2≤ρ*S (v+1) at H
    change 1/(2*ρ)*S v≤S (s+(a+1)+1)
    rw [show s+(a+1)+1=v+1 by dsimp [v]; omega,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [H]

end LongTails.Proofs.SeparableLogisticPairRun
