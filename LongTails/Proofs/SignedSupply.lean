import LongTails.Proofs.SignedQSReduction
import LongTails.Proofs.SignedPower

noncomputable section

open Real Lower LongTails.Proofs.SignedPower LongTails.Proofs.SignedRelay

namespace LongTails.Proofs.SignedSupply

def tolerance := 1/(20*W^2)

def feasible (r : ℕ) : Prop :=
  ∃ (n : ℕ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    RampFn (3/5) tolerance r r V g

lemma feasible_of_ramp (h : RampLemma (3/5)) : ∃ r, feasible r := by
  have hw := wp
  obtain ⟨n,V,g,l,m,hl,hv⟩ := h tolerance (by unfold tolerance; positivity)
  obtain ⟨r, hr⟩ := exists_nat_gt (max l m)
  refine ⟨r,n,V,g,⟨⟨hv.cvx.sub,?_⟩,fun x => (hv.bdd x).trans
    ((le_max_right l m).trans hr.le), hv.zero, hv.up⟩⟩
  intro x y
  exact (hv.cvx.lip x y).trans
    (mul_le_mul_of_nonneg_right ((le_max_left l m).trans hr.le) (norm_nonneg _))

lemma run_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (x : E) (l : List ℝ) : evalSteps g x l = GD.run g x l := by
  induction l generalizing x with
  | nil => rfl
  | cons u us ih => rw [evalSteps, GD.run, ih]

def allowance (r : ℕ) : ℝ := min (1/(100*A)) (tolerance/(1+(r:ℝ)^2*exp r))

lemma exists_supply {r : ℕ} (h : feasible r) :
    ∃ s : Supply, s.L = r ∧ s.M = r ∧ s.ζ = allowance r := by
  obtain ⟨n,V,g,hv⟩ := h
  have hw := wp
  have ha := ap
  have ht : 0 < tolerance := by unfold tolerance; positivity
  have hz : 0 < allowance r := by unfold allowance; positivity
  have htiny : allowance r*A ≤ 1/100 := by
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le).trans
    field_simp
    exact le_rfl
  refine ⟨⟨_,V,g,r,r,allowance r,Nat.cast_nonneg _,Nat.cast_nonneg _,hz,htiny,
    hv.cvx,hv.bdd,hv.zero,?_⟩,rfl,rfl,rfl⟩
  intro l hv' hc hd
  have credit (u : List ℝ) (hu : ∀ t ∈ u, 0 ≤ t) (hk : (u.map fun t => t^(3/5:ℝ)).sum ≤ 1) :
      u.sum - tolerance ≤ V (evalSteps g 0 u) := by
    rw [run_eq]
    exact hv.up u hu hk
  have hh := signed_credit (Nat.cast_nonneg r) (by norm_num : (0:ℝ) ≤ 3/5) V g
    hv.bdd hv.cvx.lip hv.cvx.sub credit l hv' hc
  have hu : debt l * (1+(r:ℝ)^2*exp r) ≤ tolerance :=
    (le_div_iff₀ (by positivity)).mp (hd.trans (min_le_right _ _))
  have he : 1/(10*W^2) = 2*tolerance := by unfold tolerance; ring
  rw [he]
  linarith [debt_nonneg l]

end LongTails.Proofs.SignedSupply
