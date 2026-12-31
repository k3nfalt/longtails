import LongTails.Proofs.PowerMarginValley

open Real Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginFieldBound

open PowerMarginHash PowerMarginTiles PowerMarginMesh PowerMarginFields PowerMarginProfile
  PowerMarginRipple PowerMarginView PowerMarginValley

variable {d n m : ℕ} {h : ℝ}

lemma anywhere (h : ℝ) (u : Label m d n) (x v : Space d) :
    Smooth (fun t => weight h (ray x v t) u) := by
  intro k
  unfold weight window
  apply ContDiff.div_const
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    apply ContDiff.mul _ ih
    apply (wave_smooth k).comp
    simp only [ray,inner_add_left,real_inner_smul_left]
    fun_prop

lemma atom_regular (h : ℝ) (i : Tags m d n) (x v : Space d) :
    Smooth (fun t => atom h i (ray x v t)) :=
  fun k => (anywhere h i.1 x v k).mul (anywhere (2*h) i.2 x v k)

lemma square_regular (h : ℝ) (i : Tags m d n × Tags m d n) (x v : Space d) :
    Smooth (fun t => square h i (ray x v t)) :=
  fun k => (atom_regular h i.1 x v k).mul (atom_regular h i.2 x v k)

variable {ι : Type} [Fintype ι]

noncomputable def field (a : ι → Space d → ℝ) (z : EuclideanSpace ℝ ι) (x : Space d) :=
  ⟪lift a x,z⟫

lemma single_tail {a : ι → Space d → ℝ} {J : ℝ} (V : View (lift a) J)
    (hs : ∀ i x v, Smooth (fun t => a i (ray x v t))) (hj : 1 ≤ J)
    {l : ℕ} (hd : 1 ≤ entropy (Space d) l) (hl : 16*J^3 ≤ (2:ℝ)^l) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
      {z | ¬ Good (field a z) (64*√(entropy (Space d) l)*J^2)} ≤
      6*exp (-(entropy (Space d) l:ℝ)) := by
  let D := entropy (Space d) l
  let U (i : Fin 3) := {z | ∃ x v, ‖x‖ ≤ 1/2 ∧ ‖v‖ ≤ 1 ∧
      64*√D*J^2 < |iteratedDeriv i.val (along (lift a) z x v) 0|}
  have he (i : Fin 3) : (stdGaussian (EuclideanSpace ℝ ι)).real (U i) ≤ 2*exp (-(D:ℝ)) :=
    extreme V hj (by omega : i.val ≤ 2) hd hl
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le U).trans
    ((Finset.sum_le_sum (fun i _ => he i)).trans ?_))
  · intro z hz
    by_contra hu
    apply hz
    apply good_of_regular
    · intro x v
      change Smooth (along (lift a) z x v)
      rw [coords]
      intro k
      exact ContDiff.sum (fun i _ => contDiff_const.mul (hs i x v k))
    intro x v hx hv k hk
    exact le_of_not_gt fun ht => hu (Set.mem_iUnion.mpr ⟨⟨k,by omega⟩,x,v,hx,hv,ht⟩)
  simp [D]
  ring_nf
  exact le_rfl

end LongTails.Proofs.PowerMarginFieldBound
