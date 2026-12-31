import LongTails.Proofs.PowerMarginPanelPlay
import LongTails.Proofs.PowerMarginOrbitEntropy

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

open PowerMarginPrefix PowerMarginPolicy

variable {n : ℕ} (S : Session k d (Bits d)) (D : Tree n d)
    (T : (Fin k → Bits d) → Trial n) (g : (Fin k → Bits d) → Tape n → ℝ) (c : ℝ)

variable [NeZero k]

lemma audit (R : S.Sensor)
    (hp : ∀ z i t, (T z).p i t true = S.chance R (D.ask i t).1 (D.ask i t).2 z)
    (A : Fin k → Fin d → ℝ) (hb : ∀ t, pressure (fun z => g z t) ≤ allowance A)
    (hg : ∀ z u, g z u ≤ 0)
    (hm : 6*n*exp (-10*S.L) ≤ S.w.q) (he : 8*n*R.η ≤ 1) :
    (∑ i, ∑ j, spread (A i j))/2 ≤ (𝔼 z, ∑ t, (T z).mass n t * (S.cost z ⊥ (route D n t) - g z t)) + n*S.fee := by
  let t : Tape n := fun _ => true
  let c := 1+4*R.η
  have hr : c^n ≤ 2 := by
    have := R.pos
    have ha : (n:ℝ)*(4*R.η) ≤ 1/2 := by linarith
    have hc : c ≤ exp (4*R.η) := by unfold c; linarith [add_one_le_exp (4*R.η)]
    refine le_trans (pow_le_pow_left₀ (by unfold c; positivity) hc n) ?_
    rw [← exp_nat_mul]
    apply (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hf := PowerMarginOrbit.charge A (S.play D T g R hp hb hg n le_rfl t ⊥ Set.univ 0 S.knows_empty
    (by simpa using hm))
  let f z := ∑ u, (T z).mass n u * (S.cost z ⊥ (route D n u) - g z u)
  have hu (z) : -2 * (f z + n*S.fee) ≤ S.score D T g c n t ⊥ z := by
    have hh : 0 ≤ f z + n*S.fee := add_nonneg
      (sum_nonneg (fun u _ => mul_nonneg ((T z).pos n u)
        (sub_nonneg.mpr ((hg z u).trans (S.cost_pos _ _ _)))))
      (mul_nonneg (by positivity) S.fee_pos)
    apply le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hr) hh)
    simp only [score,income,bill,visit_root,f,mul_sub,sum_sub_distrib]
    exact le_of_eq (by ring)
  have hv := (expect_le_expect (s:=univ) fun z _ => hu z).trans hf
  rw [←mul_expect,expect_add_distrib,Fintype.expect_const] at hv
  change (∑ i, ∑ j, spread (A i j))/2 ≤ (𝔼 z, f z) + n*S.fee
  linarith

end Session

end LongTails.Proofs.PowerMarginPanel
