import LongTails.Proofs.SeparableLogisticThermalSwitch
import LongTails.Proofs.SeparableLogisticThermalLedger

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalOne

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalModel SeparableLogisticThermalRegion SeparableLogisticThermalMicro
open SeparableLogisticThermalLabels SeparableLogisticThermalLedger
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ : ℝ} {z : Rows x g} {s : ℕ}

lemma cost (F : Model z y B m θ τ) (base : Fin 3≃ι) (f : Slice x y B m s (width g))
    (none : label z B θ s (width g)=none) :
    (width g:ℝ)≤credit (y^64) B (total x B (s+width g))-credit (y^64) B (total x B s) := by
  let P := total x B s
  let Q := total x B (s+width g)-P
  let c := y^64
  have y1 : 1≤y := by linarith only [F.large]
  have yp := zero_lt_one.trans_le y1
  have c1 : 1≤c := one_le_pow₀ y1
  have cp := zero_lt_one.trans_le c1
  have bp := (signs F).2.2.1
  have pp : 0<P := (by dsimp only [SeparableLogisticThermalParameters.origin];positivity :
    0<SeparableLogisticThermalParameters.origin B y).trans_le f.start
  have limit := (durations F base).2.2.2
  change (width g:ℝ)≤132*c at limit
  have qn : 0≤Q := sub_nonneg.mpr (total_mono x B (Nat.le_add_right s (width g)))
  have eq : P+Q=total x B (s+width g) := by dsimp only [Q];ring
  have hook := log_part cp bp.le pp qn
  rw [←eq]
  rcases no_label z none with dirty|cover
  · have cost := SeparableLogisticThermalSwitch.spent F dirty
    have lp := Real.log_nonneg (by linarith only [div_nonneg bp.le cp.le] : 1≤1+B/c)
    change 1/2≤Q at cost
    apply le_trans _ hook.2
    nlinarith only [limit,mul_le_mul_of_nonneg_left cost cp.le,mul_nonneg (mul_nonneg cp.le qn) lp,mul_nonneg cp.le qn]
  · have all (i : ι) : ∃ h,s≤h ∧ h≤s+width g ∧ z.score B h i≤τ := by
      obtain ⟨j,hj,hit⟩ := cover i
      exact ⟨s+j,by omega,by omega,warm F hit⟩
    have pay := (F.dual s).trans (z.cover (signs F).1.le B all)
    have raw : z.used B (s+width g)-z.used B s≤Q := by
      dsimp only [Q,P,Rows.used,total];rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [←sub_mul]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (coeff_mono x B i (Nat.le_add_right s (width g)))) (z.len i).2
    have W := weights F
    have light := SeparableLogisticThermalModel.light F f
    have reduce : P/y^4≤P := div_le_self pp.le (one_le_pow₀ y1)
    have tn := (signs F).2.2.2.2.2.2.2
    change P≤_ at pay
    change 64*(∑ i,z.w i)*τ≤P/y^4 at light
    have charge : P≤2*c*Q := by
      nlinarith only [pay,light,reduce,mul_le_mul_of_nonneg_left raw W.1,mul_le_mul_of_nonneg_right W.2 qn,pp]
    have l := SeparableLogisticThermalAngle.logarithmic_charge pp qn (by positivity : 0≤2^37*c^2)
      (t:=(width g:ℝ)) (by
        intro _
        rw [mul_div_assoc',le_div_iff₀ pp]
        nlinarith only [mul_le_mul_of_nonneg_right limit pp.le,mul_le_mul_of_nonneg_left charge cp.le,mul_nonneg (sq_nonneg c) qn])
      (by intro _;nlinarith only [limit,mul_le_mul_of_nonneg_left c1 cp.le,sq_nonneg c])
    apply le_trans _ hook.1
    convert l using 1; ring

end LongTails.Proofs.SeparableLogisticThermalOne
