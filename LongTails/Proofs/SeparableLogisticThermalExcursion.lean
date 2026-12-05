import LongTails.Proofs.SeparableLogisticThermalFast
import LongTails.Proofs.SeparableLogisticThermalPolynomial
import LongTails.Proofs.SeparableLogisticThermalScaling
import LongTails.Proofs.SeparableLogisticThirdReturn

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalExcursion

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalModel SeparableLogisticThermalMicro SeparableLogisticThermalRegion
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

structure Return (z : Rows x g) (e : Fin 3≃ι) (y B m θ τ : ℝ) (s T : ℕ) : Prop where
  slice : Slice x y B m s (T+width g)
  segment : Segment z e B m s T
  whole : width g≤T
  next : ∃ h,s+T≤h ∧ h<s+T+width g ∧ z.score B h (e 2)≤τ ∧ (∀ i,0≤z.score B h i) ∧
    ∀ j,s≤j → j<h → weight x B j (e 2)≤θ

lemma used {s t : ℕ} (z : Rows x g) (st : s≤t) :
    z.used B t-z.used B s≤total x B t-total x B s := by
  dsimp only [Rows.used,total];rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [←sub_mul];exact mul_le_of_le_one_right (sub_nonneg.mpr (coeff_mono x B i st)) (z.len i).2

lemma payment (F : Model z y B m θ τ) (X : Return z e y B m θ τ s T) :
    let P := total x B s
    let Q := total x B (s+(T+width g))-P
    0<P ∧ P≤2*y^64*Q ∧ 0≤Q ∧ Q≤512*y^64 := by
  intro P Q
  have yp : 0<y := by linarith only [F.large]
  have y1 : 1≤y := by linarith only [F.large]
  have S := X.segment
  have f := X.slice
  have Pp : 0<P := (by dsimp only [SeparableLogisticThermalParameters.origin];positivity [S.temperature] :
    0<SeparableLogisticThermalParameters.origin B y).trans_le f.start
  have qn : 0≤Q := sub_nonneg.mpr (total_mono x B (Nat.le_add_right s (T+width g)))
  have up : Q≤512*y^64 := by dsimp only [Q];linarith only [f.bound,Pp]
  obtain ⟨_,long,cap,_⟩ := durations F e
  have long' := long.trans_le (Nat.cast_le.mpr (cap.trans X.whole))
  obtain ⟨h,hs,ht,hit,_,_⟩ := X.next
  have all (i : ι) : ∃ j,s≤j ∧ j≤s+(T+width g) ∧ z.score B j i≤τ := by
    obtain ⟨a,rfl⟩ := e.surjective i
    by_cases eq : a=2
    · subst a;exact ⟨h,by omega,by omega,hit⟩
    · obtain ⟨j,l,r,w⟩ := touches F S long' eq
      exact ⟨j,l,by omega,w⟩
  have gain := (F.dual s).trans (z.cover S.positive.le B all)
  have W := weights F
  have light := SeparableLogisticThermalModel.light F f
  have cmp : P/y^4≤P := (div_le_self Pp.le (one_le_pow₀ y1))
  have lim := mul_le_mul_of_nonneg_left (used (B:=B) z (Nat.le_add_right s (T+width g))) W.1
  refine ⟨Pp,?_,qn,up⟩
  change P≤_ at gain
  change 64*(∑ i,z.w i)*τ≤P/y^4 at light
  change _≤(∑ i,z.w i)*Q at lim
  nlinarith only [gain,light,cmp,lim,mul_le_mul_of_nonneg_right W.2 qn,Pp]

lemma coarse (F : Model z y B m θ τ) (X : Return z e y B m θ τ s T) :
    SeparableLogisticTriplePair.angle z e*(z.l (e 1))^2*T≤2^25*y := by
  have f := X.slice
  obtain ⟨_,_,Bp,_,_,cal,_,_⟩ := signs F
  let Q := total x B (s+T)-total x B s
  have non : 0≤Q := sub_nonneg.mpr (total_mono x B (Nat.le_add_right s T))
  have lo := (payment F X).1
  have endCap := (total_mono x B (show s+T≤s+(T+width g) by omega)).trans f.bound
  have cap : Q≤512*y^64 := by dsimp only [Q];linarith only [endCap,lo]
  have bp := X.segment.positive.trans_le (z.len (e 1)).1
  have sq := pow_le_pow_left₀ bp.le (z.len (e 1)).2 2
  rw [one_pow] at sq
  apply SeparableLogisticThermalScaling.polynomial F.large Bp.le non sq X.segment.angle.le
    (by dsimp only [SeparableLogisticTriplePair.angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2])
    F.high cap (SeparableLogisticThermalPure.time X.segment cal)

end LongTails.Proofs.SeparableLogisticThermalExcursion
