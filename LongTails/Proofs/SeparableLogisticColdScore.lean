import LongTails.Proofs.SeparableLogisticTriplePair
import LongTails.Proofs.SeparableLogisticMixedWalk

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticColdScore

open SeparableLogisticTrajectory SeparableLogisticMass SeparableLogisticTriplePair

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B : ℝ}

lemma peak {u : E} (gp : 0<g) (unit : ‖u‖=1) (sep : ∀ i,g≤⟪u,x i⟫)
    (t : ℕ) (qt : 0<total x B t) :
    ∃ i,g^2*total x B t≤⟪point x B t,x i⟫ := by
  let q := coeff x B t
  let v := point x B t
  let Q := total x B t
  have norm := displacement_lower x q unit (coeff_nonneg x B t) sep
  rw [←point_eq] at norm
  change g*Q≤‖v‖ at norm
  have sq := pow_le_pow_left₀ (mul_nonneg gp.le qt.le) norm 2
  have sum : (∑ i,q i*⟪v,x i⟫)=‖v‖^2 := by
    conv_rhs => rw [←real_inner_self_eq_norm_sq,show v=∑ i,q i • x i from point_eq x B t]
    rw [inner_sum];simp only [real_inner_smul_right]
    rw [←show v=∑ i,q i • x i from point_eq x B t]
  by_contra! few
  have some : ∃ i,0<q i := by
    by_contra! none
    have eq : Q=0 := Finset.sum_eq_zero fun i _ => le_antisymm (none i) (coeff_nonneg x B t i)
    linarith only [qt,eq]
  obtain ⟨i,positive⟩ := some
  have strict : (∑ j,q j*⟪v,x j⟫)<∑ j,q j*(g^2*Q) := Finset.sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_left (few j).le (coeff_nonneg x B t j))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (few i) positive⟩
  rw [sum,←Finset.sum_mul] at strict
  change ‖v‖^2<Q*(g^2*Q) at strict
  nlinarith only [sq,strict]

lemma absent {u : E} (e : Fin 3≃ι) (gp : 0<g) (unit : ‖u‖=1) (sep : ∀ i,g≤⟪u,x i⟫)
    (Bp : 0<B) (t : ℕ) (qt : 0<total x B t)
    (a : ⟪point x B t,x (e 0)⟫<g^2*total x B t) (b : ⟪point x B t,x (e 1)⟫<g^2*total x B t) :
    weight x B t (e 2)≤Real.exp (-(B*g^2*total x B t)) := by
  have : Nonempty ι := ⟨e 0⟩
  obtain ⟨i,p⟩ := peak gp unit sep t qt
  obtain ⟨r,rfl⟩ := e.surjective i
  have last : r=2 := by fin_cases r <;> first | rfl | exact False.elim (not_lt_of_ge p a) | exact False.elim (not_lt_of_ge p b)
  subst r
  have bound := SeparableLogisticMixedWalk.cold_tail Bp.le p
  change Real.sigmoid (-(B*⟪point x B t,x (e 2)⟫))≤_
  rw [sub_zero,abs_of_nonneg (Real.sigmoid_nonneg _),←mul_assoc] at bound
  exact bound

end LongTails.Proofs.SeparableLogisticColdScore
