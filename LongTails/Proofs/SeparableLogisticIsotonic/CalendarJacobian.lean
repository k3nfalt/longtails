import LongTails.Proofs.SeparableLogisticIsotonic.CalendarInverse

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarJacobian
noncomputable section
open SeparableLogisticRankInverse SeparableLogisticPhysicalInverse SeparableLogisticSecants
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Local (F : E → E) (o : E) (b : ℝ) where
  axis : E
  unit : ‖axis‖=1
  d : ℝ
  hot : 16≤d
  vary : ∀ u v, ‖u‖≤1/8 → ‖v‖≤1/8 →
    ∃ a r, (7/8)*d≤a ∧ a≤(8/7)*d ∧ ‖r‖≤2*b*‖u-v‖ ∧
      F (o+u)-F (o+v)=rank axis a (u-v)-r

variable {F : E → E} {o : E} {b : ℝ}

lemma stable (h : Local F o b) (u v : E) (hu : ‖u‖≤1/8) (hv : ‖v‖≤1/8) :
    (1-2*b)*‖u-v‖≤‖F (o+u)-F (o+v)‖ := by
  obtain ⟨a,r,lo,_,small,eq⟩ := h.vary u v hu hv
  have aa : 2≤a := by linarith only [lo,h.hot]
  have inv := norm_le h.axis a h.unit aa (rank h.axis a (u-v))
  rw [(cancel _ _ h.unit (by linarith only [aa]) _).1] at inv
  have sum := norm_add_le (F (o+u)-F (o+v)) r
  have e : F (o+u)-F (o+v) + r = rank h.axis a (u-v) := by rw [eq,sub_add_cancel]
  rw [e] at sum
  linarith only [inv,sum,small]

lemma linearize (h : Local F o b) (cold : b≤1/64) (u v : E)
    (hu : ‖u‖≤1/8) (hv : ‖v‖≤1/8) :
    ‖(u-v)-inverse h.axis h.d (F (o+u)-F (o+v))‖≤(1/4)*‖u-v‖ := by
  obtain ⟨a,r,lo,hi,small,eq⟩:=h.vary u v hu hv
  have dt : 0<h.d-1:=by linarith only [h.hot]
  have amax : |a-h.d|/(h.d-1)≤1/6:=by
    rw [div_le_iff₀ dt,abs_le]
    constructor <;> linarith only [lo,hi,h.hot]
  let z:=u-v
  have coeff : rank h.axis h.d z - rank h.axis a z = ((a-h.d)*⟪z,h.axis⟫) • h.axis := by
    simp only [rank,sub_mul,sub_smul];abel
  have scalar : ‖inverse h.axis h.d (((a-h.d)*⟪z,h.axis⟫) • h.axis)‖ ≤ ‖z‖/6 := by
    rw [axis _ _ _ h.unit (by linarith only [h.hot]),norm_smul,h.unit,mul_one,Real.norm_eq_abs,
      abs_div,abs_neg,abs_of_pos dt,abs_mul,mul_div_right_comm]
    have val:|⟪z,h.axis⟫|≤‖z‖:=by simpa only [h.unit,mul_one] using abs_real_inner_le_norm z h.axis
    linarith only [mul_le_mul amax val (abs_nonneg ⟪z,h.axis⟫) (by norm_num)]
  have dom := norm_le h.axis h.d h.unit (by linarith only [h.hot]) r
  have eq' : rank h.axis h.d z - (F (o+u)-F (o+v)) = ((a-h.d)*⟪z,h.axis⟫) • h.axis + r := by rw [eq,←coeff];abel
  have ee := congrArg (inverse h.axis h.d) eq'
  rw [sub,(cancel _ _ h.unit (by linarith only [h.hot]) _).1,add] at ee
  change ‖z-_‖≤1/4*‖z‖
  rw [ee]
  apply (norm_add_le ..).trans
  change ‖r‖≤2*b*‖z‖ at small
  nlinarith only [dom,scalar,small,norm_nonneg z,mul_le_mul_of_nonneg_right cold (norm_nonneg z)]

lemma preimage [CompleteSpace E] (h : Local F o b) (cold : b≤1/64) (target : E)
    (dist : ‖target-F o‖≤1/16) : ∃u, ‖u‖≤1/8 ∧ F (o+u)=target := by
  let update := fun u => u-inverse h.axis h.d (F (o+u)-target)
  have dt:1<h.d:=by linarith only [h.hot]
  have zero : ‖update 0‖≤1/16:=by
    dsimp only [update];rw [add_zero,zero_sub,norm_neg]
    apply (norm_le _ _ h.unit (by linarith only [h.hot]) _).trans
    simpa only [norm_sub_rev (F o)] using dist
  obtain ⟨u,uu,hit⟩:=fixed_ball update zero (fun u hu v hv => by
    have diff : update u-update v=(u-v)-inverse h.axis h.d (F (o+u)-F (o+v)):=by
      dsimp only [update];rw [sub,sub,sub];abel
    rw [diff];exact linearize h cold u v hu hv)
  change u-_=u at hit
  have z:=sub_eq_self.mp hit
  have clean:=(cancel h.axis h.d h.unit dt (F (o+u)-target)).2
  rw [z,rank,inner_zero_left,mul_zero,zero_smul,sub_zero] at clean
  exact ⟨u,uu,sub_eq_zero.mp clean.symm⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarJacobian
