import LongTails.Proofs.SeparableLogisticIsotonic.WeightedSpliceJoin

namespace LogisticRenewal.Weighted
open LogisticRenewal.Splice
noncomputable section
open scoped RealInnerProductSpace
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {I T I' T' : Type*}

namespace JoinData
variable {A : Trace E I T} {Z : Trace K I' T'} (J : JoinData A Z)
lemma terminal_both (t : T') :
    ⟪J.X (Sum.inr Z.last),J.X (Sum.inr t)⟫=J.v+⟪Z.pos Z.last,Z.pos t⟫ := by
  have od : ⟪A.pos A.last,J.U⟫=0 := by rw [real_inner_comm,J.ort]
  change ⟪left (A.pos A.last)+right J.U Z.u (Z.pos Z.last) J.k,
    left (A.pos A.last)+right J.U Z.u (Z.pos t) J.k⟫=_
  rw [inner_add_right,inner_add_left,left_left,J.energy,real_inner_comm (left _) (right ..),
    left_right,od,mul_zero,add_zero,right_right_after _ _ _ _ _ J.kp od J.U_sq J.right_price]

lemma dominates {h : ℝ} (hi : J.v/J.s≤h)
    (cap : ∀ t,J.v+⟪Z.pos Z.last,Z.pos t⟫≤h*(J.s+⟪Z.u,Z.pos t⟫)) :
    Dominated J.join h := by
  intro t;cases t with
  | inl t=>
    have hp : 0<J.v/J.s := div_pos J.vp J.sp
    have form : J.U=A.u-(J.v/J.s)⁻¹ • A.pos A.last := by rw [U,LogisticRenewal.Splice.residual,inv_div]
    have room : ⟪Z.u,Z.pos Z.last⟫≤J.k*(J.v/J.s) := by rw [←mul_div_assoc];exact J.room
    have before:=left_terminal J.kp hp form (J.dom t) room
    change _≤h*⟪left A.u,left (K:=K) (A.pos t)⟫
    exact before.trans (mul_le_mul_of_nonneg_right hi (by rw [left_left];exact (A.mass t).1))
  | inr t=>
    change ⟪J.X (Sum.inr Z.last),J.X (Sum.inr t)⟫≤h*⟪left A.u,J.X (Sum.inr t)⟫
    rw [J.terminal_both,J.axis_eq];exact cap t

lemma pooled {h b : ℝ} (hi : J.v/J.s≤h) (rightdom : Dominated Z b)
    (bal : J.v+b*⟪Z.u,Z.pos Z.last⟫=h*(J.s+⟪Z.u,Z.pos Z.last⟫)) :
    Dominated J.join h := by
  apply J.dominates hi
  intro t
  have id : (J.v/J.s)*J.s=J.v := div_mul_cancel₀ _ J.sp.ne'
  have p:=pooled_height (j:=J.v/J.s) hi (id ▸ bal) J.sp.le (Z.mass t).1 (Z.mass t).2
  linarith only [rightdom t,id,p]

lemma retained {h : ℝ} (hi : J.v/J.s=h) (rightdom : Dominated Z h) :
    Dominated J.join h := by
  apply J.dominates hi.le
  intro t
  have id : h*J.s=J.v := by rw [←hi,div_mul_cancel₀ _ J.sp.ne']
  rw [mul_add,id];exact add_le_add_right (rightdom t) _
end JoinData

namespace Marker
variable (A : Trace E I T) (a d : ℝ) (ha : 0<a) (hd : 0<d)
def state : Option T → WithLp 2 (E×ℝ)
  | some t=>left (A.pos t)
  | none=>WithLp.toLp 2 (A.pos A.last,a*d)
def vector : Option I → WithLp 2 (E×ℝ)
  | some i=>left (A.row i)
  | none=>WithLp.toLp 2 (0,d)
def dual : WithLp 2 (E×ℝ) := WithLp.toLp 2 (A.u,1/d)
def extend : Trace (WithLp 2 (E×ℝ)) (Option I) (Option T) where
  u:=dual A d
  pos:=state A a d
  row:=vector A d
  pulse:=fun i=>i.elim a A.pulse
  radius:=fun i=>i.elim d A.radius
  first:=some A.first
  last:=none
  pre:=fun i=>some (i.elim A.last A.pre)
  post:=Option.map A.post
  origin:=by simp [state,A.origin,left]
  size:=by intro i;cases i with | none=>exact ha | some i=>exact A.size i
  unit:=by intro i;cases i with | some i=>exact (left_left _ _).trans (A.unit i) | none=> simp [vector,Real.norm_eq_abs,sq_abs]
  sep:=by
    intro i; cases i with
    | none=>simp [dual,vector,hd.ne']
    | some i=>simpa [dual,vector,left] using A.sep i
  exact:=by
    intro i;cases i with
    | some i=>change left (A.pos (A.post i))=left (A.pos (A.pre i))+A.pulse i • left (A.row i)
              rw [A.exact,left_linear]
    | none=>apply WithLp.ofLp_injective 2; simp [state,vector,left]
  touches:=by
    intro i;cases i with
    | some i=>exact (left_left _ _).trans (A.touches i)
    | none=>simp [state,vector,left]
  support:=by
    intro t i; cases t <;> cases i <;> simp [vector,state,left,ha.le,hd.le,A.support,mul_nonneg, mul_comm]
  mass:=by
    intro t; cases t with
    | none=>simp [dual,state,hd.ne'];linarith only [(A.mass A.last).1,ha]
    | some t=>simp only [dual,state,left,WithLp.prod_inner_apply]; simp [hd.ne',mul_comm];constructor
              · exact (A.mass t).1
              · linarith only [(A.mass t).2,ha]
lemma price : ⟪dual A d,dual A d⟫=⟪A.u,A.u⟫+(1/d)^2 := by
  change ⟪A.u,A.u⟫+⟪1/d,1/d⟫=⟪A.u,A.u⟫+(1/d)^2
  simp [Real.norm_eq_abs,sq_abs]
lemma dominates {h : ℝ} (input : Dominated A h)
    (cap : ⟪A.pos A.last,A.pos A.last⟫+(a*d)^2≤h*(⟪A.u,A.pos A.last⟫+a)) :
    Dominated (extend A a d ha hd) h := by
  intro t;cases t with
  | some t=>simpa [extend,state,left,dual] using input t
  | none=>change ⟪A.pos A.last,A.pos A.last⟫+⟪a*d,a*d⟫≤h*(⟪A.u,A.pos A.last⟫+⟪1/d,a*d⟫)
          simpa [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hd.ne',abs_of_pos ha,abs_of_pos hd,mul_comm,mul_left_comm,mul_assoc] using cap
end Marker
end
end LogisticRenewal.Weighted
