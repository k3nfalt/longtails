import LongTails.Proofs.SeparableLogisticIsotonic.WeightedSpliceTrace

namespace LogisticRenewal.Weighted
open LogisticRenewal.Splice
noncomputable section
open scoped RealInnerProductSpace
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {I T I' T' : Type*} (A : Trace E I T) (Z : Trace K I' T')

structure JoinData (A : Trace E I T) (Z : Trace K I' T') where
  s : ℝ
  v : ℝ
  k : ℝ
  sp : 0<s
  vp : 0<v
  kp : 0<k
  mass : ⟪A.u,A.pos A.last⟫=s
  energy : ⟪A.pos A.last,A.pos A.last⟫=v
  dom : Dominated A (v/s)
  price : ⟪A.u,A.u⟫=k+s^2/v
  right_price : ⟪Z.u,Z.u⟫=k
  room : ⟪Z.u,Z.pos Z.last⟫≤k*v/s

namespace JoinData
variable {A Z} (J : JoinData A Z)
def U : E := LogisticRenewal.Splice.residual A.u (A.pos A.last) J.s J.v
lemma ort : ⟪J.U,A.pos A.last⟫=0 :=
  residual_orthogonal J.vp J.energy J.mass
lemma U_sq : ⟪J.U,J.U⟫=J.k := by
  rw [U,residual_sq J.vp J.energy J.price J.mass]; ring
lemma axis : ⟪A.u,J.U⟫=J.k := by
  rw [U,LogisticRenewal.Splice.residual,inner_sub_right,real_inner_smul_right,J.price,J.mass]; ring

def X (t : T⊕T') : WithLp 2 (E×K) :=
  t.elim (fun i=>left (A.pos i)) (fun i=>left (A.pos A.last)+right J.U Z.u (Z.pos i) J.k)
def R (i : I⊕I') : WithLp 2 (E×K) :=
  i.elim (fun i=>left (A.row i)) (fun i=>right J.U Z.u (Z.row i) J.k)
lemma prejunction : J.X (Sum.inr Z.first)=J.X (Sum.inl A.last) := by
  simp [X,Z.origin,right_zero]
lemma axis_eq (t : T') :
    ⟪left A.u,J.X (Sum.inr t)⟫=J.s+⟪Z.u,Z.pos t⟫ := by
  change ⟪left A.u,left (A.pos A.last)+right J.U Z.u (Z.pos t) J.k⟫=_
  rw [inner_add_right,left_left,left_right,J.axis,div_mul_cancel₀ _ J.kp.ne',J.mass]
lemma isometry (i : I') (t : T') :
    ⟪J.X (Sum.inr t),J.R (Sum.inr i)⟫=⟪Z.pos t,Z.row i⟫ := by
  apply right_right_after _ _ _ _ _ J.kp _ J.U_sq J.right_price
  rw [real_inner_comm,J.ort]

def join : Trace (WithLp 2 (E×K)) (I⊕I') (T⊕T') where
  u:=left A.u
  pos:=J.X
  row:=J.R
  pulse:=Sum.elim A.pulse Z.pulse
  radius:=Sum.elim A.radius Z.radius
  first:=.inl A.first
  last:=.inr Z.last
  pre:=Sum.map A.pre Z.pre
  post:=Sum.map A.post Z.post
  origin:=by change left (A.pos A.first)=0; simp [A.origin,left]
  size:=by intro i; cases i with | inl i=>exact A.size i | inr i=>exact Z.size i
  unit:=by
    intro i
    cases i with
    | inl i=>exact (left_left _ _).trans (A.unit i)
    | inr i=>exact (right_right _ _ _ _ J.kp J.U_sq J.right_price).trans (Z.unit i)
  sep:=by
    intro i; cases i with
    | inl i=>exact (left_left _ _).trans (A.sep i)
    | inr i=>
      change ⟪left A.u,right J.U Z.u (Z.row i) J.k⟫=1
      rw [left_right,J.axis,div_mul_cancel₀ _ J.kp.ne',Z.sep]
  exact:=by
    intro i; cases i with
    | inl i=>change left (A.pos (A.post i))=left (A.pos (A.pre i))+A.pulse i • left (A.row i)
             rw [A.exact,left_linear]
    | inr i=>change left _+right J.U Z.u (Z.pos (Z.post i)) J.k=(_+_)+Z.pulse i • right J.U Z.u (Z.row i) J.k
             rw [Z.exact,right_linear,add_assoc]
  touches:=by
    intro i; cases i with
    | inl i=>exact (left_left _ _).trans (A.touches i)
    | inr i=>exact (J.isometry i _).trans (Z.touches i)
  support:=by
    intro t i; cases t with
    | inl t=>
      cases i with
      | inl i=>exact (A.support t i).trans_eq (left_left _ _).symm
      | inr i=>exact left_support J.kp J.sp J.vp (J.dom t) (by rw [Z.sep];norm_num)
    | inr t=>
      cases i with
      | inr i=>exact (Z.support t i).trans_eq (J.isometry i t).symm
      | inl i=>
        rw [real_inner_comm]
        apply right_support J.kp J.sp J.vp
        · rw [real_inner_comm];exact A.support A.last i
        · rw [real_inner_comm,A.sep]
        · exact (Z.mass t).1
        · exact (Z.mass t).2.trans J.room
  mass:=by
    intro t; rw [J.axis_eq]
    cases t with
    | inl t=>
      change 0≤⟪left A.u,left (A.pos t)⟫ ∧ ⟪left A.u,left (A.pos t)⟫≤_
      rw [left_left]
      exact ⟨(A.mass t).1,by linarith only [(A.mass t).2,J.mass,(Z.mass Z.last).1]⟩
    | inr t=>rw [J.axis_eq];exact ⟨add_nonneg J.sp.le (Z.mass t).1,add_le_add_right (Z.mass t).2 _⟩

end JoinData
end
end LogisticRenewal.Weighted
