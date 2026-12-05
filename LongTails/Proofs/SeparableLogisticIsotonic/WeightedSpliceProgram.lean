import LongTails.Proofs.SeparableLogisticIsotonic.WeightedSpliceWalk

namespace LogisticRenewal.Weighted
open LogisticRenewal.Splice
noncomputable section
open scoped RealInnerProductSpace

structure Model (word : List (ℝ×ℝ)) (s v h c : ℝ) where
  E : Type
  [ng : NormedAddCommGroup E]
  [ip : InnerProductSpace ℝ E]
  I : Type
  T : Type
  A : Trace E I T
  walk : A.plays word
  mass : ⟪A.u,A.pos A.last⟫=s
  energy : ⟪A.pos A.last,A.pos A.last⟫=v
  dominates : Dominated A h
  price : ⟪A.u,A.u⟫=c

inductive Recipe where
  | empty
  | mark (a d : ℝ) (old : Recipe)
  | join (old next : Recipe)

namespace Recipe
def word : Recipe→List (ℝ×ℝ)
  | .empty=>[]
  | .mark a d t=>word t++[(a,d)]
  | .join l r=>word l++word r
def mass : Recipe→ℝ
  | .empty=>0
  | .mark a _ t=>mass t+a
  | .join l r=>mass l+mass r
def energy : Recipe→ℝ
  | .empty=>0
  | .mark a d t=>energy t+(a*d)^2
  | .join l r=>energy l+energy r
def height : Recipe→ℝ
  | .empty=>0
  | .mark a d t=>max (height t) ((energy t+(a*d)^2)/(mass t+a))
  | .join l r=>max (height l) ((energy l+height r*mass r)/(mass l+mass r))

def fee : Recipe→ℝ
  | .empty=>0
  | .mark _ d t=>fee t+(1/d)^2
  | .join l r=>max (fee l) (mass l^2/energy l+max 1 (max (fee r) (mass r/height l)))
def Valid : Recipe→Prop
  | .empty=>True
  | .mark a d t=>0<a ∧ 0<d ∧ Valid t
  | .join l r=>Valid l ∧ Valid r ∧ 0<mass l ∧ 0<energy l ∧ height l=energy l/mass l

def zeroTrace (c : ℝ) : Trace ℝ Empty Unit where
  u:=Real.sqrt c
  pos:=fun _=>0
  row:=Empty.elim
  pulse:=Empty.elim
  radius:=Empty.elim
  first:=()
  last:=()
  pre:=Empty.elim
  post:=Empty.elim
  origin:=rfl
  size:=by intro i;cases i
  unit:=by intro i;cases i
  sep:=by intro i;cases i
  exact:=by intro i;cases i
  touches:=by intro i;cases i
  support:=by intro _ i;cases i
  mass:=by simp

theorem realize (w : Recipe) (valid : w.Valid) {c : ℝ} (pay : w.fee≤c) :
    Nonempty (Model w.word w.mass w.energy w.height c) := by
  induction w generalizing c with
  | empty=>
    change 0≤c at pay
    refine ⟨{ E := ℝ
              I := Empty
              T := Unit
              A := zeroTrace c
              walk := .nil _
              mass := ?_
              energy := ?_
              dominates := ?_
              price := ?_ }⟩
    · simp [zeroTrace,mass]
    · simp [zeroTrace,energy]
    · simp [Dominated,zeroTrace,height]
    · simpa [zeroTrace,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using Real.sq_sqrt pay
  | mark a d t ih=>
    obtain ⟨ap,dp,tv⟩:=valid
    change t.fee+(1/d)^2≤c at pay
    obtain ⟨M⟩:=ih tv (c:=c-(1/d)^2) (by linarith)
    let :=M.ng
    let :=M.ip
    let H:ℝ:=max t.height ((t.energy+(a*d)^2)/(t.mass+a))
    have hmax : t.height≤H := le_max_left _ _
    have mp : 0≤t.mass := M.mass ▸(M.A.mass M.A.last).1
    have sum : 0<t.mass+a := add_pos_of_nonneg_of_pos mp ap
    have cap : t.energy+(a*d)^2≤H*(t.mass+a) := (div_le_iff₀ sum).mp (le_max_right _ _)
    refine ⟨{ E := WithLp 2 (M.E×ℝ)
              I := Option M.I
              T := Option M.T
              A := Marker.extend M.A a d ap dp
              walk := Marker.plays _ ap dp M.walk
              mass := ?_
              energy := ?_
              dominates := Marker.dominates M.A a d ap dp (h:=H) (fun t=>(M.dominates t).trans (mul_le_mul_of_nonneg_right hmax (M.A.mass t).1)) ?_
              price := ?_ }⟩
    · change ⟪M.A.u,M.A.pos M.A.last⟫+⟪1/d,a*d⟫=t.mass+a
      simp [M.mass,dp.ne']
    · change ⟪M.A.pos M.A.last,M.A.pos M.A.last⟫+⟪a*d,a*d⟫=t.energy+(a*d)^2
      rw [M.energy];simp [Real.norm_eq_abs,abs_of_pos ap,abs_of_pos dp]
    · rwa [M.energy,M.mass]
    · change ⟪Marker.dual M.A d,Marker.dual M.A d⟫=c
      rw [Marker.price,M.price]; ring
  | join l r hl hr=>
    obtain ⟨lc,rc,sp,vp,complete⟩:=valid
    change max (fee l) (l.mass^2/l.energy+max 1 (max r.fee (mass r/height l)))≤c at pay
    obtain ⟨leftCap,rightCap⟩:=max_le_iff.mp pay
    let k:=c-l.mass^2/l.energy
    have a : max 1 (max r.fee (r.mass/l.height))≤k := by dsimp [k]; linarith only [rightCap]
    obtain ⟨one,ranges⟩:=max_le_iff.mp a
    obtain ⟨rfee,rroom⟩:=max_le_iff.mp ranges
    obtain ⟨M⟩:=hl lc leftCap
    obtain ⟨Z⟩:=hr rc rfee
    let :=M.ng
    let :=M.ip
    let :=Z.ng
    let :=Z.ip
    have kp : 0<k := lt_of_lt_of_le zero_lt_one one
    have hp : 0<l.height := complete ▸ div_pos vp sp
    have room : r.mass≤k*l.energy/l.mass := by
      rw [mul_div_assoc,←complete];exact (div_le_iff₀ hp).mp rroom
    let J : JoinData M.A Z.A := {
      s:=l.mass
      v:=l.energy
      k:=k
      sp:=sp
      vp:=vp
      kp:=kp
      mass:=M.mass
      energy:=M.energy
      dom:=complete ▸ M.dominates
      price:=M.price.trans (by dsimp [k];ring)
      right_price:=Z.price
      room:=Z.mass.trans_le room }
    let H:ℝ:=max l.height ((l.energy+r.height*r.mass)/(l.mass+r.mass))
    have hj : l.energy/l.mass≤H := complete ▸ le_max_left _ _
    have sn : 0≤r.mass := Z.mass ▸ (Z.A.mass Z.A.last).1
    have totalPos : 0<l.mass+r.mass := add_pos_of_pos_of_nonneg sp sn
    have transport : l.energy+r.height*r.mass≤H*(l.mass+r.mass) :=
      (div_le_iff₀ totalPos).mp (le_max_right _ _)
    refine ⟨{ E := WithLp 2 (M.E×Z.E)
              I := M.I⊕Z.I
              T := M.T⊕Z.T
              A := J.join
              walk := J.plays M.walk Z.walk
              mass := (J.axis_eq _).trans (by rw [Z.mass];rfl)
              energy := (J.terminal_both _).trans (by rw [Z.energy];rfl)
              price := (left_left _ _).trans M.price
              dominates := J.dominates hj ?_ }⟩
    intro i
    obtain ⟨nn,le⟩:=Z.A.mass i
    rw [Z.mass] at le
    have feeId : (l.energy/l.mass)*l.mass=l.energy:=div_mul_cancel₀ _ sp.ne'
    change l.energy+⟪Z.A.pos Z.A.last,Z.A.pos i⟫≤H*(l.mass+⟪Z.A.u,Z.A.pos i⟫)
    by_cases rel : r.height≤H
    · nlinarith only [Z.dominates i,mul_le_mul_of_nonneg_right hj sp.le,feeId,mul_le_mul_of_nonneg_right rel nn]
    · nlinarith only [Z.dominates i,transport,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr (le_of_not_ge rel))]

end Recipe
end
end LogisticRenewal.Weighted
