import LongTails.Proofs.SeparableLogisticIsotonic.CalendarCalibration

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
noncomputable section
open CalendarProduct LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {I J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def scale (A:Trace I E) {v:ℝ} (vp:0<v) : Trace I E where
  length:=A.length
  event:=A.event
  row:=A.row
  dose i:=v*A.dose i
  threshold i:=v*A.threshold i
  pos k:=v • A.pos k
  axis:=A.axis
  last:=A.last
  gap:=v*A.gap
  slack:=v^2*A.slack
  nonempty:=A.nonempty
  origin:=by rw [A.origin,smul_zero]
  positive i:=mul_pos vp (A.positive i)
  sep:=A.sep
  endEvent:=A.endEvent
  move k hk:=by rw [A.move k hk,smul_add,smul_smul]
  active k hk:=by rw [real_inner_smul_left,A.active k hk]
  inactive k hk i hi:=by rw [real_inner_smul_left,←mul_sub];exact mul_le_mul_of_nonneg_left (A.inactive k hk i hi) vp.le
  post i:=by rw [real_inner_smul_left,←mul_sub];exact mul_le_mul_of_nonneg_left (A.post i) vp.le
  terminal k hk:=by rw [←smul_sub,real_inner_smul_left,real_inner_smul_right,←mul_assoc,←pow_two]
                    exact mul_le_mul_of_nonneg_left (A.terminal k hk) (sq_nonneg _)

lemma scaleCalibration (A:Trace I E) {v L:ℝ} (vp:0<v) (h:Calibration A L):Calibration (scale A vp) L:=⟨h.interpolate⟩

lemma scaleProgress (A:Trace I E) {v:ℝ} (vp:0<v) (k:ℕ) : progress (scale A vp) k=v*progress A k:=real_inner_smul_left ..

lemma normPos (A:Trace I E) (hn:∀i,‖A.row i‖≤1) {k:ℕ} (hk:k≤A.length):
    ‖A.pos k‖≤progress A k:=by
  rw [total A hk]
  induction k with
  | zero=>simp [A.origin]
  | succ k ih=>
    have small:k<A.length:=by omega
    rw [A.move k small,Finset.sum_range_succ]
    apply (norm_add_le ..).trans
    apply add_le_add (ih small.le)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (A.positive _)]
    exact mul_le_of_le_one_right (A.positive _).le (hn _)

lemma makeRoom (A:Trace I E) (B:Trace J F) {G:ℝ} (gn:0≤G) (cold:G≤A.gap)
    (neg:∀i,A.threshold i≤0) (Bgap:2*G≤B.gap)
    (slack:∀j,2*G*B.dose j+G*progress A A.length≤A.slack)
    (sm:∀j,2*progress A A.length<B.dose j)
    (axis:∀j,G*‖A.axis‖^2≤B.dose j) : Room A B G G :=by
  have S0:= (extent A le_rfl).1
  have D0:=A.terminal 0 A.nonempty
  rw [A.origin,sub_zero] at D0
  have asq:⟪A.axis,A.pos A.length⟫=progress A A.length:=real_inner_comm ..
  have sq: G*⟪A.axis,A.pos A.length⟫ ≤ ⟪A.pos A.length,A.pos A.length⟫:=by
    rw [asq];have sh:=slack B.last
    linarith only [D0,sh,mul_nonneg gn (B.positive B.last).le]
  have bounds(j:J)(s:ℝ)(mem:s∈({0,G}:Set ℝ)):
      B.dose j/2 < mass A.axis (A.pos A.length) (B.dose j) s ∧
        mass A.axis (A.pos A.length) (B.dose j) s ≤ 2*B.dose j:=by
    have srange: 0≤s ∧ s≤G:=by rcases mem with eq|eq <;> simp_all [Set.mem_singleton_iff]
    rw [mass,asq,real_inner_self_eq_norm_sq]
    constructor
    · linarith only [sm j,mul_nonneg srange.1 (sq_nonneg ‖A.axis‖)]
    · linarith only [mul_le_mul_of_nonneg_right srange.2 (sq_nonneg ‖A.axis‖),axis j,S0]
  refine ⟨gn,gn,cold,fun i=>by linarith only [neg i],sq,fun j s mem=>?_,fun j s mem=>?_,fun j s mem=>?_⟩
  · exact (half_pos (B.positive j)).trans (bounds j s mem).1
  · nlinarith only [mul_le_mul_of_nonneg_left (bounds j s mem).2 gn,mul_le_mul_of_nonneg_left Bgap (B.positive j).le]
  · linarith only [mul_le_mul_of_nonneg_left (bounds j s mem).2 gn,slack j,mul_assoc (2:ℝ) G (B.dose j),
      mul_left_comm (2:ℝ) G (B.dose j)]

variable [DecidableEq J]
lemma combinedProgress (A:Trace I E) (B:Trace J F) {G:ℝ} (h:Room A B G G) :
    progress (compose A B h) ((compose A B h).length)= G*‖A.axis‖^2+progress B B.length:=by
  change ⟪point A B G ((A.length+1)*B.length),combine A.axis B.axis⟫=_
  rw [finish,dot,real_inner_smul_left,real_inner_self_eq_norm_sq];rfl

lemma thresholdSign (A:Trace I E) (B:Trace J F) {G:ℝ} (h:Room A B G G)
    (an:∀i,A.threshold i≤0) (bn:∀j,B.threshold j≤0) : ∀i,(compose A B h).threshold i≤0:=by
  intro i
  cases i with
  | inl i=>exact an i
  | inr j=>
    change cut _ _ _ _ _≤0
    have mem:=pitch_mem B G j
    have sp:0≤pitch B G j ∧ pitch B G j≤G:=by rcases mem with e|e <;> simp_all [Set.mem_singleton_iff,h.shift]
    have sn:0≤⟪A.axis,A.pos A.length⟫:=by rw [real_inner_comm];exact (extent A le_rfl).1
    unfold cut
    apply div_nonpos_of_nonpos_of_nonneg _ (h.positive _ _ (pitch_mem ..)).le
    rw [inner_sub_right,real_inner_smul_right,←real_inner_comm (A.pos _) A.axis]
    linarith only [h.square,mul_le_mul_of_nonneg_right sp.2 sn,mul_nonpos_of_nonneg_of_nonpos (B.positive j).le (bn j)]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
