import LongTails.Proofs.SeparableLogisticIsotonic.CalendarNesting

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
noncomputable section
open CalendarProduct LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {I J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Reads (A : Trace I E) (w : E) (x : I → ℝ) := ∀ i, ⟪w,A.row i⟫ = x i

lemma path_read (A : Trace I E) (w : E) (x : I → ℝ) (reads : Reads A w x) {k:ℕ} (hk:k≤A.length) :
    ⟪w,A.pos k⟫=∑i∈Finset.range k,A.dose (A.event i)*x (A.event i) := by
  induction k with
  | zero => simp [A.origin]
  | succ k ih =>
    have small:k<A.length:=by omega
    rw [A.move _ small,inner_add_right,real_inner_smul_right,reads,ih small.le,Finset.sum_range_succ]

lemma path_bound (A : Trace I E) (w : E) (x : I → ℝ) {K:ℝ} (reads : Reads A w x)
    (bound:∀ i, |x i|≤K) :
    |⟪w,A.pos A.length⟫| ≤ progress A A.length*K := by
  rw [path_read A w x reads le_rfl,total A le_rfl,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_pos (A.positive _)]
  exact mul_le_mul_of_nonneg_left (bound _) (A.positive _).le

structure Calibration (A : Trace I E) (L : ℝ) : Prop where
  interpolate : ∀ x : I → ℝ, ∀ K, 0≤K → (∀ i, |x i|≤K) →
    ∃ w:E, Reads A w x ∧ ⟪w,A.axis⟫=0 ∧ ‖w‖≤L*K

variable [DecidableEq J]
lemma interpolation (A : Trace I E) (B : Trace J F) {ell G LA LB : ℝ} (room : Room A B ell G)
    (ca : Calibration A LA) (cb : Calibration B LB)
    (cheap : ∀ j, progress A A.length≤B.dose j)
    (bounded : ∀ j, mass A.axis (A.pos A.length) (B.dose j) (pitch B ell j)≤2*B.dose j) :
    Calibration (compose A B room) (LA+3*LB) := by
  constructor
  intro x K k0 bound
  obtain ⟨w,reads,orth,norm⟩:=ca.interpolate (fun i=>x (.inl i)) K k0 (fun i=>bound _)
  let target (j:J) := (mass A.axis (A.pos A.length) (B.dose j) (pitch B ell j)*x (.inr j)+
    ⟪w,A.pos A.length⟫)/B.dose j
  have small (j:J) : |target j|≤3*K:=by
    dsimp only [target]
    rw [abs_div,abs_of_pos (B.positive j),div_le_iff₀ (B.positive j)]
    apply (abs_add_le ..).trans
    have mp:=room.positive j (pitch B ell j) (pitch_mem B ell j)
    rw [abs_mul,abs_of_pos mp]
    have old:=path_bound A w _ reads (fun i=>bound (.inl i))
    nlinarith only [old,mul_le_mul (bounded j) (bound (.inr j)) (abs_nonneg _) (by linarith only [B.positive j]),mul_le_mul_of_nonneg_right (cheap j) k0]
  obtain ⟨v,breads,borth,bnorm⟩:=cb.interpolate target (3*K) (by positivity) small
  refine ⟨combine w v,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact (dot w (A.row i) v (0:F)).trans (by rw [inner_zero_right,add_zero];exact reads i)
    | inr j =>
      change ⟪combine w v,macroRow _ _ _ _ _⟫=_
      rw [macroRow,real_inner_smul_right,dot,inner_sub_right,real_inner_smul_right,orth,
        real_inner_smul_right,breads]
      dsimp only [target]
      have mp:mass A.axis (A.pos A.length) (B.dose j) (pitch B ell j)≠0:=(room.positive j (pitch B ell j) (pitch_mem B ell j)).ne'
      field_simp [mp,(B.positive j).ne']
      ring
  · change ⟪combine _ _,combine _ _⟫=0
    rw [dot,orth,borth,add_zero]
  · change ‖combine w v‖≤_
    have tr:=norm_add_le (combine w (0:F)) (combine (0:E) v)
    have eq:combine w (0:F)+combine (0:E) v=combine w v:=by apply WithLp.ofLp_injective 2;simp [combine]
    rw [eq] at tr
    have small1:‖combine w (0:F)‖=‖w‖:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,dot,inner_zero_right,add_zero]
    have small2:‖combine (0:E) v‖=‖v‖:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,dot,inner_zero_right,zero_add]
    rw [small1,small2] at tr
    linarith only [tr,norm,bnorm]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
