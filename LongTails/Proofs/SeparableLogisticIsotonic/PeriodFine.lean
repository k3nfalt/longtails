import LongTails.Proofs.SeparableLogisticIsotonic.PeriodOrder
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodBuild
noncomputable section
namespace LogisticRenewal.Motif.Ladder
open LogisticRenewal.Thermal
open scoped RealInnerProductSpace
lemma terminal_physical {p d:ℕ→ℝ} {n:ℕ} {c:ℝ} (X:FiniteBank p d 0 (n+1) c) (pos:∀i,0≤p i)
    (radius:∀i≤n,d i=1) (last:2*(∑i∈Finset.range n,p i)≤p n) :
    ∀j≤n+1,⟪X.pos j,X.pos (n+1)⟫≤⟪X.pos (n+1),X.pos (n+1)⟫:=by
  let :=X.ng;let :=X.ip
  have unit i (h:i≤n):‖X.r i‖=1:=by
    have top:=X.exact_radius i (Nat.lt_succ_of_le h);rw [real_inner_self_eq_norm_sq,Nat.zero_add,radius i h] at top
    nlinarith only [top,norm_nonneg (X.r i)]
  have bound i (hi:i≤n) : ‖X.pos i‖≤∑l∈Finset.range i,p l:=by
    induction i with
    | zero=>simp [X.origin]
    | succ i ih=>
      rw [X.evolves i (by omega),Nat.zero_add,Finset.sum_range_succ]
      apply (norm_add_le ..).trans;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos _),unit _ (by omega),mul_one]
      linarith only [ih (by omega)]
  have tr:‖p n • X.r n‖≤‖X.pos (n+1)‖+‖X.pos n‖:=by
    rw [X.evolves n (Nat.lt_succ_self n),Nat.zero_add]
    simpa using norm_sub_le (X.pos n+p n • X.r n) (X.pos n)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos _),unit n le_rfl,mul_one] at tr
  intro j h;by_cases e:j=n+1
  · rw [e]
  have le:j≤n:=by omega
  have part: (∑i∈Finset.range j,p i)≤∑i∈Finset.range n,p i:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le) (fun i _ _=>pos i)
  have small:‖X.pos j‖≤‖X.pos (n+1)‖:=by linarith only [bound j le,bound n le_rfl,last,tr,part]
  rw [real_inner_self_eq_norm_sq,pow_two];exact (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))

lemma axis_price {Q C:ℝ} (q:16≤Q) (C0:0≤C) (cq:C≤Q): (C+1)/(cut Q)^2≤C+4:=by
  have qp:0<Q:=by linarith
  have cp:0<cut Q:=by unfold cut;linarith only [one_div_le_one_div_of_le (by norm_num:0<(16:ℝ)) q]
  apply (div_le_iff₀ (sq_pos_of_pos cp)).mpr
  have hw:1/Q*Q=1:=one_div_mul_cancel qp.ne'
  have sm:=mul_le_mul_of_nonneg_right cq (one_div_nonneg.mpr qp.le)
  unfold cut;nlinarith only [hw,sm,mul_nonneg (show 0≤C+4 by linarith) (sq_nonneg (1/Q)),
     one_div_le_one_div_of_le (by norm_num:0<(16:ℝ)) q,C0]
end LogisticRenewal.Motif.Ladder
end
