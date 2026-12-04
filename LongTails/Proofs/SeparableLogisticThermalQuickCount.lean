import LongTails.Proofs.SeparableLogisticThermalQuick
import LongTails.Proofs.SeparableLogisticThermalPure

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalQuickCount

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticThermalRegion SeparableLogisticThermalPure

lemma count {δ C D r μ U : ℝ} (dp : 0<δ) (du : δ≤2) (cp : 0≤C) (rp : 1≤r) (mp : 0<μ)
    (A : ℕ→ℝ) (k H : ℕ) (early : ∀ j≤k,A j≤D → δ*j≤C)
    (grow : ∀ j<k,r*(A j-D+μ)≤A (j+1)-D+μ) (cap : A k-D≤U)
    (lim : 1+U/μ<r^H) : δ*k≤C+2+2*H := by
  classical
  by_cases hit : ∃ j,j≤k ∧ D≤A j
  · let u := Nat.find hit
    obtain ⟨uk,yes⟩ := Nat.find_spec hit
    change u≤k at uk
    change D≤A u at yes
    have start : δ*u≤C+δ := by
      cases e : u with
      | zero => simp only [Nat.cast_zero,mul_zero];linarith only [cp,dp]
      | succ n =>
        have no : A n≤D := by
          by_contra! hi
          exact Nat.find_min hit (show n<u by omega) ⟨by omega,hi.le⟩
        rw [Nat.cast_succ]
        linarith only [early n (by omega) no]
    have steps := SeparableLogisticThermalQuick.growth rp mp (fun j => A (u+j)-D) (k-u)
      (by simpa only [Nat.add_zero,sub_nonneg] using yes)
      (by simpa only [Nat.add_sub_of_le uk] using cap)
      (by intro j hj;simpa only [←Nat.add_assoc] using grow (u+j) (by omega))
    have few : k-u<H := by by_contra! ge;exact (not_lt_of_ge (pow_le_pow_right₀ rp ge)) (steps.trans_lt lim)
    have rest : ((k-u:ℕ):ℝ)≤H := Nat.cast_le.mpr few.le
    rw [Nat.cast_sub uk] at rest
    nlinarith only [start,mul_le_mul_of_nonneg_left rest dp.le,mul_le_mul_of_nonneg_right du (Nat.cast_nonneg H),du]
  · have no : A k≤D := by by_contra! hi;exact hit ⟨k,le_rfl,hi.le⟩
    linarith only [early k le_rfl no,Nat.cast_nonneg H (α:=ℝ)]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B m α : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma score_bound (z : Rows x g) (gp : 0≤g) (e : Fin 3≃ι) (B : ℝ) (t : ℕ) :
    pairScore z e B t≤2*total x B t := by
  have each (i : Fin 3) := (abs_le.mp (z.score_move gp B (Nat.zero_le t) (e i))).2
  simp only [Rows.score_zero,Rows.used_zero,sub_zero] at each
  dsimp only [pairScore]
  linarith only [each 0,each 1,z.used_le B t]

lemma nonnegative (S : Segment z e B m s T) (mu : m≤1) : 0≤shift z e B m := by
  have bp := S.positive.trans_le (z.len (e 1)).1
  have ap := bp.trans_le S.order
  have term (a : ℝ) (ord : z.l (e 1)≤a) : 0≤SeparableLogisticThermalCut.cutoff B m (z.l (e 1)) a := by
    have small := mul_le_mul_of_nonneg_left mu bp.le
    have lg : 1≤16*a/(z.l (e 1)*m) := by
      rw [le_div_iff₀ (mul_pos bp S.floor)]
      linarith only [small,ord,bp]
    exact div_nonneg (Real.log_nonneg lg) (mul_pos S.temperature (bp.trans_le ord)).le
  exact add_nonneg (term _ S.order) (term _ le_rfl)

end LongTails.Proofs.SeparableLogisticThermalQuickCount
