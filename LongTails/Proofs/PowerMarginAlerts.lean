import LongTails.Proofs.PowerMarginPartition

namespace LongTails.Proofs.PowerMarginAlerts

open Finset Real PowerMarginRectangle PowerMarginPartition DuelingBinaryTesting
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open scoped RealInnerProductSpace

variable {k d : ℕ}

abbrev Alert (k : ℕ) := WithTop (Fin k ×ₗ Bool ×ₗ Bool)

instance : Fintype (Alert k) := inferInstanceAs (Fintype (Option (Fin k ×ₗ Bool ×ₗ Bool)))

lemma card_alert : Fintype.card (Alert k) = k*4+1 := by
  change Fintype.card (Option (Fin k ×ₗ Bool ×ₗ Bool)) = _
  simp

variable (z : Bool → Ball d) (m : Fin k → Point d) (η : ℝ)

noncomputable def probe (b : Bool ×ₗ Bool) := if (ofLex b).2 then
    (z (ofLex b).1).val else -(z (ofLex b).1).val

def warn (x : Profile k d) : Alert k → Prop :=
  WithTop.recTopCoe True fun j =>
    η ≤ ⟪vec x (ofLex j).1 - m (ofLex j).1,probe z (ofLex j).2⟫

noncomputable def alert : Profile k d → Alert k :=
  first (warn z m η) (fun _ => ⟨⊤,trivial⟩)

lemma alert_stable : Stable (alert z m η) := by
  apply stable_first
  intro x y i j
  induction j using WithTop.recTopCoe with
  | top => exact .inl rfl
  | coe j =>
    by_cases h : (ofLex j).1 = i
    · right; simp [warn,vec,h]
    · left; simp [warn,vec,h]

lemma quiet {x : Profile k d} (h : alert z m η x = ⊤) (i : Fin k) (l : Bool) :
    |⟪vec x i,(z l).val⟫-⟪m i,(z l).val⟫| ≤ η := by
  have he (b : Bool) : ¬warn z m η x (↑(toLex (i,toLex (l,b)) : Fin k ×ₗ Bool ×ₗ Bool)) := by
    intro he
    have hu : alert z m η x ≤ ↑(toLex (i,toLex (l,b)) : Fin k ×ₗ Bool ×ₗ Bool) :=
      early (warn z m η) (fun _ => ⟨⊤,trivial⟩) x he
    rw [h] at hu
    exact (not_le.mpr (WithTop.coe_lt_top _)) hu
  have ht := he true
  have hf := he false
  simp [warn,probe,inner_sub_left] at ht hf
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma alert_step {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
    {R : Finset (Profile k d)} (hr : Box R)
    {u v : Profile k d → ℝ} {b : ℝ}
    (hu : ∀ m, Limit m b u) (hv : ∀ m, Limit m b v)
    (p : Profile k d → ℝ) (hp : ∀ x, p x ∈ Set.Icc 0 1)
    {B : ℝ} (hb : ∀ x, |u x-v x| ≤ B)
    {e δ t : ℝ} (he : 0 ≤ e) (hδ : 0 ≤ δ) (ht : 0 < t) (hη : 0 ≤ η)
    (hcost : 8*log (Fintype.card J) - 4*log t ≤ d*η^2)
    (hd : ∀ x, alert z m η x = ⊤ → ∀ y, alert z m η y = ⊤ → |p x-p y| ≤ δ)
    (a : Profile k d → J) (ha : Stable a)
    (hs : ∀ x y, a x = a y → |p x-p y| ≤ e) :
    ∑ x ∈ R, (mix (p x) (u x) (v x) - rent m x) ≤
      R.card * (4*charge R+(b+8*δ*log (Fintype.card J)+e*B)+4*(↑(k*4:ℕ)*t)) := by
  let w := fun j : Alert k => if j = ⊤ then (1:ℝ) else t
  have hw (j) : 0 < w j := by simp only [w]; split <;> positivity
  have hwt : ∑ j,w j ≤ 1+↑(k*4:ℕ)*t := by
    rw [← add_sum_erase _ _ (mem_univ ⊤)]
    have hs : ∑ j ∈ univ.erase (⊤ : Alert k), w j =
        ∑ _j ∈ univ.erase (⊤ : Alert k), t := by
      exact sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    rw [hs,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,card_alert]
    simp [w]
  apply combine m _ (alert z m η) w hw hwt
  intro j
  let C := cell R (alert z m η) j
  have hc : Box C := stable_cell (alert_stable z m η) hr j
  have hq := fun m' {δ : ℝ} => mix_limit (δ := δ) (J := J) (hu m') (hv m') hc p hp B hb he
  have hh (j') : Box (cell C a j') := stable_cell ha hc j'
  have hs' (j') : ∀ x ∈ cell C a j', ∀ y ∈ cell C a j', |p x-p y| ≤ e := fun x hx y hy =>
    hs x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  by_cases hj : j = ⊤
  · have hh' (x) (hx : x ∈ C) := (mem_filter.mp hx).2.trans hj
    have hv' := hq m hδ (fun x hx y hy => hd x (hh' x hx) y (hh' y hy)) a hh hs'
    simp only [w,ite_eq_left hj,log_one,add_zero]
    exact hv'.trans_eq (by unfold C; ring)
  obtain ⟨j',hjj⟩ := WithTop.ne_top_iff_exists.mp hj
  let i := (ofLex j').1
  let r := probe z (ofLex j').2
  let m' := Function.update m i (m i + η • r)
  have hr' : ‖r‖ ≤ 1 := by
    have hs := mem_closedBall_zero_iff.mp (z (ofLex (ofLex j').2).1).property
    unfold r probe
    split <;> simpa using hs
  have hcorr (x) (hx : x ∈ C) : rent m' x + d*η^2 ≤ rent m x := by
    have hx' : alert z m η x = j := (mem_filter.mp hx).2
    have hh' : warn z m η x (alert z m η x) :=
      hit (warn z m η) (fun _ => ⟨⊤,trivial⟩) x
    rw [hx',← hjj] at hh'
    exact correct i r hr' hη hh'
  have hv' := hq m' (show (0:ℝ) ≤ 1 by norm_num)
    (fun x _ y _ => abs_le.mpr (by constructor <;> linarith [(hp x).1,(hp x).2,(hp y).1,(hp y).2])) a hh hs'
  simp only [w,ite_eq_right hj]
  have hi : 0 ≤ log (Fintype.card J) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hcc := sum_le_sum hcorr
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hcc
  rw [sum_sub_distrib] at hv' ⊢
  change ∑ x ∈ C, mix (p x) (u x) (v x) - ∑ x ∈ C,rent m x ≤
    C.card*(4*(charge C+log t)+(b+8*δ*log (Fintype.card J)+e*B))
  linarith only [hcc,hv',mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg C.card),
    mul_nonneg (Nat.cast_nonneg C.card) (mul_nonneg hδ hi)]

end LongTails.Proofs.PowerMarginAlerts
