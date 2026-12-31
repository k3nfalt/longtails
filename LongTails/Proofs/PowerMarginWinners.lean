import LongTails.Proofs.PowerMarginCentered
import LongTails.Proofs.PowerMarginTube
import LongTails.Proofs.PowerMarginPrivate

namespace LongTails.Proofs.PowerMarginWinners

open Finset Real PowerMarginRectangle PowerMarginFacets PowerMarginCentered
open PowerMarginLink PowerMarginExecution PowerMarginMasked PowerMarginPrediction
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Setups.PowerMarginConvex
open scoped RealInnerProductSpace

variable {k d : ℕ} [NeZero k] {p : Params} {a : ℝ}

noncomputable def leader (x : Frame k d) (z : Ball d) :=
  (minimizing x.1 z.val).choose

noncomputable def count (x : Frame k d) (i : Fin k) (z : Ball d × Ball d) : ℝ :=
  (if i = leader x z.1 then 1 else 0) + (if i = leader x z.2 then 1 else 0)

lemma total (x : Frame k d) (z : Ball d × Ball d) : ∑ i, count x i z = 2 := by
  simp [count,sum_add_distrib]; norm_num

lemma dichotomy (x : Frame k d) (i : Fin k) (z : Ball d × Ball d) :
    count x i z = 0 ∨ 1 ≤ count x i z := by unfold count; split_ifs <;> norm_num

lemma variation (x : Frame k d) (i : Fin k) (z : Ball d)
    (θ φ : Fin d → Bool) {s : ℝ} (hs : 0 ≤ s)
    (he : leader (rotate i φ x) z = i →
      ⟪vec (rotate i θ x).1 i,z.val⟫-⟪vec (rotate i φ x).1 i,z.val⟫ ≤ s) :
    level (rotate i θ x) z.val - level (rotate i φ x) z.val ≤ s := by
  rw [level,level,invariant,invariant,add_sub_add_right_eq_sub]
  let j := leader (rotate i φ x) z
  have hj : height (rotate i φ x).1 z.val = ⟪vec (rotate i φ x).1 j,z.val⟫ :=
    (minimizing _ _).choose_spec
  rw [hj]
  apply (sub_le_sub (low _ _ j) le_rfl).trans
  by_cases ht : j = i
  · rw [ht]; exact he ht
  rw [fixed x i j ht, fixed x i j ht,sub_self]
  exact hs

variable (H : Range p a)

noncomputable def bit (x : Frame k p.d) (z : Ball p.d × Ball p.d) : ℝ :=
  chance H.transfer (goal a x) z

lemma gap_max (ha : 0 ≤ a) (x : Frame k p.d) (z : Ball p.d × Ball p.d) :
    |goal a x z.1.val-goal a x z.2.val| ≤ 6*a := by
  rw [goal,goal,← mul_sub,abs_mul,abs_neg,abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (level_bound (NeZero.pos _) x z.1) (level_bound (NeZero.pos _) x z.2))) ha]

lemma bounded (ha : 0 ≤ a) (x : Frame k p.d) (z : Ball p.d × Ball p.d) :
    bit H x z ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have hk := H.valid.2.2.1
  have ht := gap_max ha x z
  have hh := (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) ht H.valid.2.1.1.le)
    hk.le).trans H.signal
  have hl := mul_nonneg hk.le (rpow_nonneg (abs_nonneg (goal a x z.1.val-goal a x z.2.val)) p.β)
  unfold bit chance power
  simp only
  rw [ite_eq_left (ht.trans H.window)]
  split <;> constructor <;> linarith only [hl,hh]

noncomputable def err (x : Frame k p.d) (i : Fin k) (m : Point p.d)
    (z : Ball p.d × Ball p.d) (θ : Fin p.d → Bool) (b : Bool) :=
  |⟪vec (rotate i θ x).1 i - m,(side z b).val⟫|

lemma same (x : Frame k p.d) (i : Fin k) (z : Ball p.d × Ball p.d)
    (θ φ : Fin p.d → Bool) (hθ : count (rotate i θ x) i z = 0)
    (hφ : count (rotate i φ x) i z = 0) :
    bit H (rotate i θ x) z = bit H (rotate i φ x) z := by
  have h (θ) (ht : count (rotate i θ x) i z = 0) (b : Bool) :
      leader (rotate i θ x) (side z b) ≠ i := by
    intro h
    unfold count at ht
    cases b <;> simp only [side,ite_true,Bool.false_eq_true,ite_false] at h <;>
      rw [ite_eq_left h.symm] at ht <;> split at ht <;> norm_num at ht
  have he (b) : level (rotate i θ x) (side z b).val = level (rotate i φ x) (side z b).val :=
    sub_eq_zero.mp (le_antisymm (variation x i _ θ φ le_rfl (fun e => False.elim (h φ hφ b e)))
      (neg_nonpos.mp (by rw [neg_sub]; exact variation x i _ φ θ le_rfl (fun e => False.elim (h θ hθ b e)))))
  have h₁ := he true
  have h₂ := he false
  simp [side] at h₁ h₂
  simp only [bit,chance,goal,h₁,h₂]

lemma spread (ha : 0 < a) (hβ : p.β ≤ 1) (x : Frame k p.d) (i : Fin k)
    (m : Point p.d) (z : Ball p.d × Ball p.d) {η : ℝ} (hη : 0 < η)
    (θ φ : Fin p.d → Bool) (t : ℝ) (ht : 1 ≤ t)
    (hθ : ∀ b, err x i m z θ b ≤ t*η) (hφ : ∀ b, err x i m z φ b ≤ t*η) :
    |bit H (rotate i θ x) z - bit H (rotate i φ x) z| ≤ p.κ*(4*a*η)^p.β*t := by
  have hp : 0 < t := by linarith
  have he (θ φ) (hθ : ∀ b, err x i m z θ b ≤ t*η)
      (hφ : ∀ b, err x i m z φ b ≤ t*η) (b) :
      level (rotate i θ x) (side z b).val - level (rotate i φ x) (side z b).val ≤ 2*(t*η) := by
    apply variation x i _ θ φ (by positivity)
    intro _
    have h₁ := abs_le.mp (hθ b)
    have h₂ := abs_le.mp (hφ b)
    simp only [inner_sub_left] at h₁ h₂
    linarith
  have hg : |(goal a (rotate i θ x) z.1.val-goal a (rotate i θ x) z.2.val) -
      (goal a (rotate i φ x) z.1.val-goal a (rotate i φ x) z.2.val)| ≤ 4*a*η*t := by
    rw [goal,goal,goal,goal]
    apply abs_le.mpr
    have h (u v) (h' : ∀ b, level (rotate i u x) (side z b).val -
        level (rotate i v x) (side z b).val ≤ 2*(t*η)) (b : Bool) :=
      mul_le_mul_of_nonneg_left (h' b) ha.le
    constructor <;> linarith! only [h θ φ (he θ φ hθ hφ) true,h θ φ (he θ φ hθ hφ) false,
      h φ θ (he φ θ hφ hθ) true,h φ θ (he φ θ hφ hθ) false]
  have hh := power_continuity H.valid ((gap_max ha.le _ _).trans H.window)
    ((gap_max ha.le _ _).trans H.window) hg
  rw [min_eq_left hβ,mul_rpow (by positivity) hp.le] at hh
  have hk := H.valid.2.2.1
  unfold bit chance
  simp only
  rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht' := rpow_le_rpow_of_exponent_le ht hβ
  rw [rpow_one] at ht'
  linarith only [hh,mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ p.κ*(4*a*η)^p.β)]


lemma represent {Θ : Type} [Fintype Θ] [Nonempty Θ]
    (E : Θ → Bool → ℝ) (L : Θ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ φ, ∀ θ, (∀ b, E θ b ≤ η) ∧ (∀ b, E φ b ≤ η) ∧
        (L θ = 0 → L φ = 0) ∨
      ∃ b t, 1 ≤ t ∧ (∀ l, E θ l ≤ t*η) ∧ (∀ l, E φ l ≤ t*η) ∧ t*η ≤ E θ b := by
  let F := fun θ => max (E θ true) (E θ false)
  have hb (θ b) : E θ b ≤ F θ := by cases b; exact le_max_right _ _; exact le_max_left _ _
  have ht (θ) : ∃ b, F θ = E θ b := by
    unfold F
    rcases le_total (E θ true) (E θ false) with h|h
    · exact ⟨false,max_eq_right h⟩
    · exact ⟨true,max_eq_left h⟩
  have hh : ∃ φ, (∀ θ, F φ ≤ max η (F θ)) ∧ (∀ θ, F θ ≤ η → L θ = 0 → L φ = 0) := by
    by_cases h : ∃ θ, F θ ≤ η ∧ L θ = 0
    · obtain ⟨φ,h₁,h₂⟩ := h
      exact ⟨φ,fun _ => h₁.trans (le_max_left _ _),fun _ _ _ => h₂⟩
    obtain ⟨φ,_,hφ⟩ := exists_min_image univ F univ_nonempty
    exact ⟨φ,fun θ => (hφ θ (mem_univ _)).trans (le_max_right _ _),
      fun θ h₁ h₂ => False.elim (h ⟨θ,h₁,h₂⟩)⟩
  obtain ⟨φ,hφ,hf⟩ := hh
  refine ⟨φ,fun θ => ?_⟩
  rcases le_total (F θ) η with h|h
  · exact .inl ⟨fun b => (hb θ b).trans h,fun b =>
      (hb φ b).trans ((hφ θ).trans_eq (max_eq_left h)),hf θ h⟩
  obtain ⟨b,hb'⟩ := ht θ
  right
  refine ⟨b,F θ/η,(one_le_div hη).mpr h,?_⟩
  rw [div_mul_cancel₀ _ hη.ne']
  exact ⟨hb θ,fun l => (hb φ l).trans ((hφ θ).trans_eq (max_eq_right h)),hb'.le⟩

noncomputable def reserve (x : Frame k d) (i : Fin k) (m : Point d) :=
  (d:ℝ)/256*‖vec x.1 i-m‖^2

noncomputable def move (z : Ball p.d × Ball p.d) (m : Point p.d) (η : ℝ)
    (j : Bool × Bool) := m + (if j.2 then η else -η) • (side z j.1).val

lemma correction (x : Frame k p.d) (i : Fin k) (m : Point p.d)
    (z : Ball p.d × Ball p.d) (θ : Fin p.d → Bool) (b : Bool)
    {η t : ℝ} (hη : 0 < η) (ht : 1 ≤ t) (he : t*η ≤ err x i m z θ b)
    (hl : 256*(8+log k) ≤ p.d*η^2) :
    ∃ j, 8*t+log k ≤ reserve (rotate i θ x) i m -
      reserve (rotate i θ x) i (move z m η j) := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  let u := vec (rotate i θ x).1 i-m
  let v := (side z b).val
  obtain ⟨l,hs⟩ : ∃ l : Bool, (if l then η else -η)*⟪u,v⟫ ≥ t*η^2 := by
    change t*η ≤ |⟪u,v⟫| at he
    rcases le_total 0 ⟪u,v⟫ with h|h
    · rw [abs_of_nonneg h] at he
      exact ⟨true,by simp only [ite_true]; nlinarith⟩
    rw [abs_of_nonpos h] at he
    exact ⟨false,by simp only [Bool.false_eq_true,ite_false]; nlinarith⟩
  let r := if l then η else -η
  have hn : ‖r • v‖ ≤ η := by
    rw [norm_smul,Real.norm_eq_abs,show |r| = η by cases l <;> simp [r,abs_of_pos hη],
      mul_le_iff_le_one_right hη]
    exact mem_closedBall_zero_iff.mp (side z b).property
  have hd : t*η^2 ≤ ‖u‖^2 - ‖u-r • v‖^2 := by
    rw [norm_sub_sq_real u (r • v),real_inner_smul_right]
    change t*η^2 ≤ r*⟪u,v⟫ at hs
    nlinarith only [hs,pow_le_pow_left₀ (norm_nonneg _) hn 2,
      mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg η)]
  refine ⟨(b,l),?_⟩
  rw [reserve,reserve,move,← sub_sub]
  change 8*t+log k ≤ (p.d:ℝ)/256*‖u‖^2 - (p.d:ℝ)/256*‖u-r • v‖^2
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.d),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ t by linarith),
    mul_nonneg (sub_nonneg.mpr ht) (log_nonneg hk)]

lemma offers (ha : 0 < a) (hβ : p.β ≤ 1) (x : Frame k p.d) (i : Fin k)
    (m : Point p.d) (z : Ball p.d × Ball p.d) {η : ℝ} (hη : 0 < η)
    (hl : 256*(8+log k) ≤ p.d*η^2) :
    let δ := p.κ*(4*a*η)^p.β
    ∃ q ∈ Set.Icc (1/4:ℝ) (3/4), ∃ u : Bool × Bool → Point p.d, ∀ θ,
      8*(bit H (rotate i θ x) z-q)^2 ≤ 8*δ^2*count (rotate i θ x) i z ∨
      ∃ j, 8*(bit H (rotate i θ x) z-q)^2 ≤ δ^2/k*exp
        (reserve (rotate i θ x) i m - reserve (rotate i θ x) i (u j)) := by
  intro δ
  obtain ⟨φ,hφ⟩ := represent (err x i m z) (fun θ => count (rotate i θ x) i z) hη
  refine ⟨_,bounded H ha.le (rotate i φ x) z,move z m η,fun θ => ?_⟩
  rcases hφ θ with ⟨ht,hu,hf⟩ | ⟨b,t,ht,h₁,h₂,he⟩
  · left
    rcases dichotomy (rotate i θ x) i z with h|h
    · rw [same H x i z θ φ h (hf h),sub_self,h]; norm_num
    have hh := spread H ha hβ x i m z hη θ φ 1 le_rfl (by simpa only [one_mul] using ht) (by simpa only [one_mul] using hu)
    rw [mul_one] at hh
    have hv := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hv
    exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 8)).trans
      (le_mul_of_one_le_right (by positivity) h)
  obtain ⟨j,hj⟩ := correction x i m z θ b hη ht he hl
  refine .inr ⟨j,?_⟩
  have hk := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos k)
  have hv := pay ht (spread H ha hβ x i m z hη θ φ t ht h₁ h₂) (le_sub_iff_add_le.mpr hj)
  rw [exp_sub,exp_log hk,← mul_div_assoc,mul_div_right_comm] at hv
  exact hv

end LongTails.Proofs.PowerMarginWinners
