import LongTails.Proofs.AdviceEnvelope
import LongTails.Proofs.AdviceCoins
import LongTails.Proofs.SmoothConvexFiniteHiding

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

open scoped Classical
open Set

variable {N d : ℕ} [NeZero N]
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def plane (u : ℝ) (π : Fin N ↪ Fin d) (i : Fin N) (x : Vec d) :=
  (16 * N * u - 8 * i.val * u - x (π i)) / 2

def roof (R u : ℝ) (π : Fin N ↪ Fin d) (r : ℕ) (x : Vec d) :=
  max (max 0 (‖x‖ - R)) (Finset.univ.sup' Finset.univ_nonempty fun i : Fin N =>
    if i.val < r then plane u π i x else 0)

def hard (R u : ℝ) (π : Fin N ↪ Fin d) (r : ℕ) (x : Vec d) :=
  u * roof R u π r x

variable (R u : ℝ) (π : Fin N ↪ Fin d) (r : ℕ) (x : Vec d)

lemma roof_nonneg : 0 ≤ roof R u π r x :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma wall_le : ‖x‖ - R ≤ roof R u π r x :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma plane_le (i : Fin N) (hi : i.val < r) : plane u π i x ≤ roof R u π r x := by
  apply le_trans _ (le_max_right _ _)
  have he := Finset.le_sup' (s := Finset.univ)
    (fun j : Fin N => if j.val < r then plane u π j x else 0) (Finset.mem_univ i)
  simpa only [hi, ↓reduceIte] using he

lemma roof_le {a : ℝ} (ha : 0 ≤ a) (hw : ‖x‖ - R ≤ a)
    (hp : ∀ i : Fin N, i.val < r → plane u π i x ≤ a) : roof R u π r x ≤ a := by
  apply max_le (max_le ha hw)
  apply Finset.sup'_le
  intro i _
  split
  · exact hp i ‹_›
  · exact ha

lemma coord (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma hard_model (hu : 0 < u) : Model (hard R u π r) u := by
  refine ⟨hu, ⟨convex_univ, ?_⟩, ?_⟩
  · intro y _ z _ a b ha hb he
    change u * roof R u π r (a • y + b • z) ≤
      a * (u * roof R u π r y) + b * (u * roof R u π r z)
    rw [mul_left_comm a u, mul_left_comm b u, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hu.le
    refine roof_le _ _ _ _ _ (add_nonneg
      (mul_nonneg ha (roof_nonneg _ _ _ _ _)) (mul_nonneg hb (roof_nonneg _ _ _ _ _))) ?_ ?_
    · have h := norm_add_le (a • y) (b • z)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
      linarith only [h, mul_le_mul_of_nonneg_left (wall_le R u π r y) ha,
        mul_le_mul_of_nonneg_left (wall_le R u π r z) hb, congrArg (fun w => w * R) he]
    · intro i hi
      apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (plane_le R u π r y i hi) ha)
        (mul_le_mul_of_nonneg_left (plane_le R u π r z i hi) hb))
      simp only [plane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show b = 1 - a by linarith]
      exact le_of_eq (by ring)
  · intro y z
    unfold hard
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr ?_) hu.le
    refine roof_le _ _ _ _ _ (add_nonneg (roof_nonneg _ _ _ _ _) (norm_nonneg _)) ?_ ?_
    · linarith [wall_le R u π r z, norm_sub_norm_le y z]
    · intro i hi
      have hh := (abs_le.mp (coord (y-z) (π i))).1
      rw [PiLp.sub_apply] at hh
      have hp := plane_le R u π r z i hi
      unfold plane at hp ⊢
      linarith [norm_nonneg (y-z)]

lemma roof_prefix (ρ : Fin N ↪ Fin d) (he : ∀ i : Fin N, i.val < r → π i = ρ i) :
    hard R u π r = hard R u ρ r := by
  funext y
  have hh : (fun i : Fin N => if i.val < r then plane u π i y else 0) =
      fun i : Fin N => if i.val < r then plane u ρ i y else 0 := by
    funext i
    split
    · simp only [plane, he _ ‹_›]
    · rfl
  unfold hard roof
  rw [hh]

lemma roof_out (hu : 0 < u) (ha : 16 * (N : ℝ) * u ≤ R)
    (hx : 3*R ≤ ‖x‖) : roof R u π r x = ‖x‖ - R := by
  refine le_antisymm (roof_le _ _ _ _ _ ?_ le_rfl ?_) (wall_le _ _ _ _ _)
  · linarith [show 0 ≤ 16 * (N : ℝ) * u by positivity]
  intro i _
  unfold plane
  linarith [(abs_le.mp (coord x (π i))).1, show 0 ≤ 8 * (i.val : ℝ) * u by positivity]

lemma roof_small (s : ℕ) (hs : s < r)
    (hsmall : ∀ i : Fin N, s ≤ i.val → |x (π i)| ≤ 3 * u) (hu : 0 < u) :
    roof R u π N x = roof R u π r x := by
  apply le_antisymm
  · refine roof_le _ _ _ _ _ (roof_nonneg _ _ _ _ _) (wall_le _ _ _ _ _) ?_
    intro i _
    by_cases hi : i.val < r
    · exact plane_le _ _ _ _ _ i hi
    let j : Fin N := ⟨s, by omega⟩
    have hij : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val by
      change s+1 ≤ i.val
      omega)
    apply le_trans _ (plane_le R u π r x j hs)
    unfold plane
    linarith [(abs_le.mp (hsmall i (by omega))).1,
      (abs_le.mp (hsmall j le_rfl)).2, mul_le_mul_of_nonneg_right hij hu.le]
  · exact roof_le _ _ _ _ _ (roof_nonneg _ _ _ _ _) (wall_le _ _ _ _ _)
      (fun i _ => plane_le _ _ _ _ _ i i.isLt)

lemma field_prefix (s : ℕ) (hs : s < r) (hu : 0 < u) (ha : 16 * (N : ℝ) * u ≤ R)
    (hsmall : ‖x‖ ≤ 4 * R → ∀ i : Fin N, s ≤ i.val → |x (π i)| ≤ u) :
    field (hard R u π N) x = field (hard R u π r) x := by
  apply field_local (hard_model R u π N hu) (hard_model R u π r hu)
  intro y hy
  unfold hard
  by_cases hx : ‖x‖ ≤ 4 * R
  · refine congrArg (u * ·) (roof_small R u π r y s hs ?_ hu)
    intro i hi
    have hh := abs_le.mp (coord (x-y) (π i))
    rw [PiLp.sub_apply] at hh
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (hsmall hx i hi)])
  · have hn : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    have hR : 3*R ≤ ‖y‖ := by nlinarith [norm_sub_norm_le x y]
    rw [roof_out R u π N y hu ha hR, roof_out R u π r y hu ha hR]

def target (u : ℝ) (π : Fin N ↪ Fin d) : Vec d :=
  WithLp.toLp 2 fun i => if i ∈ Finset.univ.map π then 16 * (N : ℝ) * u else 0

omit [NeZero N] in
lemma target_norm : ‖target u π‖ ^ 2 = N * (16 * (N : ℝ) * u) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i : Fin d, (if i ∈ Finset.univ.map π then 16 * (N : ℝ) * u else 0) ^ 2) = _
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [Finset.sum_ite_mem]
  simp

lemma hard_nonneg (hu : 0 < u) : 0 ≤ hard R u π r x :=
  mul_nonneg hu.le (roof_nonneg _ _ _ _ _)

lemma attained (hu : 0 < u) (ht : ‖target u π‖ ≤ R) :
    hard R u π N (target u π) = 0 := by
  unfold hard
  apply mul_eq_zero.mpr
  right
  refine le_antisymm (roof_le _ _ _ _ _ le_rfl (sub_nonpos.mpr ht) ?_) (roof_nonneg _ _ _ _ _)
  intro i _
  have hx : target u π (π i) = 16 * N * u := by
    change (if π i ∈ Finset.univ.map π then 16 * (N : ℝ) * u else 0) = _
    rw [ite_eq_left (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)]
  unfold plane
  rw [hx]
  linarith [show 0 ≤ 8 * (i.val : ℝ) * u by positivity]

lemma hard_gap (hu : 0 < u) (ha : 16 * (N : ℝ) * u ≤ R)
    (hi : r < N) (hs : ‖x‖ ≤ 4 * R → ∀ i : Fin N, r ≤ i.val → |x (π i)| ≤ u) :
    (N : ℝ) * u^2 ≤ smooth (hard R u π N) x := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hlo : 2 * (N : ℝ) * u ≤ roof R u π N x := by
    by_cases hx : ‖x‖ ≤ 4*R
    · let i : Fin N := ⟨r,hi⟩
      apply le_trans _ (plane_le _ _ _ _ _ i hi)
      have hr : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
      unfold plane
      linarith [(abs_le.mp (hs hx i le_rfl)).2, mul_le_mul_of_nonneg_right hr hu.le,
        mul_le_mul_of_nonneg_right hn hu.le]
    · linarith [wall_le R u π N x, mul_le_mul_of_nonneg_right hn hu.le]
  apply le_trans _ (smooth_gap (hard_model R u π N hu) x)
  unfold hard
  linarith only [mul_le_mul_of_nonneg_left hlo hu.le, mul_le_mul_of_nonneg_right hn (sq_nonneg u),
    sq_nonneg u]

end

end LongTails.Proofs.ScheduleAdvice
