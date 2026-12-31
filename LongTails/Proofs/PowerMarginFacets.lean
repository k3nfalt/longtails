import LongTails.Proofs.PowerMarginPartition
import LongTails.Proofs.PowerMarginExecution

namespace LongTails.Proofs.PowerMarginFacets

open Finset Real PowerMarginRectangle PowerMarginPartition
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)
open scoped RealInnerProductSpace

variable {k d : ℕ} [NeZero k]

noncomputable def height (x : Profile k d) (z : Point d) :=
  univ.inf' univ_nonempty (fun i => ⟪vec x i,z⟫)

noncomputable def facet (a : ℝ) (x : Profile k d) (z : Point d) := -a*height x z

lemma minimizing (x : Profile k d) (z : Point d) :
    ∃ i, height x z = ⟪vec x i,z⟫ := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_inf' univ_nonempty (fun i => ⟪vec x i,z⟫)
  exact ⟨i,h⟩

lemma low (x : Profile k d) (z : Point d) (i : Fin k) :
    height x z ≤ ⟪vec x i,z⟫ := inf'_le _ (mem_univ i)

lemma convex {a : ℝ} (ha : 0 ≤ a) (x : Profile k d) :
    ConvexOn ℝ (Ball d) (facet a x) := by
  refine ⟨convex_closedBall _ _, ?_⟩
  intro u _ v _ b c hb hc _
  obtain ⟨i,hi⟩ := minimizing x (b • u + c • v)
  simp only [facet,hi,inner_add_right,real_inner_smul_right,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (low x u i) (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left (low x v i) (mul_nonneg ha hc)]

lemma lipschitz {a : ℝ} {G : NNReal} (hd : 0 < d) (ha : 0 ≤ a) (hg : a ≤ G)
    (x : Profile k d) : LipschitzOnWith G (facet a x) (Ball d) := by
  have h (z w : Point d) : height x z-height x w ≤ ‖z-w‖ := by
    obtain ⟨i,hi⟩ := minimizing x w
    have he := real_inner_le_norm (vec x i) (z-w)
    rw [inner_sub_right,vec,initialVector_norm hd,one_mul] at he
    rw [hi]
    exact (sub_le_sub (low x z i) le_rfl).trans he
  apply LipschitzOnWith.of_dist_le_mul
  intro z _ w _
  rw [Real.dist_eq,dist_eq_norm,facet,facet,← mul_sub,abs_mul,abs_neg,abs_of_nonneg ha]
  apply mul_le_mul hg _ (abs_nonneg _) (by positivity)
  exact abs_sub_le_iff.mpr ⟨h z w,by rw [norm_sub_rev]; exact h w z⟩

omit [NeZero k] in
lemma range (hd : 0 < d) (x : Profile k d) (i : Fin k) (z : Ball d) : |⟪vec x i,z.val⟫| ≤ 1 := by
  apply (abs_real_inner_le_norm _ _).trans
  rw [vec,initialVector_norm hd,one_mul]
  exact mem_closedBall_zero_iff.mp z.property

noncomputable def bin (M : ℕ) (r : ℝ) : Fin (2*M+1) :=
  ⟨min ⌊(r+1)*M⌋₊ (2*M),Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma bin_spec (M : ℕ) (r : ℝ) (hr : |r| ≤ 1) :
    ((bin M r).val:ℝ) ≤ (r+1)*M ∧ (r+1)*M < (bin M r).val+1 := by
  have h := abs_le.mp hr
  have hs : (r+1)*M ≤ ((2*M:ℕ):ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
  simp only [bin,min_eq_left (Nat.floor_le_of_le hs)]
  exact ⟨Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _)),Nat.lt_floor_add_one _⟩

abbrev Token (k M : ℕ) := Fin (2*M+1) ×ₗ Fin k

omit [NeZero k] in
def matchBin (M : ℕ) (z : Ball d) (x : Profile k d) (t : Token k M) : Prop :=
  (ofLex t).1 = bin M ⟪vec x (ofLex t).2,z.val⟫

lemma possible (M : ℕ) (z : Ball d) (x : Profile k d) : ∃ t, matchBin M z x t :=
  ⟨toLex (bin M ⟪vec x 0,z.val⟫,0),rfl⟩

noncomputable def tag (M : ℕ) (z : Ball d) : Profile k d → Token k M :=
  first (matchBin M z) (possible M z)

lemma tag_stable (M : ℕ) (z : Ball d) : Stable (tag (k:=k) M z) := by
  apply stable_first
  intro x y i j
  by_cases h : (ofLex j).2 = i
  · right; simp [matchBin,vec,h]
  · left; simp [matchBin,vec,h]

lemma tag_height (hd : 0 < d) (M : ℕ) (z : Ball d) (x : Profile k d) :
    ((ofLex (tag M z x)).1.val:ℝ) ≤ (height x z.val+1)*M ∧
    (height x z.val+1)*M < ((ofLex (tag M z x)).1.val:ℝ)+1 := by
  let j := (ofLex (tag M z x)).2
  have hh : (ofLex (tag M z x)).1 = bin M ⟪vec x j,z.val⟫ := hit (matchBin M z) (possible M z) x
  constructor
  · obtain ⟨i,hi⟩ := minimizing x z.val
    have he : tag M z x ≤ toLex (bin M ⟪vec x i,z.val⟫,i) :=
      early (matchBin M z) (possible M z) x rfl
    have ht : (ofLex (tag M z x)).1 ≤ bin M ⟪vec x i,z.val⟫ := by
      exact Prod.Lex.monotone_fst _ _ he
    rw [hi]
    exact le_trans (Nat.cast_le.mpr ht) (bin_spec M _ (range hd x i z)).1
  · rw [hh]
    apply lt_of_le_of_lt _ (bin_spec M _ (range hd x j z)).2
    exact mul_le_mul_of_nonneg_right (add_le_add_left (low x _ j) _) (Nat.cast_nonneg _)

end LongTails.Proofs.PowerMarginFacets
