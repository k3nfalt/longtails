import LongTails.Proofs.PowerMarginRectangle

namespace LongTails.Proofs.PowerMarginPartition

open Finset Real PowerMarginRectangle DuelingBinaryTesting
open LongTails.Setups.StronglyConvexDueling (Point)
open scoped RealInnerProductSpace

variable {k d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

def cell (R : Finset (Profile k d)) (a : Profile k d → J) (j : J) :=
  R.filter (fun x => a x = j)

lemma total (R : Finset (Profile k d)) (a : Profile k d → J) (g : Profile k d → ℝ) :
    ∑ j, ∑ x ∈ cell R a j, g x = ∑ x ∈ R, g x := by
  simp only [cell,sum_filter]
  rw [sum_comm]
  simp

lemma penalty (R : Finset (Profile k d)) (a : Profile k d → J) (w : J → ℝ)
    (hw : ∀ j, 0 < w j) :
    ∑ j, (cell R a j).card * (charge (cell R a j) + log (w j)) ≤
      R.card * (charge R + (∑ j,w j) - 1) := by
  rcases R.eq_empty_or_nonempty with h|h
  · simp [h,cell]
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr h)
  have h₁ (j : J) :
      (cell R a j).card * (charge (cell R a j) + log (w j)) ≤
        (cell R a j).card * (charge R - 1) + R.card * w j := by
    by_cases hz : (cell R a j).card = 0
    · simp only [hz,Nat.cast_zero,zero_mul,zero_add]
      exact mul_nonneg hp.le (hw j).le
    have ht : (0:ℝ) < (cell R a j).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hh := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp (hw j)) ht)
    rw [log_div (mul_pos hp (hw j)).ne' ht.ne',log_mul hp.ne' (hw j).ne'] at hh
    have hl := mul_le_mul_of_nonneg_right hh ht.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne'] at hl
    unfold charge
    linarith only [hl]
  have ht := total R a (fun _ => charge R - 1)
  simp only [sum_const,nsmul_eq_mul] at ht
  apply (sum_le_sum (fun j _ => h₁ j)).trans
  rw [sum_add_distrib,ht,← mul_sum]
  exact le_of_eq (by ring)

def Limit (m : Fin k → Point d) (b : ℝ) (u : Profile k d → ℝ) :=
  ∀ R : Finset (Profile k d), Box R →
    ∑ x ∈ R, (u x - rent m x) ≤ R.card*(4*charge R+b)

lemma mix_limit {m : Fin k → Point d} {b : ℝ} {u v : Profile k d → ℝ}
    (hu : Limit m b u) (hv : Limit m b v)
    {R : Finset (Profile k d)} (hr : Box R) (p : Profile k d → ℝ)
    (hp : ∀ x, p x ∈ Set.Icc 0 1)
    (B : ℝ) (hB : ∀ x, |u x-v x| ≤ B)
    {e δ : ℝ} (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hd : ∀ x ∈ R, ∀ y ∈ R, |p x-p y| ≤ δ)
    (a : Profile k d → J) (ha : ∀ j, Box (cell R a j))
    (hs : ∀ j, ∀ x ∈ cell R a j, ∀ y ∈ cell R a j, |p x-p y| ≤ e)
    [Nonempty J] :
    ∑ x ∈ R, (mix (p x) (u x) (v x) - rent m x) ≤
      R.card * (4*charge R+b+8*δ*log (Fintype.card J)+e*B) := by
  rcases R.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨x₀,hx₀,hl⟩ := exists_min_image R p h
  obtain ⟨x₁,hx₁,hh⟩ := exists_max_image R p h
  let L := p x₀
  let U := p x₁
  have h₀ : 0 ≤ L := (hp x₀).1
  have h₁ : U ≤ 1 := (hp x₁).2
  have hul : U-L ≤ δ := (abs_le.mp (hd x₁ hx₁ x₀ hx₀)).2
  have hm x (hx : x ∈ R) : L ≤ p x ∧ p x ≤ U := ⟨hl x hx, hh x hx⟩
  let g := fun x => mix (p x) (u x) (v x) - rent m x -
    L*(u x-rent m x) - (1-U)*(v x-rent m x)
  have hcell (j) :
      ∑ x ∈ cell R a j, g x ≤
        (cell R a j).card * ((U-L)*(4*charge (cell R a j)+b)+e*B) := by
    rcases (cell R a j).eq_empty_or_nonempty with heq|⟨y,hy⟩
    · simp [heq]
    have hi := hm y (mem_filter.mp hy).1
    apply le_trans (b := ∑ x ∈ cell R a j,
      ((p y-L)*(u x-rent m x)+(U-p y)*(v x-rent m x)+e*B))
    · apply sum_le_sum
      intro x hx
      have hh := mul_le_mul (hs j x hx y hy) (hB x) (abs_nonneg _) he
      rw [← abs_mul] at hh
      unfold g mix
      linarith only [(abs_le.mp hh).2]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (hu _ (ha j)) (sub_nonneg.mpr hi.1),
      mul_le_mul_of_nonneg_left (hv _ (ha j)) (sub_nonneg.mpr hi.2)]
  have hj := Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := J))
  have hh := penalty R a (fun _ => (Fintype.card J:ℝ)⁻¹) (fun _ => inv_pos.mpr hj)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hj.ne',log_inv,add_sub_cancel_right] at hh
  have hs₀ := total R a (fun _ => (U-L)*(b+4*log (Fintype.card J))+e*B)
  simp only [sum_const,nsmul_eq_mul] at hs₀
  have hsum := sum_le_sum (s := univ) (fun j _ => hcell j)
  rw [total] at hsum
  have huL : 0 ≤ U-L := sub_nonneg.mpr (hl x₁ hx₁ : L ≤ U)
  have hres : ∑ x ∈ R, g x ≤ R.card*((U-L)*(4*charge R+b+4*log (Fintype.card J))+e*B) := by
    apply hsum.trans
    apply le_trans (b := 4*(U-L)*(∑ j, (cell R a j).card *
      (charge (cell R a j) + -log (Fintype.card J))) +
      ∑ j, (cell R a j).card * ((U-L)*(b+4*log (Fintype.card J))+e*B))
    · rw [mul_sum,← sum_add_distrib]
      exact sum_le_sum fun j _ => le_of_eq (by ring)
    rw [hs₀]
    linarith only [mul_le_mul_of_nonneg_left hh huL]
  have hn' : 0 ≤ log (Fintype.card J) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have ht := mul_le_mul_of_nonneg_left (show U-L ≤ 2*δ by linarith)
    (mul_nonneg (Nat.cast_nonneg R.card) hn')
  unfold g at hres
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at hres
  linarith only [hres,ht,mul_le_mul_of_nonneg_left (hu _ hr) h₀,
    mul_le_mul_of_nonneg_left (hv _ hr) (sub_nonneg.mpr h₁)]

def Stable (a : Profile k d → J) :=
  ∀ x y : Profile k d, a x = a y → ∀ i, a (Function.update x i (y i)) = a x

omit [Fintype J] in
lemma stable_cell {a : Profile k d → J} (hs : Stable a)
    {R : Finset (Profile k d)} (hr : Box R) (j : J) : Box (cell R a j) := by
  intro x hx y hy i
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨hy,h'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hr _ hx _ hy i,(hs x y (h.trans h'.symm) i).trans h⟩

section
variable {A : Type} [Fintype A] [LinearOrder A]

noncomputable def first (f : Profile k d → A → Prop)
    (hf : ∀ x, ∃ j, f x j) (x : Profile k d) : A := by
  classical
  exact (univ.filter (f x)).min' (by obtain ⟨j,h⟩ := hf x; exact ⟨j,by simp [h]⟩)

lemma hit (f : Profile k d → A → Prop)
    (hf : ∀ x, ∃ j, f x j) (x : Profile k d) : f x (first f hf x) := by
  classical
  exact (mem_filter.mp (min'_mem _ _)).2

lemma early (f : Profile k d → A → Prop)
    (hf : ∀ x, ∃ j, f x j) (x : Profile k d) {j} (hj : f x j) : first f hf x ≤ j := by
  classical
  exact min'_le _ j (mem_filter.mpr ⟨mem_univ _,hj⟩)

lemma stable_first (f : Profile k d → A → Prop)
    (hf : ∀ x, ∃ j, f x j)
    (hl : ∀ (x y : Profile k d) i j,
      f (Function.update x i (y i)) j = f x j ∨ f (Function.update x i (y i)) j = f y j) :
    Stable (first f hf) := by
  intro x y h i
  apply le_antisymm
  · apply early
    rcases hl x y i (first f hf x) with e|e
    · rw [e]; exact hit _ _ _
    · rw [e,h]; exact hit _ _ _
  · have he := hit f hf (Function.update x i (y i))
    rcases hl x y i (first f hf (Function.update x i (y i))) with e|e
    · rw [e] at he; exact early _ _ _ he
    · rw [e] at he; rw [h]; exact early _ _ _ he
end

lemma combine {A : Type} [Fintype A] [DecidableEq A]
    {R : Finset (Profile k d)} (m : Fin k → Point d) (f : Profile k d → ℝ)
    (a : Profile k d → A) (w : A → ℝ)
    (hw : ∀ j, 0 < w j) {b s : ℝ} (hs : ∑ j,w j ≤ 1+s)
    (hc : ∀ j, ∑ x ∈ cell R a j, (f x - rent m x) ≤
      (cell R a j).card*(4*(charge (cell R a j)+log (w j))+b)) :
    ∑ x ∈ R, (f x - rent m x) ≤ R.card * (4*charge R+b+4*s) := by
  have h := sum_le_sum (s := univ) fun j _ => hc j
  rw [total] at h
  have ht := total R a (fun _ => b)
  simp only [sum_const,nsmul_eq_mul] at ht
  apply h.trans
  simp_rw [mul_add _ (4*_ : ℝ) b,← mul_assoc, mul_right_comm _ (4:ℝ)]
  rw [sum_add_distrib,ht,← sum_mul]
  linarith only [penalty R a w hw,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg R.card)]

lemma correct {m : Fin k → Point d} (i : Fin k) (z : Point d) {η : ℝ}
    (hz : ‖z‖ ≤ 1) (he : 0 ≤ η) {x : Profile k d} (hh : η ≤ ⟪vec x i - m i,z⟫) :
    rent (Function.update m i (m i + η • z)) x + d*η^2 ≤ rent m x := by
  unfold rent
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  rw [add_assoc]
  apply add_le_add_right
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j =>
    ‖vec x j - m j‖^2-1) (mem_univ i)]
  have hzero : ∑ j ∈ univ.erase i, (‖vec x j - Function.update m i (m i + η • z) j‖^2-1) =
      ∑ j ∈ univ.erase i, (‖vec x j - m j‖^2-1) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hzero,Function.update_self,← sub_sub,norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,real_inner_smul_right]
  nlinarith only [mul_le_mul_of_nonneg_left hh he,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg η)]

end LongTails.Proofs.PowerMarginPartition
