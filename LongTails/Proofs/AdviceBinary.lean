import LongTails.Proofs.AdviceRoutine

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

open scoped Classical RealInnerProductSpace
open Set

lemma cover {S I : Type} (x : I → ℕ → S) (x₀ : S) (initial : ∀ i, x i 0 = x₀)
    (exception : ℕ → S → I) (left right : ℕ → S → S)
    (step : ∀ i t, i ≠ exception t (x i t) →
      x i (t+1) = left t (x i t) ∨ x i (t+1) = right t (x i t))
    (out : S → I) (T : ℕ) :
    ∃ B : Finset I, B.card ≤ 2 * 2^T ∧ ∀ i, i ∉ B → i ≠ out (x i T) := by
  have inv (t : ℕ) : ∃ (B : Finset I) (P : Finset S), B.card + 1 ≤ 2^t ∧ P.card ≤ 2^t ∧
      ∀ i, i ∉ B → x i t ∈ P := by
    induction t with
    | zero => exact ⟨∅, {x₀}, by simp, by simp, by simp [initial]⟩
    | succ t ih =>
      obtain ⟨B,P,hB,hP,h⟩ := ih
      refine ⟨B ∪ P.image (exception t), P.image (left t) ∪ P.image (right t), ?_, ?_, ?_⟩
      · have hb := Finset.card_union_le B (P.image (exception t))
        have hc := Finset.card_image_le (s := P) (f := exception t)
        rw [pow_succ]; omega
      · have hb := Finset.card_union_le (P.image (left t)) (P.image (right t))
        have hc := Finset.card_image_le (s := P) (f := left t)
        have hd := Finset.card_image_le (s := P) (f := right t)
        rw [pow_succ]; omega
      intro i hi
      have hx := h i (fun he => hi (Finset.mem_union_left _ he))
      have hn : i ≠ exception t (x i t) := fun he =>
        hi (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hx, he.symm⟩))
      rcases step i t hn with he|he
      · rw [he]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
      · rw [he]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨B,P,hB,hP,h⟩ := inv T
  refine ⟨B ∪ P.image out, ?_, ?_⟩
  · have hb := Finset.card_union_le B (P.image out)
    have hc := Finset.card_image_le (s := P) (f := out)
    omega
  intro i hi he
  have hx := h i (fun e => hi (Finset.mem_union_left _ e))
  exact hi (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hx,he.symm⟩))

variable {q : Data}

def spoke (q : Data) : Point q := EuclideanSpace.single (⟨0,q.d.pos⟩ : Fin q.d) (1 : ℝ)

lemma unit_spoke (q : Data) : ‖spoke q‖ = 1 := by simp [spoke]

def ridge (q : Data) (a c : ℝ) (x : Point q) := a * |⟪spoke q,x⟫ - c|

lemma ridge_model (q : Data) {a : ℝ} (ha : 0 < a) (c : ℝ) : Model (ridge q a c) a := by
  refine ⟨ha, ⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ s t hs ht he
    simp only [ridge, inner_add_right, real_inner_smul_right, smul_eq_mul]
    rw [show s * ⟪spoke q,x⟫ + t * ⟪spoke q,y⟫ - c =
      s * (⟪spoke q,x⟫ - c) + t * (⟪spoke q,y⟫ - c) by
        linarith only [congrArg (fun w => w * c) he]]
    have h := abs_add_le (s * (⟪spoke q,x⟫ - c)) (t * (⟪spoke q,y⟫ - c))
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] at h
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  intro x y
  unfold ridge
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have h := abs_sub_abs_le_abs_sub (⟪spoke q,x⟫ - c) (⟪spoke q,y⟫ - c)
  rw [sub_sub_sub_cancel_right, ← inner_sub_right] at h
  exact h.trans (by simpa only [unit_spoke,one_mul] using abs_real_inner_le_norm (spoke q) (x-y))

lemma ridge_edge {a c : ℝ} (ha : 0 < a) (x : Point q) (r : ℝ)
    (he : r = a ∧ a ≤ ⟪spoke q,x⟫ - c ∨ r = -a ∧ ⟪spoke q,x⟫ - c ≤ -a) :
    field (ridge q a c) x = r • spoke q := by
  let w := r • spoke q
  let y := x - w
  have hw : ⟪spoke q,y⟫ = ⟪spoke q,x⟫ - r := by
    rw [show y = x - r • spoke q from rfl, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, unit_spoke]
    ring
  have hy (z : Point q) : ridge q a c y + ⟪w,z-y⟫ ≤ ridge q a c z := by
    unfold ridge w
    rw [real_inner_smul_left, inner_sub_right (spoke q) z y, hw]
    rcases he with ⟨he,h⟩|⟨he,h⟩ <;> rw [he]
    · rw [abs_of_nonneg (by linarith : 0 ≤ ⟪spoke q,x⟫ - a - c)]
      linarith only [mul_le_mul_of_nonneg_left (le_abs_self (⟪spoke q,z⟫ - c)) ha.le]
    · rw [abs_of_nonpos (by linarith : ⟪spoke q,x⟫ - -a - c ≤ 0)]
      linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (⟪spoke q,z⟫ - c)) ha.le]
  let F := ridge q a c
  have h := supporting (ridge_model q ha c) x y
  have hh := hy (near F x)
  rw [← neg_sub y (near F x), inner_neg_right] at hh
  have hd : ⟪field F x - w, y - near F x⟫ ≤ 0 := by
    rw [inner_sub_left]
    unfold F
    unfold F at hh
    linarith only [hh,h]
  rw [show y - near F x = field F x - w by unfold y field; abel,
    real_inner_self_eq_norm_sq] at hd
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hd] : ‖field F x - w‖ = 0))

lemma ridge_family (q : Data) {a c : ℝ} (ha : 0 < a) (hc : |c| ≤ q.R) :
    Family q 1 (ridge q a c) a := by
  refine ⟨ridge_model q ha c, (fun _ => mul_nonneg ha.le (abs_nonneg _)),
    ⟨c • spoke q, ?_, ?_⟩, ?_⟩
  · simpa only [norm_smul,unit_spoke,mul_one,Real.norm_eq_abs] using hc
  · simp [ridge,real_inner_smul_right,unit_spoke]
  · simp [sq_nonneg]

def center (a : ℝ) {m : ℕ} (i : Fin m) :=
  (2 * (i.val : ℝ) + 1 - m) * a

lemma center_abs {m : ℕ} (a : ℝ) (ha : 0 ≤ a) (i : Fin m) :
    |center a i| ≤ (m : ℝ) * a := by
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have h0 := Nat.cast_nonneg (α := ℝ) i.val
  rw [center,abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) ha

lemma tag_exists (m : ℕ) [NeZero m] (a : ℝ) (ha : 0 < a) :
    ∃ tag : ℝ → Fin m, ∀ x i, i ≠ tag x → a ≤ |x - center a i| := by
  suffices hh : ∀ x : ℝ, ∃ j : Fin m, ∀ i, i ≠ j → a ≤ |x - center a i| by
    choose tag he using hh
    exact ⟨tag,he⟩
  intro x
  by_cases h : ∃ j : Fin m, |x - center a j| < a
  · obtain ⟨j,hj⟩ := h
    refine ⟨j, fun i hij => ?_⟩
    rw [abs_lt] at hj
    by_contra! hi
    rw [abs_lt] at hi
    unfold center at hi hj
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he)) with h|h
    · have h' : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h' ha.le]
    · have h' : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h' ha.le]
  · push Not at h
    exact ⟨0,fun i _ => h i⟩

def scalar (q : Data) (x : Point q) := ⟪spoke q,x-q.x0⟫

lemma ridge_response {a c : ℝ} (ha : 0 < a) (x : Point q) (z : Fin 1)
    (h : a ≤ |scalar q x - c|) :
    thin 1 (force q (ridge q a c)) x z = q.L • (a • spoke q) ∨
    thin 1 (force q (ridge q a c)) x z = q.L • (-a • spoke q) := by
  have hw : weight z = 1 := by rw [Fin.eq_zero z]; simp [weight,win]
  rw [thin,hw,one_smul,force]
  rcases le_abs.mp h with h|h
  · exact Or.inl (congrArg (q.L • ·) (ridge_edge ha _ a (Or.inl ⟨rfl,h⟩)))
  · exact Or.inr (congrArg (q.L • ·) (ridge_edge ha _ (-a) (Or.inr ⟨rfl,by
      unfold scalar at h
      linarith⟩)))

lemma ridge_loss {a c : ℝ} (ha : 0 < a) (hL : 0 < q.L)
    (x : Point q) (h : a ≤ |scalar q x - c|) :
    q.L * (a^2 / 2) ≤ loss q (ridge q a c) x := by
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (smooth_gap (ridge_model q ha c) _)) hL.le
  unfold ridge
  unfold scalar at h
  linarith only [mul_le_mul_of_nonneg_left h ha.le]

lemma misses (p : Params) (A : Method p.data) (s : A.Seed) (T : ℕ)
    (z : ℕ → Fin 1) {m : ℕ} [NeZero m] (a : ℝ) (ha : 0 < a) :
    ∃ B : Finset (Fin m), B.card ≤ 2 * 2^T ∧ ∀ i : Fin m, i ∉ B →
      a ≤ |scalar p.data (actual p A T (ridge p.data a (center a i)) (s,z)) - center a i| := by
  obtain ⟨tag,h⟩ := tag_exists m a ha
  let S := A.State × List (Point p.data)
  let xs := fun h : S => h.2 ++ [(A.query h.1).2]
  let query := fun t (h : S) => (xs h).getD (t - (p.delay t).val) (A.query h.1).2
  let next := fun r (t : ℕ) (h : S) =>
    (A.update h.1 ((p.delay t).val, p.data.L • ((r : ℝ) • spoke p.data)),xs h)
  let G := fun i : Fin m => thin 1 (force p.data (ridge p.data a (center a i)))
  let tr := fun (i : Fin m) => routine p A s (fun t x => G i x (z t))
  let exception := fun t h => tag (scalar p.data (query t h))
  let out := fun h : S => tag (scalar p.data (A.output h.1))
  have step (i : Fin m) (t : ℕ) (hi : i ≠ exception t (tr i t)) :
      tr i (t+1) = next a t (tr i t) ∨ tr i (t+1) = next (-a) t (tr i t) := by
    have hh := ridge_response (q := p.data) (c := center a i) ha (query t (tr i t))
      (z t) (h _ _ hi)
    let step := fun y => (A.update (tr i t).1 ((p.delay t).val,y),xs (tr i t))
    exact hh.imp (congrArg step) (congrArg step)
  obtain ⟨B,hB,hout⟩ := cover tr (A.initial s,[]) (fun _ => rfl) exception
    (next a) (next (-a)) step out T
  refine ⟨B,hB,fun i hi => ?_⟩
  have he : actual p A T (ridge p.data a (center a i)) (s,z) = A.output (tr i T).1 :=
    run_routine p A s (coins 1) (G i) z T
  rw [he]
  exact h _ _ (hout i hi)

open MeasureTheory

lemma scalar_floor (p : Params) (T : ℕ) (hL : 0 < p.data.L) (hR : 0 < p.data.R)
    (r : ℝ) (hr : informedBound p T r) :
    p.data.L * p.data.R^2 / (64 * (4 : ℝ)^T) ≤ r := by
  let m := 4 * 2^T
  have hm : 0 < m := by unfold m; positivity
  let _ : NeZero m := ⟨hm.ne'⟩
  let a := p.data.R / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : 0 < a := by unfold a; positivity
  let F := fun i : Fin m => ridge p.data a (center a i)
  have hf (i : Fin m) : Family p.data 1 (F i) a :=
    ridge_family _ ha ((center_abs a ha.le i).trans (by unfold a; rw [mul_div_cancel₀ _ hm'.ne']))
  obtain ⟨A,_,hA⟩ := hr
  have he : p.data.L * p.data.R^2 / (64 * (4 : ℝ)^T) = p.data.L * a^2 / 4 := by
    unfold a m
    push_cast
    rw [show (4:ℝ)^T = ((2:ℝ)^T)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
    ring
  rw [he]
  refine le_trans (b := ∫ _ : ℕ → Fin 1, p.data.L * a^2 / 4 ∂trials 1)
    (by rw [integral_const,probReal_univ,one_smul])
    (integrate_family p T A hA hL F hf _ (integrable_const _) ?_)
  intro w
  obtain ⟨B,hB,hh⟩ := misses p A w.1 T w.2 (m := m) a ha
  have hc : 2 * (∑ i : Fin m, if i ∈ B then (1:ℝ) else 0) ≤ Fintype.card (Fin m) := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul,mul_one,Fintype.card_fin]
    exact_mod_cast (show 2 * B.card ≤ m by unfold m; omega)
  have h := SmoothConvexFiniteAveraging.finite_good_average (fun i => i ∈ B)
    (fun i => loss p.data (F i) (actual p A T (F i) w)) (p.data.L * (a^2 / 2))
    (by positivity) (fun i => loss_nonneg hL (hf i) _)
    (fun i hi => ridge_loss ha hL _ (hh i hi)) hc
  linarith only [h]

end

end LongTails.Proofs.ScheduleAdvice
