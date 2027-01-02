import LongTails.Proofs.RpcdLimit

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

lemma words_map (e : Equiv.Perm (Fin n)) (l : List (Fin n)) (hl : l ∈ words univ) :
    l.map e ∈ words univ := by
  refine words_mem.mpr ⟨(words_mem.mp hl).1.map e.injective, fun i => ?_⟩
  exact iff_of_true (List.mem_map.mpr ⟨e.symm i,
    ((words_mem.mp hl).2 _).mpr (mem_univ _), e.apply_symm_apply _⟩) (mem_univ _)

lemma av_rename (e : Equiv.Perm (Fin n)) (f : List (Fin n) → ℝ) :
    av univ (fun l => f (l.map e)) = av univ f := by
  apply expect_bij' (fun l _ => l.map e) (fun l _ => l.map e.symm)
    (words_map e) (words_map e.symm) _ _ (fun _ _ => rfl)
  · intro l _
    simp
  · intro l _
    simp

lemma move_rename (e : Equiv.Perm (Fin n)) (h : ∀ i j, A (e i) (e j) = A i j)
    (x : Point n) (i : Fin n) : move A i (x ∘ e) = move A (e i) x ∘ e := by
  ext j
  by_cases hj : j = i
  · subst j
    rw [Function.comp_apply, move_at, move_at, Function.comp_apply, Matrix.mulVec,
      Matrix.mulVec, dotProduct, dotProduct, ← Equiv.sum_comp e (fun j => A (e i) j * x j)]
    simp only [h, Function.comp_apply]
  · rw [Function.comp_apply, move_away _ hj, move_away _ (e.injective.ne hj)]
    rfl

lemma center_rename (e : Equiv.Perm (Fin n)) (h : ∀ i j, A (e i) (e j) = A i j)
    (x : Point n) : center A (x ∘ e) univ = center A x univ ∘ e := by
  have he (l : List (Fin n)) : sweep A (x ∘ e) l = sweep A x (l.map e) ∘ e := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [sweep, ih, move_rename e h, List.map_cons, sweep]
  ext i
  unfold center avgVec
  simp only [he, Function.comp_apply]
  exact av_rename e (fun l => sweep A x l (e i))

lemma center_neg (A : Hessian n) (x : Point n) :
    center A (-x) univ = -center A x univ := by
  have he (l : List (Fin n)) : sweep A (-x) l = -sweep A x l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [sweep, ih, sweep]
      ext j
      by_cases hj : j = i
      · subst j
        simp only [move_at, Pi.neg_apply, mulVec_neg]
        ring
      · simp only [move_away A hj, Pi.neg_apply]
  ext i
  simp only [center, avgVec, he, av, Pi.neg_apply, expect_neg_distrib]

lemma center_selfadjoint (h : Model A s) (x y : Point n) :
    center A x univ ⬝ᵥ A.mulVec y = x ⬝ᵥ A.mulVec (center A y univ) := by
  have he : center A x univ ⬝ᵥ A.mulVec y =
      av univ (fun l => sweep A x l ⬝ᵥ A.mulVec y) := by
    simp only [center, avgVec, dotProduct, av, expect_sum_comm, ← expect_mul]
  have hw : x ⬝ᵥ A.mulVec (center A y univ) =
      av univ (fun l => x ⬝ᵥ A.mulVec (sweep A y l)) := by
    simp only [center, dotProduct, avgVec_mul, av, expect_sum_comm, ← mul_expect]
  rw [he, hw]
  simp_rw [h.adjoint]
  exact av_reverse univ (fun l => x ⬝ᵥ A.mulVec (sweep A y l))

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

lemma Model.mode (h : Model A s) {v z : ℝ} (hv : 0 ≤ v) {x : Point n}
    (hx : x ≠ 0) (he : A.mulVec x = (s+v) • x)
    (hz : center A x univ = z • x) :
    (z-profile s v 1)^2 ≤ (1-s)^2 / 2 := by
  obtain ⟨d⟩ := spectrum_exists (B := gram A s) h.psd
  have ha : (gram A s).mulVec x = v • x := by
    ext i
    rw [gram_apply, he, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have he' (i : Fin n) : d.U.mulVec x i = 0 ∨ d.v i = v := by
    have hh := d.act x i
    rw [ha, mulVec_smul, Pi.smul_apply, smul_eq_mul] at hh
    by_cases hn : d.U.mulVec x i = 0
    · exact Or.inl hn
    · exact Or.inr (mul_right_cancel₀ hn hh.symm)
  let c := z-profile s v 1
  have ho (i : Fin n) : offset A s d x 1 i = c * d.U.mulVec x i := by
    rw [offset, flow_end, hz, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rcases he' i with hi|hi
    · simp [hi]
    · rw [hi]
      exact (sub_mul _ _ _).symm
  have hh : squaredDistance (offset A s d x 1) = c^2 * squaredDistance x := by
    rw [← d.iso x]
    simp only [squaredDistance, ho, mul_pow, mul_sum]
  have hw : (∑ i, d.v i * (offset A s d x 1 i)^2) =
      v * squaredDistance (offset A s d x 1) := by
    rw [squaredDistance, mul_sum]
    apply sum_congr rfl
    intro i _
    rcases he' i with hi|hi
    · simp [ho,hi]
    · rw [hi]
  have hu : quad A x = (s+v) * squaredDistance x := by
    rw [quad, he, dotProduct_smul, square_dot, smul_eq_mul]
  have hm := h.mean_error d x
  rw [hw, hh, hu] at hm
  have hp := sq_strict hx
  have hs := h.pos
  change c^2 ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < (s+v)*squaredDistance x by positivity)
  linarith only [hm, mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (sq_nonneg c) hp.le)]

lemma shape_profile {s v : ℝ} (hs : s ≤ 1) (hv : 0 ≤ v) :
    profile s v 1 + shape v ≤ 1-s := by
  have hh : exp (-v) + shape v ≤ 1 := by
    rcases hv.eq_or_lt with he|he
    · simp [← he, shape]
    rw [add_comm, shape, ← le_sub_iff_add_le, div_le_iff₀ he]
    linarith [add_one_le_exp (-v)]
  rw [profile_eq]
  linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs)]

def persistent (s v : ℝ) := (max 0 (shape v - 2*(1-s)))^2

lemma Model.persist (h : Model A s) {v z : ℝ} (hv : 0 ≤ v) {x : Point n}
    (hx : x ≠ 0) (he : A.mulVec x = (s+v) • x)
    (hz : center A x univ = z • x) (y : Point n) :
    persistent s v * (x ⬝ᵥ y)^2 ≤ epoch A (fun w => (x ⬝ᵥ w)^2) y := by
  have ht := h.mode hv hx he hz
  have hs := h.pos
  have hu : persistent s v ≤ z^2 := by
    have hh : z-profile s v 1 ≤ 1-s := by nlinarith [h.le]
    have hn : shape v - 2*(1-s) ≤ -z := by linarith [shape_profile h.le hv]
    unfold persistent
    rcases le_total 0 (shape v - 2*(1-s)) with hd|hd
    · rw [max_eq_right hd]
      nlinarith
    · rw [max_eq_left hd]
      simpa using sq_nonneg z
  have ha := center_selfadjoint h x y
  rw [hz, smul_dotProduct, swap_dot h.symm x y, swap_dot h.symm x (center A y univ),
    he, dotProduct_smul, dotProduct_smul, dotProduct_comm y x,
    dotProduct_comm (center A y univ) x, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_left_comm] at ha
  have hb : x ⬝ᵥ center A y univ = z * (x ⬝ᵥ y) :=
    mul_left_cancel₀ (by positivity : s+v ≠ 0) ha.symm
  have hm : epoch A (fun w => x ⬝ᵥ w) y = z * (x ⬝ᵥ y) := by
    rw [← hb]
    simp only [epoch, center, avgVec, av, dotProduct, expect_sum_comm, ← mul_expect]
  have hj : epoch A (fun w => x ⬝ᵥ w) y ^ 2 ≤ epoch A (fun w => (x ⬝ᵥ w)^2) y :=
    sub_nonneg.mp (variance_nonneg univ (fun l => x ⬝ᵥ sweep A y l))
  rw [hm, mul_pow] at hj
  exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans hj

end LongTails.Proofs.Rpcd

end

noncomputable section

open Real LongTails.Setups.PermutationCoordinateDescent

namespace LongTails.Proofs.Rpcd

lemma shape_increment {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x*shape x ≤ y*shape y := by
  have hy := hx.trans_le hxy
  unfold shape
  rw [mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hy.ne']
  have he : 1+y ≤ (1+x)*exp (y-x) := by
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (show 0 ≤ 1+x by positivity)
    nlinarith
  have hh := mul_le_mul_of_nonneg_right he (exp_pos (-y)).le
  rw [mul_assoc, ← exp_add, show y-x + -y = -x by ring] at hh
  linarith

def hardRate (a : ℝ) := (max 0 (amplitude - 3*a))^2

lemma hardRate_le {v a : ℝ} (ha : 0 ≤ a) (hv : peak ≤ v) (hu : v ≤ peak + a/2) :
    hardRate a ≤ persistent (1-a) v := by
  have hl := peak_mem.1
  have hp : 0 < peak := by linarith
  have he : peak * amplitude ≤ v * shape v := shape_increment hp hv
  have hm := shape_upper (hp.le.trans hv)
  have hh : amplitude - a ≤ shape v := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_right hm
      (sub_nonneg.mpr hv)]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) _

lemma widths {n : ℕ} {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/10) (hn : 17 ≤ n*a) :
    ∃ m k r : ℕ, m*k+r = n ∧ 2 ≤ m ∧ 2 ≤ k ∧ r < k ∧
      peak ≤ a/2*k ∧ a/2*k ≤ peak+a/2 := by
  let k := ⌈peak / (a/2)⌉₊
  have hl : peak ≤ a/2*k := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have ht : a/2*k ≤ peak + a/2 := by
    have hz : 0 ≤ peak := by linarith [peak_mem.1]
    have he := Nat.ceil_lt_add_one (div_nonneg hz (show 0 ≤ a/2 by positivity))
    change (k:ℝ) < _ at he
    field_simp at he
    linarith
  have hk : 2 ≤ k := by
    by_contra! h
    have hh : (k:ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    nlinarith [peak_mem.1]
  have hw : 2*k ≤ n := by
    have he : (2:ℝ)*k ≤ n := by
      apply le_of_mul_le_mul_right _ ha
      linarith [peak_mem.2]
    exact_mod_cast he
  refine ⟨n/k, k, n%k, ?_, ?_, hk, Nat.mod_lt _ (by omega), hl, ht⟩
  · rw [Nat.mul_comm, Nat.div_add_mod]
  · exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr hw

end LongTails.Proofs.Rpcd

end
