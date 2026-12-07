import LongTails.Proofs.SeparatorLogisticGDFlow

open OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparatorLogisticGDChain

open LongTails.Setups.SeparatorLogisticGD LongTails.Proofs.SeparatorLogisticGDUpper

variable {p : Params}

structure Chain (p : Params) where
  k : ℕ
  N : ℕ
  M : ℕ
  ρ : ℝ
  r : ℝ
  k3 : 3 ≤ k
  kd : k + 1 ≤ (p.d : ℕ)
  Nodd : N % 2 = 1
  M1 : 1 ≤ M
  fill : M * (2 * N + k - 2) < (p.n : ℕ)

namespace Chain

variable (C : Chain p)

def L : ℕ := 2 * C.N + C.k - 2

def τ₀ (x : ℕ) : ℕ :=
  if x = 0 then 1 else if x ≤ C.N then 2 else if x ≤ 2 * C.N then 3 else x - 2 * C.N + 3

def τ (i : ℕ) : ℕ := if i < C.M * C.L then C.τ₀ (i / C.M) else 0

def mlt (j : ℕ) : ℕ := if j = 2 ∨ j = 3 then C.N else 1

def D : ℕ := (p.n : ℕ) - C.M * C.L

lemma N_pos : 1 ≤ C.N := by have := C.Nodd; omega

lemma sum_blocks (F : ℕ → ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range (C.M * L), F (i / C.M) = C.M * ∑ x ∈ Finset.range L, F x := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Nat.mul_succ, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right _ _), ih,
        Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
      have : ∀ i ∈ Finset.range (C.M * L + C.M - C.M * L), F ((C.M * L + i) / C.M) = F L := by
        intro i hi
        simp only [Finset.mem_range] at hi
        congr 1
        have hM := C.M1
        rw [show C.M * L + i = i + C.M * L by ring, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (by omega)]
        simp
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show C.M * L + C.M - C.M * L = C.M by omega]
      ring

lemma sum_types (F : ℕ → ℝ) :
    ∑ x ∈ Finset.range C.L, F (C.τ₀ x) = ∑ j ∈ Finset.Icc 1 C.k, (C.mlt j : ℝ) * F j := by
  have hk := C.k3
  have hN := C.N_pos
  have hL : C.L = 2 * C.N + 1 + (C.k - 3) := by unfold L; omega
  rw [hL, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right _ _),
    ← Finset.sum_range_add_sum_Ico _ (show C.N + 1 ≤ 2 * C.N + 1 by omega),
    ← Finset.sum_range_add_sum_Ico _ (show 1 ≤ C.N + 1 by omega)]
  have h1 : ∑ x ∈ Finset.range 1, F (C.τ₀ x) = F 1 := by simp [τ₀]
  have h2 : ∑ x ∈ Finset.Ico 1 (C.N + 1), F (C.τ₀ x) = C.N * F 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => F 2), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    · simp
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      simp only [τ₀, show x ≠ 0 by omega, show x ≤ C.N by omega, ite_false, ite_true]
  have h3 : ∑ x ∈ Finset.Ico (C.N + 1) (2 * C.N + 1), F (C.τ₀ x) = C.N * F 3 := by
    rw [Finset.sum_congr rfl (g := fun _ => F 3), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    · congr 1; push_cast [show 2 * C.N + 1 - (C.N + 1) = C.N by omega]; ring
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      simp only [τ₀, show x ≠ 0 by omega, show ¬ x ≤ C.N by omega, show x ≤ 2 * C.N by omega,
        ite_false, ite_true]
  have h4 : ∑ x ∈ Finset.Ico (2 * C.N + 1) (2 * C.N + 1 + (C.k - 3)), F (C.τ₀ x) =
      ∑ i ∈ Finset.range (C.k - 3), F (i + 4) := by
    rw [Finset.sum_Ico_eq_sum_range, show 2 * C.N + 1 + (C.k - 3) - (2 * C.N + 1) = C.k - 3 by omega]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [τ₀, show 2 * C.N + 1 + i ≠ 0 by omega, show ¬ 2 * C.N + 1 + i ≤ C.N by omega,
      show ¬ 2 * C.N + 1 + i ≤ 2 * C.N by omega, ite_false]
    congr 1; omega
  rw [h1, h2, h3, h4]
  have hI : Finset.Icc 1 C.k = Finset.Ico 1 (C.k + 1) := rfl
  rw [hI, ← Finset.sum_Ico_consecutive _ (show 1 ≤ 4 by norm_num) (show 4 ≤ C.k + 1 by omega),
    Finset.sum_Ico_eq_sum_range (fun i => (C.mlt i : ℝ) * F i) 4 (C.k + 1),
    show C.k + 1 - 4 = C.k - 3 by omega]
  have hrest : ∀ i ∈ Finset.range (C.k - 3), (C.mlt (4 + i) : ℝ) * F (4 + i) = F (i + 4) := by
    intro i _
    simp only [mlt, show ¬ (4 + i = 2 ∨ 4 + i = 3) by omega, ite_false, Nat.cast_one, one_mul]
    rw [add_comm]
  rw [Finset.sum_congr rfl hrest]
  simp [Finset.sum_Ico_succ_top, mlt]

lemma regroup (F : ℕ → ℝ) :
    ∑ i : Fin p.n, F (C.τ i) = C.M * ∑ j ∈ Finset.Icc 1 C.k, (C.mlt j : ℝ) * F j + C.D * F 0 := by
  have hfill : C.M * C.L < (p.n : ℕ) := C.fill
  rw [Fin.sum_univ_eq_sum_range (fun i => F (C.τ i)),
    ← Finset.sum_range_add_sum_Ico _ (le_of_lt hfill)]
  have hA : ∑ i ∈ Finset.range (C.M * C.L), F (C.τ i) =
      ∑ i ∈ Finset.range (C.M * C.L), F (C.τ₀ (i / C.M)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    simp [τ, hi]
  have hB : ∑ i ∈ Finset.Ico (C.M * C.L) p.n, F (C.τ i) = C.D * F 0 := by
    rw [Finset.sum_congr rfl (g := fun _ => F 0), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    · rfl
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      simp [τ, show ¬ i < C.M * C.L by omega]
  rw [hA, hB, sum_blocks C (fun x => F (C.τ₀ x)), sum_types]

noncomputable def cvec (f : ℕ → ℝ) : Point p := WithLp.toLp 2 (fun m : Fin p.d => f m)

lemma cvec_apply (f : ℕ → ℝ) (m : Fin p.d) : (cvec f : Point p) m = f m := rfl

lemma inner_cvec (f g : ℕ → ℝ) :
    ⟪(cvec f : Point p), cvec g⟫ = ∑ m ∈ Finset.range p.d, f m * g m := by
  rw [cvec, cvec, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  rw [Fin.sum_univ_eq_sum_range (fun m => g m * f m)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma sum_shift (f : ℕ → ℝ) (a j : ℕ) (c : ℝ) :
    ∑ m ∈ Finset.range p.d, f m * (if m + a = j then c else 0) =
      if a ≤ j ∧ j - a < p.d then f (j - a) * c else 0 := by
  have : ∀ m ∈ Finset.range p.d, f m * (if m + a = j then c else 0) =
      if j - a = m ∧ a ≤ j then f m * c else 0 := by
    intro m _
    by_cases h : m + a = j
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right h, mul_zero, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl this]
  by_cases ha : a ≤ j
  · simp only [ha, and_true]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  · simp [ha]

noncomputable def chainCoord (j m : ℕ) : ℝ :=
  (if m + 1 = j then C.ρ else 0) - (if m + 2 = j then 2 * C.ρ else 0)

noncomputable def vecCoord (j m : ℕ) : ℝ := if j = 0 then (if m = C.k then C.r else 0) else C.chainCoord j m

noncomputable def vec (j : ℕ) : Point p := cvec (C.vecCoord j)

noncomputable def data : Data p := fun i => C.vec (C.τ i)

noncomputable def Yv (A : ℕ → ℝ) (j : ℕ) : ℝ := if 1 ≤ j ∧ j ≤ C.k then (C.mlt j : ℝ) * A j else 0

noncomputable def Wv (A : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else C.Yv A j - 2 * C.Yv A (j + 1)

noncomputable def wc (A : ℕ → ℝ) (m : ℕ) : ℝ :=
  p.η / p.n * (C.M * ∑ j ∈ Finset.Icc 1 C.k, (C.mlt j : ℝ) * (A j * C.vecCoord j m) +
    C.D * (A 0 * C.vecCoord 0 m))

lemma sum_vec (A : ℕ → ℝ) :
    (p.η / p.n) • ∑ i : Fin p.n, A (C.τ i) • C.data i = cvec (C.wc A) := by
  apply PiLp.ext
  intro m
  rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [data, vec, PiLp.smul_apply, cvec_apply, smul_eq_mul]
  rw [C.regroup (fun j => A j * C.vecCoord j m)]
  rfl

lemma chain_sum (A : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 C.k, (C.mlt j : ℝ) * (A j * C.chainCoord j m) =
      C.ρ * C.Yv A (m + 1) - 2 * C.ρ * C.Yv A (m + 2) := by
  have : ∀ j ∈ Finset.Icc 1 C.k, (C.mlt j : ℝ) * (A j * C.chainCoord j m) =
      (if m + 1 = j then C.ρ * ((C.mlt j : ℝ) * A j) else 0) -
        (if m + 2 = j then 2 * C.ρ * ((C.mlt j : ℝ) * A j) else 0) := by
    intro j _
    unfold chainCoord
    split_ifs <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  unfold Yv
  simp only [Finset.mem_Icc]
  split_ifs <;> ring

lemma wc_chain (A : ℕ → ℝ) {m : ℕ} (hm : m < C.k) :
    C.wc A m = p.η / p.n * C.M * C.ρ * C.Wv A (m + 1) := by
  unfold wc vecCoord
  simp only [show m ≠ C.k by omega, ite_false, ite_true, mul_zero, add_zero]
  have : ∀ j ∈ Finset.Icc 1 C.k, (C.mlt j : ℝ) * (A j * (if j = 0 then 0 else C.chainCoord j m)) =
      (C.mlt j : ℝ) * (A j * C.chainCoord j m) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp [show j ≠ 0 by omega]
  rw [Finset.sum_congr rfl this, chain_sum]
  unfold Wv
  simp only [show m + 1 ≠ 0 by omega, ite_false]
  ring

noncomputable def U : ℝ := p.η * C.M * C.ρ ^ 2 / p.n

noncomputable def Ks (A : ℕ → ℝ) (j : ℕ) : ℝ := C.Wv A j - 2 * C.Wv A (j - 1)

lemma score_eq (A : ℕ → ℝ) {j : ℕ} (h1 : 1 ≤ j) (hk : j ≤ C.k) :
    ⟪cvec (C.wc A), C.vec j⟫ = C.U * C.Ks A j := by
  have hd := C.kd
  rw [vec, inner_cvec]
  have : ∀ m ∈ Finset.range p.d, C.wc A m * C.vecCoord j m =
      C.wc A m * (if m + 1 = j then C.ρ else 0) - C.wc A m * (if m + 2 = j then 2 * C.ρ else 0) := by
    intro m _
    simp only [vecCoord, show j ≠ 0 by omega, ite_false, chainCoord]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, sum_shift, sum_shift,
    ite_eq_left ⟨h1, by omega⟩, C.wc_chain A (show j - 1 < C.k by omega),
    show j - 1 + 1 = j by omega]
  unfold Ks U
  by_cases hj : 2 ≤ j
  · rw [ite_eq_left ⟨hj, by omega⟩, C.wc_chain A (show j - 2 < C.k by omega),
      show j - 2 + 1 = j - 1 by omega]
    ring
  · rw [ite_eq_right (by omega), show j - 1 = 0 by omega]
    simp only [Wv, ite_true]
    ring

lemma wc_add (A B : ℕ → ℝ) : C.wc (A + B) = C.wc A + C.wc B := by
  funext m
  simp only [wc, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

lemma cvec_add (f g : ℕ → ℝ) : (cvec (f + g) : Point p) = cvec f + cvec g := by
  apply PiLp.ext; intro m; simp [cvec_apply]

lemma wc_zero : C.wc (fun _ => 0) = fun _ => 0 := by
  funext m; simp [wc]

lemma cvec_zero : (cvec (fun _ => 0) : Point p) = 0 := by
  apply PiLp.ext; intro m; simp [cvec_apply]

noncomputable def traj (t : ℕ) : Point p := (step C.data)^[t] 0

open Classical in
noncomputable def A : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun j => A t j +
      if Separates C.data (C.traj t) then 0 else Real.sigmoid (-⟪C.traj t, C.vec j⟫)

lemma A_succ_of_not {t : ℕ} (h : ¬ Separates C.data (C.traj t)) (j : ℕ) :
    C.A (t + 1) j = C.A t j + Real.sigmoid (-⟪C.traj t, C.vec j⟫) := by
  simp [A, h]

lemma A_succ_of_sep {t : ℕ} (h : Separates C.data (C.traj t)) (j : ℕ) :
    C.A (t + 1) j = C.A t j := by
  simp [A, h]

lemma traj_eq (t : ℕ) : C.traj t = cvec (C.wc (C.A t)) := by
  induction t with
  | zero =>
      simp only [traj, Function.iterate_zero, id]
      have : C.A 0 = fun _ => 0 := rfl
      rw [this, wc_zero, cvec_zero]
  | succ t ih =>
      have ht : C.traj (t + 1) = step C.data (C.traj t) := by
        simp only [traj]; rw [Function.iterate_succ_apply']
      by_cases hs : Separates C.data (C.traj t)
      · rw [ht, step_of_separates hs, ih]
        congr 2; funext j; rw [A_succ_of_sep C hs]
      · rw [ht, step_of_not hs]
        have hA : C.A (t + 1) = C.A t + fun j => Real.sigmoid (-⟪C.traj t, C.vec j⟫) := by
          funext j; rw [A_succ_of_not C hs]; rfl
        rw [hA, wc_add, cvec_add, ← ih, ← C.sum_vec]
        unfold gradient
        simp only [data]
        rw [smul_neg, sub_neg_eq_add, smul_smul, div_eq_mul_inv]

lemma mlt_le (j : ℕ) : (C.mlt j : ℝ) ≤ C.N := by
  have := C.N_pos
  unfold mlt; split_ifs
  · rfl
  · exact_mod_cast this

lemma mlt_odd (j : ℕ) : Odd (C.mlt j : ℤ) := by
  unfold mlt; split_ifs
  · have := C.Nodd
    exact ⟨(C.N / 2 : ℕ), by push_cast; omega⟩
  · exact odd_one

lemma Ks_eq (A : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    C.Ks A j = C.Yv A j - 2 * C.Yv A (j + 1) -
      2 * (if j = 1 then 0 else C.Yv A (j - 1) - 2 * C.Yv A j) := by
  unfold Ks Wv
  simp only [show j ≠ 0 by omega, ite_false]
  by_cases h1 : j = 1
  · subst h1; simp
  · simp only [show j - 1 ≠ 0 by omega, ite_false, h1, show j - 1 + 1 = j by omega]

lemma Yv_sub (A B : ℕ → ℝ) (j : ℕ) : C.Yv A j - C.Yv B j = C.Yv (A - B) j := by
  unfold Yv; split_ifs <;> simp [mul_sub]

lemma Ks_sub (A B : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) : C.Ks A j - C.Ks B j = C.Ks (A - B) j := by
  rw [Ks_eq _ _ hj, Ks_eq _ _ hj, Ks_eq _ _ hj, ← Yv_sub, ← Yv_sub, ← Yv_sub]
  split_ifs <;> ring

lemma Yv_abs (e : ℕ → ℝ) {ε : ℝ} (he : ∀ i, 1 ≤ i → i ≤ C.k → |e i| ≤ ε) (hε : 0 ≤ ε) (j : ℕ) :
    |C.Yv e j| ≤ C.N * ε := by
  unfold Yv
  split_ifs with h
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (C.mlt_le j) (he j h.1 h.2) (abs_nonneg _) (by have := C.N_pos; positivity)
  · simp only [abs_zero]; have := C.N_pos; positivity

lemma Ks_lip (A B : ℕ → ℝ) {ε : ℝ} (he : ∀ i, 1 ≤ i → i ≤ C.k → |A i - B i| ≤ ε) (hε : 0 ≤ ε)
    {j : ℕ} (hj : 1 ≤ j) : |C.Ks A j - C.Ks B j| ≤ 9 * C.N * ε := by
  rw [Ks_sub _ _ _ hj, Ks_eq _ _ hj]
  have hY := C.Yv_abs (A - B) (fun i h1 h2 => by simpa using he i h1 h2) hε
  have h0 := hY j; have h1 := hY (j + 1); have h2 := hY (j - 1)
  have hN : 0 ≤ (C.N : ℝ) * ε := by have := C.N_pos; positivity
  split_ifs
  · calc _ ≤ |C.Yv (A - B) j| + 2 * |C.Yv (A - B) (j + 1)| := by
          rw [mul_zero, sub_zero]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_two]
      _ ≤ 9 * C.N * ε := by linarith
  · calc _ ≤ 5 * |C.Yv (A - B) j| + 2 * |C.Yv (A - B) (j + 1)| + 2 * |C.Yv (A - B) (j - 1)| := by
          have e : C.Yv (A - B) j - 2 * C.Yv (A - B) (j + 1) -
              2 * (C.Yv (A - B) (j - 1) - 2 * C.Yv (A - B) j) =
              5 * C.Yv (A - B) j + (-2) * C.Yv (A - B) (j + 1) + (-2) * C.Yv (A - B) (j - 1) := by
            ring
          rw [e]
          refine (abs_add_le _ _).trans ?_
          refine add_le_add ((abs_add_le _ _).trans ?_) ?_
          · rw [abs_mul, abs_mul]; norm_num
          · rw [abs_mul]; norm_num
      _ ≤ 9 * C.N * ε := by linarith

lemma Ks_half (B : ℕ → ℤ) {j : ℕ} (h1 : 1 ≤ j) (hk : j ≤ C.k) :
    1 / 2 ≤ |C.Ks (fun i => (B i : ℝ) + 1 / 2) j| := by
  set bI : ℕ → ℤ := fun i => if 1 ≤ i ∧ i ≤ C.k then (C.mlt i : ℤ) * (2 * B i + 1) else 0
  have hb : ∀ i, 2 * C.Yv (fun i => (B i : ℝ) + 1 / 2) i = (bI i : ℝ) := by
    intro i
    simp only [Yv, bI]
    split_ifs <;> push_cast <;> ring
  set E : ℤ := bI j - 2 * bI (j + 1) - 2 * (if j = 1 then 0 else bI (j - 1) - 2 * bI j)
  have hE : 2 * C.Ks (fun i => (B i : ℝ) + 1 / 2) j = (E : ℝ) := by
    rw [Ks_eq _ _ h1]
    simp only [E]
    split_ifs
    · push_cast; rw [← hb, ← hb]; ring
    · push_cast; rw [← hb, ← hb, ← hb]; ring
  have hodd : Odd E := by
    have hbj : Odd (bI j) := by
      simp only [bI, show 1 ≤ j ∧ j ≤ C.k from ⟨h1, hk⟩, and_self, ite_true]
      exact (C.mlt_odd j).mul (by exact ⟨B j, by ring⟩)
    have : E = bI j + 2 * (-bI (j + 1) - (if j = 1 then 0 else bI (j - 1) - 2 * bI j)) := by
      simp only [E]; ring
    rw [this]
    exact hbj.add_even (even_two_mul _)
  have hE1 : (1 : ℝ) ≤ |(E : ℝ)| := by
    have : E ≠ 0 := fun h0 => by rw [h0] at hodd; exact (Int.not_odd_zero hodd)
    have : (1 : ℤ) ≤ |E| := Int.one_le_abs this
    exact_mod_cast this
  rw [← hE, abs_mul, abs_two] at hE1
  linarith

lemma sigmoid_close {U K K₀ : ℝ} (hU : 0 < U) (hK : |K - K₀| ≤ 1 / 4) (hK₀ : 1 / 2 ≤ |K₀|) :
    |Real.sigmoid (-(U * K)) - (if K₀ < 0 then 1 else 0)| ≤ Real.exp (-(U / 4)) := by
  split_ifs with h
  · have hK0 : K₀ ≤ -1 / 2 := by rw [abs_of_neg h] at hK₀; linarith
    have hKle : K ≤ -1 / 4 := by linarith [(abs_le.1 hK).2]
    have hs : Real.sigmoid (-(U * K)) - 1 = -Real.sigmoid (U * K) := by
      have := Real.sigmoid_neg (U * K); linarith
    rw [hs, abs_neg, abs_of_nonneg (Real.sigmoid_nonneg _)]
    calc Real.sigmoid (U * K) = Real.sigmoid (-(-(U * K))) := by rw [neg_neg]
      _ ≤ Real.exp (-(-(U * K))) := sigmoid_neg_le_exp _
      _ ≤ Real.exp (-(U / 4)) := Real.exp_le_exp.2 (by nlinarith)
  · have hK0 : 1 / 2 ≤ K₀ := by
      rw [abs_of_nonneg (not_lt.1 h)] at hK₀; exact hK₀
    have hKle : 1 / 4 ≤ K := by linarith [(abs_le.1 hK).1]
    rw [sub_zero, abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact (sigmoid_neg_le_exp _).trans (Real.exp_le_exp.2 (by nlinarith))

lemma A_bounds (t j : ℕ) : 0 ≤ C.A t j ∧ C.A t j ≤ t := by
  induction t with
  | zero => simp [A]
  | succ t ih =>
      by_cases hs : Separates C.data (C.traj t)
      · rw [A_succ_of_sep C hs]; push_cast; constructor <;> linarith [ih.1, ih.2]
      · rw [A_succ_of_not C hs]; push_cast
        have := Real.sigmoid_nonneg (-⟪C.traj t, C.vec j⟫)
        have := Real.sigmoid_le_one (-⟪C.traj t, C.vec j⟫)
        constructor <;> linarith [ih.1, ih.2]

lemma score_traj (t : ℕ) {j : ℕ} (h1 : 1 ≤ j) (hk : j ≤ C.k) :
    ⟪C.traj t, C.vec j⟫ = C.U * C.Ks (C.A t) j := by
  rw [traj_eq, score_eq _ _ h1 hk]

lemma track (hU : 0 < C.U) (t : ℕ) (ht : 1 ≤ t)
    (hpre : ∀ s < t, ¬ Separates C.data (C.traj s))
    (hh : 36 * C.N * ((t : ℝ) - 1) * Real.exp (-(C.U / 4)) ≤ 1) :
    ∃ B : ℕ → ℤ, ∀ j, 1 ≤ j → j ≤ C.k →
      |C.A t j - ((B j : ℝ) + 1 / 2)| ≤ ((t : ℝ) - 1) * Real.exp (-(C.U / 4)) := by
  induction t, ht using Nat.le_induction with
  | base =>
      refine ⟨fun _ => 0, fun j _ _ => ?_⟩
      have h0 : ¬ Separates C.data (C.traj 0) := hpre 0 (by norm_num)
      rw [A_succ_of_not C h0]
      simp [A, traj]
  | succ t ht ih =>
      have hN := C.N_pos
      have hδ := Real.exp_pos (-(C.U / 4))
      have hh' : 36 * C.N * ((t : ℝ) - 1) * Real.exp (-(C.U / 4)) ≤ 1 := by
        push_cast at hh; nlinarith
      obtain ⟨B, hB⟩ := ih (fun s hs => hpre s (by omega)) hh'
      have hnot : ¬ Separates C.data (C.traj t) := hpre t (by omega)
      set AB : ℕ → ℝ := fun i => (B i : ℝ) + 1 / 2
      refine ⟨fun j => B j + if C.Ks AB j < 0 then 1 else 0, fun j h1 hk => ?_⟩
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hε : 0 ≤ ((t : ℝ) - 1) * Real.exp (-(C.U / 4)) := by
        have : (0 : ℝ) ≤ t - 1 := by linarith
        positivity
      have hlip := C.Ks_lip (C.A t) AB (fun i h1 h2 => hB i h1 h2) hε h1
      have hlip' : |C.Ks (C.A t) j - C.Ks AB j| ≤ 1 / 4 := by
        refine hlip.trans ?_
        have : (9 : ℝ) * C.N * (((t : ℝ) - 1) * Real.exp (-(C.U / 4))) =
            (36 * C.N * ((t : ℝ) - 1) * Real.exp (-(C.U / 4))) / 4 := by ring
        rw [this]; linarith
      have hsig := sigmoid_close hU hlip' (C.Ks_half B h1 hk)
      rw [A_succ_of_not C hnot, score_traj C t h1 hk]
      have hBj := hB j h1 hk
      have e : C.A t j + Real.sigmoid (-(C.U * C.Ks (C.A t) j)) -
          (((B j + if C.Ks AB j < 0 then 1 else 0 : ℤ) : ℝ) + 1 / 2) =
          (C.A t j - ((B j : ℝ) + 1 / 2)) +
            (Real.sigmoid (-(C.U * C.Ks (C.A t) j)) - (if C.Ks AB j < 0 then 1 else 0)) := by
        split_ifs <;> push_cast <;> ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith

lemma chain_ineq (A : ℕ → ℝ) (hpos : ∀ j, 1 ≤ j → j ≤ C.k → 0 < C.Ks A j) :
    0 < C.Wv A 2 ∧ (2 : ℝ) ^ (C.k - 1) * 2 ^ (C.k - 2) * C.Wv A 2 ≤ C.Yv A 1 := by
  have hk := C.k3
  have hK : ∀ j, 1 ≤ j → j ≤ C.k → 2 * C.Wv A (j - 1) < C.Wv A j := by
    intro j h1 h2; have := hpos j h1 h2; unfold Ks at this; linarith
  have hW0 : C.Wv A 0 = 0 := by simp [Wv]
  have hW1 : 0 < C.Wv A 1 := by have := hK 1 le_rfl (by omega); rw [hW0] at this; simpa using this
  have hWj : ∀ j, 2 ≤ j → j ≤ C.k → (2 : ℝ) ^ (j - 2) * C.Wv A 2 ≤ C.Wv A j ∧ 0 < C.Wv A j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
        intro _
        have := hK 2 (by norm_num) (by omega)
        simp only [show 2 - 1 = 1 by rfl] at this
        exact ⟨by simp, by linarith⟩
    | succ j hj ih =>
        intro hjk
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        have := hK (j + 1) (by omega) hjk
        simp only [Nat.add_sub_cancel] at this
        rw [show j + 1 - 2 = (j - 2) + 1 by omega, pow_succ]
        constructor <;> nlinarith
  have hWpos : ∀ j, 1 ≤ j → j ≤ C.k → 0 < C.Wv A j := by
    intro j h1 h2
    rcases Nat.lt_or_ge j 2 with h | h
    · rw [show j = 1 by omega]; exact hW1
    · exact (hWj j h h2).2
  have hY : ∀ j, 1 ≤ j → j ≤ C.k → C.Yv A j = C.Wv A j + 2 * C.Yv A (j + 1) := by
    intro j h1 _; simp only [Wv, show j ≠ 0 by omega, ite_false]; ring
  have hYk1 : C.Yv A (C.k + 1) = 0 := by simp [Yv]
  have hdesc : ∀ i, i ≤ C.k - 1 → (2 : ℝ) ^ i * C.Yv A C.k ≤ C.Yv A (C.k - i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hY (C.k - (i + 1)) (by omega) (by omega)
        rw [show C.k - (i + 1) + 1 = C.k - i by omega] at h2
        have h3 := hWpos (C.k - (i + 1)) (by omega) (by omega)
        rw [pow_succ]
        nlinarith
  have hYk : C.Yv A C.k = C.Wv A C.k := by
    have := hY C.k (by omega) le_rfl; rw [hYk1] at this; linarith
  have h1 := hdesc (C.k - 1) le_rfl
  rw [show C.k - (C.k - 1) = 1 by omega, hYk] at h1
  have h2 := (hWj C.k (by omega) le_rfl).1
  refine ⟨(hWj 2 le_rfl (by omega)).2, ?_⟩
  have hp : (0 : ℝ) ≤ 2 ^ (C.k - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hp]

lemma rep {j : ℕ} (h1 : 1 ≤ j) (hk : j ≤ C.k) : ∃ i : Fin p.n, C.τ i = j := by
  have hN := C.N_pos
  have hkk := C.k3
  have hM := C.M1
  have hfill : C.M * C.L < (p.n : ℕ) := C.fill
  have key : ∀ x, x < C.L → C.τ₀ x = j → ∃ i : Fin p.n, C.τ i = j := by
    intro x hx hτ
    have hMx : C.M * x < C.M * C.L := Nat.mul_lt_mul_of_pos_left hx (by omega)
    refine ⟨⟨C.M * x, lt_trans hMx hfill⟩, ?_⟩
    simp only [τ, hMx, ite_true, Nat.mul_div_cancel_left _ (show 0 < C.M by omega)]
    exact hτ
  have hL : C.L = 2 * C.N + C.k - 2 := rfl
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with h | h | h | h
  · exact key 0 (by omega) (by simp [τ₀, h])
  · exact key 1 (by omega) (by simp [τ₀, h, show 1 ≤ C.N from hN])
  · exact key (C.N + 1) (by omega) (by
      simp only [τ₀, show C.N + 1 ≠ 0 by omega, show ¬ C.N + 1 ≤ C.N by omega,
        show C.N + 1 ≤ 2 * C.N by omega, ite_false, ite_true, h])
  · exact key (2 * C.N + j - 3) (by omega) (by
      simp only [τ₀, show 2 * C.N + j - 3 ≠ 0 by omega, show ¬ 2 * C.N + j - 3 ≤ C.N by omega,
        show ¬ 2 * C.N + j - 3 ≤ 2 * C.N by omega, ite_false]
      omega)

lemma Ks_pos_of_sep {t : ℕ} (hU : 0 < C.U) (hs : Separates C.data (C.traj t)) {j : ℕ}
    (h1 : 1 ≤ j) (hk : j ≤ C.k) : 0 < C.Ks (C.A t) j := by
  obtain ⟨i, hi⟩ := C.rep h1 hk
  have := hs i
  simp only [data, hi] at this
  rw [score_traj C t h1 hk] at this
  exact pos_of_mul_pos_right this hU.le

lemma chain_time (hU : 0 < C.U) (t : ℕ) (hs : Separates C.data (C.traj t))
    (hpre : ∀ s < t, ¬ Separates C.data (C.traj s))
    (hh : 36 * C.N * ((t : ℝ) - 1) * Real.exp (-(C.U / 4)) ≤ 1) :
    (2 : ℝ) ^ (C.k - 1) * 2 ^ (C.k - 2) * (C.N * (5 / 12)) ≤ t := by
  have hk := C.k3
  have hN := C.N_pos
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      exact absurd hs (by
        simp only [traj, Function.iterate_zero, id]
        exact LongTails.Proofs.SeparatorLogisticGDFlow.zero_not_separates _)
    · exact h0
  obtain ⟨B, hB⟩ := C.track hU t ht hpre hh
  obtain ⟨hW2, hchain⟩ := C.chain_ineq (C.A t) fun j h1 h2 => C.Ks_pos_of_sep hU hs h1 h2
  have hY1 : C.Yv (C.A t) 1 = C.A t 1 := by simp [Yv, mlt, show 1 ≤ C.k by omega]
  have hW2e : C.Wv (C.A t) 2 = C.N * (C.A t 2 - 2 * C.A t 3) := by
    simp [Wv, Yv, mlt, show 2 ≤ C.k by omega, show 3 ≤ C.k by omega]; ring
  have hε : ((t : ℝ) - 1) * Real.exp (-(C.U / 4)) ≤ 1 / 36 := by
    have hN1 : (1 : ℝ) ≤ C.N := by exact_mod_cast hN
    have : 0 ≤ ((t : ℝ) - 1) * Real.exp (-(C.U / 4)) := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have := Real.exp_pos (-(C.U / 4)); nlinarith
    nlinarith
  have e2 := abs_le.1 (hB 2 (by norm_num) (by omega))
  have e3 := abs_le.1 (hB 3 (by norm_num) (by omega))
  have hNpos : (0 : ℝ) < C.N := by exact_mod_cast hN
  have hdiff : 0 < C.A t 2 - 2 * C.A t 3 := by
    rw [hW2e] at hW2; exact pos_of_mul_pos_right hW2 hNpos.le
  have hint : (1 : ℤ) ≤ B 2 - 2 * B 3 := by
    have : (0 : ℝ) < ((B 2 - 2 * B 3 : ℤ) : ℝ) := by push_cast; linarith
    have := (Int.cast_pos.1 this); omega
  have hint' : (1 : ℝ) ≤ (B 2 : ℝ) - 2 * B 3 := by exact_mod_cast hint
  have hdiff' : 5 / 12 ≤ C.A t 2 - 2 * C.A t 3 := by linarith
  have hA1 := (C.A_bounds t 1).2
  rw [hY1, hW2e] at hchain
  have hp : (0 : ℝ) ≤ 2 ^ (C.k - 1) * 2 ^ (C.k - 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff' hNpos.le) hp]

lemma no_separation (hU : 0 < C.U) (t : ℕ) (X : ℝ)
    (hX : X < (2 : ℝ) ^ (C.k - 1) * 2 ^ (C.k - 2) * (C.N * (5 / 12)))
    (hXh : 36 * C.N * X * Real.exp (-(C.U / 4)) ≤ 1) (ht : (t : ℝ) ≤ X) :
    ¬ Separates C.data (C.traj t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro hs
  have hpre : ∀ s < t, ¬ Separates C.data (C.traj s) :=
    fun s hs' => ih s hs' (le_trans (by exact_mod_cast hs'.le) ht)
  have hδ := Real.exp_pos (-(C.U / 4))
  have hN : (0 : ℝ) ≤ C.N := by positivity
  have hh : 36 * C.N * ((t : ℝ) - 1) * Real.exp (-(C.U / 4)) ≤ 1 := by
    have : 36 * C.N * ((t : ℝ) - 1) * Real.exp (-(C.U / 4)) ≤
        36 * C.N * X * Real.exp (-(C.U / 4)) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (t : ℝ) - 1 ≤ X) (by positivity : (0:ℝ) ≤ 36 * C.N)
      nlinarith
    linarith
  have := C.chain_time hU t hs hpre hh
  linarith

lemma inner_vec (f : ℕ → ℝ) {j : ℕ} (h1 : 1 ≤ j) (hk : j ≤ C.k) :
    ⟪(cvec f : Point p), C.vec j⟫ = C.ρ * f (j - 1) - (if 2 ≤ j then 2 * C.ρ * f (j - 2) else 0) := by
  have hd := C.kd
  rw [vec, inner_cvec]
  have : ∀ m ∈ Finset.range p.d, f m * C.vecCoord j m =
      f m * (if m + 1 = j then C.ρ else 0) - f m * (if m + 2 = j then 2 * C.ρ else 0) := by
    intro m _
    simp only [vecCoord, show j ≠ 0 by omega, ite_false, chainCoord]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, sum_shift, sum_shift,
    ite_eq_left ⟨h1, by omega⟩]
  by_cases hj : 2 ≤ j
  · rw [ite_eq_left ⟨hj, by omega⟩, ite_eq_left hj]; ring
  · rw [ite_eq_right (by omega), ite_eq_right hj]; ring

lemma inner_dummy (f : ℕ → ℝ) : ⟪(cvec f : Point p), C.vec 0⟫ = C.r * f C.k := by
  have hd := C.kd
  rw [vec, inner_cvec]
  have : ∀ m ∈ Finset.range p.d, f m * C.vecCoord 0 m = f m * (if m + 0 = C.k then C.r else 0) := by
    intro m _; simp [vecCoord]
  rw [Finset.sum_congr rfl this, sum_shift, ite_eq_left ⟨by omega, by omega⟩]
  simp; ring

lemma vec_eq_cvec (j : ℕ) : C.vec j = cvec (C.vecCoord j) := rfl

noncomputable def Q : ℝ := ∑ m ∈ Finset.range C.k, ((2 : ℝ) ^ (m + 1) - 1) ^ 2

noncomputable def ucoord (u : Point p) (m : ℕ) : ℝ := if h : m < p.d then u ⟨m, h⟩ else 0

lemma cvec_ucoord (u : Point p) : cvec (ucoord u) = u := by
  apply PiLp.ext; intro m; simp [cvec_apply, ucoord, m.isLt]

lemma dummy_rep : ∃ i : Fin p.n, C.τ i = 0 := by
  have hfill : C.M * C.L < (p.n : ℕ) := C.fill
  refine ⟨⟨C.M * C.L, hfill⟩, ?_⟩
  simp [τ]

lemma tau_le (i : ℕ) : C.τ i ≤ C.k := by
  have hk := C.k3
  simp only [τ]
  split_ifs with h
  · have hx : i / C.M < C.L := Nat.div_lt_of_lt_mul h
    simp only [L] at hx
    simp only [τ₀]; split_ifs <;> omega
  · omega

structure Geometry (C : Chain p) : Prop where
  γpos : 0 < p.γ
  ρpos : 0 < C.ρ
  ρR : 5 * C.ρ ^ 2 = p.R ^ 2
  rpos : 0 < C.r
  rR : C.r ≤ p.R
  R0 : 0 ≤ p.R
  hQ : C.Q / C.ρ ^ 2 + 1 / C.r ^ 2 = 1 / p.γ ^ 2

lemma norm_vec {j : ℕ} (G : C.Geometry) (h1 : 1 ≤ j) (hk : j ≤ C.k) : ‖C.vec j‖ ≤ p.R := by
  have h := C.inner_vec (C.vecCoord j) h1 hk
  rw [← vec_eq_cvec, real_inner_self_eq_norm_sq] at h
  simp only [vecCoord, show j ≠ 0 by omega, ite_false, chainCoord] at h
  have h2 : ‖C.vec j‖ ^ 2 ≤ p.R ^ 2 := by
    rw [h]
    by_cases hj : 2 ≤ j
    · simp only [show j - 1 + 1 = j by omega, show j - 1 + 2 ≠ j by omega, show j - 2 + 1 ≠ j by omega,
        show j - 2 + 2 = j by omega, hj, ite_true, ite_false]
      nlinarith [G.ρR]
    · simp only [show j - 1 + 1 = j by omega, show j - 1 + 2 ≠ j by omega, hj, ite_true, ite_false]
      nlinarith [G.ρR, sq_nonneg C.ρ]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) G.R0 two_ne_zero).1 h2

lemma norm_vec2 (G : C.Geometry) : ‖C.vec 2‖ = p.R := by
  have hk := C.k3
  have h := C.inner_vec (C.vecCoord 2) (j := 2) (by norm_num) (by omega)
  rw [← vec_eq_cvec, real_inner_self_eq_norm_sq] at h
  simp [vecCoord, chainCoord] at h
  have h2 : ‖C.vec 2‖ ^ 2 = p.R ^ 2 := by rw [h]; nlinarith [G.ρR]
  exact (pow_left_inj₀ (norm_nonneg _) G.R0 two_ne_zero).1 h2

lemma norm_vec0 (G : C.Geometry) : ‖C.vec 0‖ ≤ p.R := by
  have h := C.inner_dummy (C.vecCoord 0)
  rw [← vec_eq_cvec, real_inner_self_eq_norm_sq] at h
  simp [vecCoord] at h
  have h2 : ‖C.vec 0‖ ^ 2 ≤ p.R ^ 2 := by
    rw [h]; nlinarith [G.rR, G.rpos]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) G.R0 two_ne_zero).1 h2

lemma radius_data (G : C.Geometry) : radius C.data = p.R := by
  unfold radius
  have hk := C.k3
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    simp only [data]
    by_cases h0 : C.τ i = 0
    · rw [h0]; exact C.norm_vec0 G
    · exact C.norm_vec G (by omega) (C.tau_le i)
  · obtain ⟨i, hi⟩ := C.rep (j := 2) (by norm_num) (by omega)
    refine le_trans ?_ (le_ciSup (f := fun j => ‖C.data j‖) (Set.finite_range _).bddAbove i)
    simp only [data, hi, C.norm_vec2 G, le_refl]

noncomputable def gcoord (m : ℕ) : ℝ :=
  if m < C.k then (2 : ℝ) ^ (m + 1) - 1 else if m = C.k then C.ρ / C.r else 0

lemma inner_g_chain {j : ℕ} (h1 : 1 ≤ j) (hk : j ≤ C.k) : ⟪(cvec C.gcoord : Point p), C.vec j⟫ = C.ρ := by
  rw [inner_vec _ _ h1 hk]
  simp only [gcoord, show j - 1 < C.k by omega, ite_true]
  by_cases hj : 2 ≤ j
  · simp only [hj, show j - 2 < C.k by omega, ite_true]
    rw [show j - 1 = (j - 2) + 1 by omega, pow_succ]; ring
  · simp only [hj, ite_false, show j - 1 = 0 by omega]; ring

lemma inner_g_dummy (G : C.Geometry) : ⟪(cvec C.gcoord : Point p), C.vec 0⟫ = C.ρ := by
  rw [inner_dummy]
  simp only [gcoord, lt_irrefl, ite_false, ite_true]
  field_simp [G.rpos.ne']

lemma norm_g_sq (G : C.Geometry) : ‖(cvec C.gcoord : Point p)‖ ^ 2 = C.ρ ^ 2 / p.γ ^ 2 := by
  have hd := C.kd
  rw [← real_inner_self_eq_norm_sq, inner_cvec,
    ← Finset.sum_range_add_sum_Ico _ (show C.k + 1 ≤ p.d by omega), Finset.sum_range_succ]
  have hz : ∑ m ∈ Finset.Ico (C.k + 1) p.d, C.gcoord m * C.gcoord m = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_Ico] at hm
    simp [gcoord, show ¬ m < C.k by omega, show m ≠ C.k by omega]
  have hk : ∑ m ∈ Finset.range C.k, C.gcoord m * C.gcoord m = C.Q := by
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_range] at hm
    simp only [gcoord, hm, ite_true]; ring
  rw [hz, hk]
  simp only [gcoord, lt_irrefl, ite_false, ite_true, add_zero]
  have hQ := G.hQ
  have hρ := G.ρpos; have hr := G.rpos; have hγ := G.γpos
  field_simp at hQ ⊢
  nlinarith [hQ]

lemma inner_u_le (G : C.Geometry) (u : Point p) (hu : ‖u‖ = 1) :
    ⨅ i, ⟪u, C.data i⟫ ≤ p.γ := by
  have hk := C.k3
  have hd := C.kd
  set μ := ⨅ i, ⟪u, C.data i⟫
  have hb : BddBelow (Set.range fun i => ⟪u, C.data i⟫) := (Set.finite_range _).bddBelow
  have hμj : ∀ j, 1 ≤ j → j ≤ C.k → μ ≤ ⟪u, C.vec j⟫ := by
    intro j h1 h2
    obtain ⟨i, hi⟩ := C.rep h1 h2
    have := ciInf_le hb i
    rwa [show C.data i = C.vec j by simp [data, hi]] at this
  have hμ0 : μ ≤ ⟪u, C.vec 0⟫ := by
    obtain ⟨i, hi⟩ := C.dummy_rep
    have := ciInf_le hb i
    rwa [show C.data i = C.vec 0 by simp [data, hi]] at this
  by_cases hμ : μ ≤ 0
  · exact hμ.trans G.γpos.le
  push Not at hμ
  have hρ := G.ρpos
  rw [← cvec_ucoord u] at hμj hμ0 hu
  set uc := ucoord u
  have hlow : ∀ m, m < C.k → μ / C.ρ * ((2 : ℝ) ^ (m + 1) - 1) ≤ uc m := by
    intro m
    induction m with
    | zero =>
        intro _
        have := hμj 1 le_rfl (by omega)
        rw [inner_vec _ _ le_rfl (by omega)] at this
        simp at this
        rw [div_mul_eq_mul_div, div_le_iff₀ hρ]; norm_num; linarith
    | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have := hμj (m + 2) (by omega) (by omega)
        rw [inner_vec _ _ (by omega) (by omega)] at this
        simp only [show 2 ≤ m + 2 by omega, ite_true, show m + 2 - 1 = m + 1 by omega,
          show m + 2 - 2 = m by omega] at this
        have h2 : μ / C.ρ + 2 * uc m ≤ uc (m + 1) := by
          rw [div_add' _ _ _ hρ.ne', div_le_iff₀ hρ]; linarith
        rw [pow_succ]
        nlinarith
  have hlowk : μ / C.r ≤ uc C.k := by
    rw [inner_dummy] at hμ0
    rw [div_le_iff₀ G.rpos]; linarith
  have hsum : C.Q * (μ / C.ρ) ^ 2 + (μ / C.r) ^ 2 ≤ 1 := by
    have h1 : ‖(cvec uc : Point p)‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [← real_inner_self_eq_norm_sq, inner_cvec] at h1
    have hsub : ∑ m ∈ Finset.range (C.k + 1), uc m * uc m ≤
        ∑ m ∈ Finset.range p.d, uc m * uc m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun m _ _ => mul_self_nonneg _
    rw [Finset.sum_range_succ] at hsub
    have hterm : C.Q * (μ / C.ρ) ^ 2 ≤ ∑ m ∈ Finset.range C.k, uc m * uc m := by
      rw [Q, Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [Finset.mem_range] at hm
      have h := hlow m hm
      have h0 : 0 ≤ μ / C.ρ * ((2 : ℝ) ^ (m + 1) - 1) := by
        have : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
        have : 0 ≤ μ / C.ρ := by positivity
        nlinarith
      nlinarith
    have hk2 : (μ / C.r) ^ 2 ≤ uc C.k * uc C.k := by
      have : 0 ≤ μ / C.r := by have := G.rpos; positivity
      nlinarith
    linarith
  have hQ := G.hQ
  have hγ := G.γpos
  have : μ ^ 2 * (1 / p.γ ^ 2) ≤ 1 := by
    rw [← hQ]
    have e : μ ^ 2 * (C.Q / C.ρ ^ 2 + 1 / C.r ^ 2) = C.Q * (μ / C.ρ) ^ 2 + (μ / C.r) ^ 2 := by
      field_simp
    rw [e]; exact hsum
  rw [mul_one_div, div_le_one (by positivity)] at this
  nlinarith

lemma margin_data (G : C.Geometry) : margin C.data = p.γ := by
  unfold margin
  have hρ := G.ρpos; have hγ := G.γpos
  have hng : ‖(cvec C.gcoord : Point p)‖ = C.ρ / p.γ := by
    have := C.norm_g_sq G
    rw [← div_pow] at this
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  set ustar : Point p := (p.γ / C.ρ) • cvec C.gcoord
  have hu : ‖ustar‖ = 1 := by
    simp only [ustar, norm_smul, hng, Real.norm_eq_abs, abs_of_pos (div_pos hγ hρ)]
    field_simp
  have hne : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨ustar, hu⟩⟩
  apply le_antisymm
  · exact ciSup_le fun u => C.inner_u_le G u.val u.property
  · have hbdd : BddAbove (Set.range fun u : {u : Point p // ‖u‖ = 1} => ⨅ i, ⟪u.val, C.data i⟫) :=
      ⟨p.γ, by rintro _ ⟨u, rfl⟩; exact C.inner_u_le G u.val u.property⟩
    refine le_ciSup_of_le hbdd ⟨ustar, hu⟩ (le_ciInf fun i => ?_)
    simp only [ustar, real_inner_smul_left, data]
    have : ⟪(cvec C.gcoord : Point p), C.vec (C.τ i)⟫ = C.ρ := by
      by_cases h0 : C.τ i = 0
      · rw [h0]; exact C.inner_g_dummy G
      · exact C.inner_g_chain (by omega) (C.tau_le i)
    rw [this]; field_simp; rfl

end Chain

noncomputable def Qf (k : ℕ) : ℝ := ∑ m ∈ Finset.range k, ((2 : ℝ) ^ (m + 1) - 1) ^ 2

lemma Qf_le (k : ℕ) : Qf k ≤ 4 ^ (k + 1) / 3 := by
  induction k with
  | zero => simp [Qf]; norm_num
  | succ k ih =>
      rw [Qf, Finset.sum_range_succ, ← Qf]
      have h1 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      have h4 : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 ^ (k + 1) := by
        rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
      have : ((2 : ℝ) ^ (k + 1) - 1) ^ 2 ≤ 4 ^ (k + 1) := by nlinarith
      rw [pow_succ (4 : ℝ) (k + 1)]
      linarith

lemma Qf_nonneg (k : ℕ) : 0 ≤ Qf k := Finset.sum_nonneg fun _ _ => sq_nonneg _

noncomputable def cc (p : Params) : ℝ := p.R ^ 2 / p.γ ^ 2

noncomputable def MM (p : Params) : ℕ := max 1 ⌈60 * p.n * Real.log (p.n * cc p) / (p.η * p.R ^ 2)⌉₊

noncomputable def nn (p : Params) : ℕ := (p.n : ℕ) / MM p

structure BigGate (p : Params) : Prop where
  γpos : 0 < p.γ
  ηpos : 0 < p.η
  R0 : 0 ≤ p.R
  c1 : 1024 * p.γ ^ 2 ≤ p.R ^ 2
  cd : p.R ^ 2 ≤ 4 ^ (p.d : ℕ) * p.γ ^ 2
  cm : p.R ^ 2 ≤ 2 ^ nn p * p.γ ^ 2

namespace BigGate

variable (h : BigGate p)
include h

noncomputable def lg (p : Params) : ℕ := Nat.log 4 ⌊cc p⌋₊

lemma c_ge : 1024 ≤ cc p := by
  unfold cc; rw [le_div_iff₀ (by have := h.γpos; positivity)]; exact h.c1

lemma floor_ge : 1024 ≤ ⌊cc p⌋₊ := Nat.le_floor (by exact_mod_cast h.c_ge)

lemma lg_ge : 5 ≤ lg p :=
  Nat.le_log_of_pow_le (by norm_num) (by have := h.floor_ge; norm_num; omega)

lemma floor_le_d : ⌊cc p⌋₊ ≤ 4 ^ (p.d : ℕ) := by
  have : (⌊cc p⌋₊ : ℝ) ≤ 4 ^ (p.d : ℕ) := by
    refine (Nat.floor_le (by linarith [h.c_ge])).trans ?_
    unfold cc; rw [div_le_iff₀ (by have := h.γpos; positivity)]; exact h.cd
  exact_mod_cast this

lemma floor_le_n : ⌊cc p⌋₊ ≤ 2 ^ nn p := by
  have : (⌊cc p⌋₊ : ℝ) ≤ 2 ^ nn p := by
    refine (Nat.floor_le (by linarith [h.c_ge])).trans ?_
    unfold cc; rw [div_le_iff₀ (by have := h.γpos; positivity)]; exact h.cm
  exact_mod_cast this

lemma lg_le_d : lg p ≤ p.d := by
  have := Nat.log_lt_of_lt_pow (b := 4) (x := (p.d : ℕ) + 1) (y := ⌊cc p⌋₊) (by have := h.floor_ge; omega)
    (lt_of_le_of_lt h.floor_le_d (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  unfold lg; omega

lemma lg_le_n : 2 * lg p ≤ nn p := by
  have h1 : 4 ^ lg p ≤ ⌊cc p⌋₊ := Nat.pow_log_le_self 4 (by have := h.floor_ge; omega)
  have h2 : 2 ^ (2 * lg p) ≤ 2 ^ nn p := by
    rw [pow_mul]; norm_num; exact h1.trans h.floor_le_n
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

lemma pow_lg_le : (4 : ℝ) ^ lg p ≤ cc p := by
  have h1 : 4 ^ lg p ≤ ⌊cc p⌋₊ := Nat.pow_log_le_self 4 (by have := h.floor_ge; omega)
  have : ((4 ^ lg p : ℕ) : ℝ) ≤ cc p := (Nat.cast_le.2 h1).trans (Nat.floor_le (by linarith [h.c_ge]))
  exact_mod_cast this

omit h in
lemma lt_pow_lg : cc p < (4 : ℝ) ^ (lg p + 1) := by
  have h1 := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) ⌊cc p⌋₊
  have : cc p < (⌊cc p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊cc p⌋₊ + 1 : ℕ) : ℝ) ≤ ((4 ^ (lg p + 1) : ℕ) : ℝ) := Nat.cast_le.2 h1
  push_cast at h2
  linarith

noncomputable def kk (p : Params) : ℕ := lg p - 2

noncomputable def NN (p : Params) : ℕ := 2 * ((nn p - kk p - 2) / 4) + 1

noncomputable def ρρ (p : Params) : ℝ := p.R / Real.sqrt 5

noncomputable def rr (p : Params) : ℝ :=
  ρρ p * p.γ / Real.sqrt (ρρ p ^ 2 - Qf (kk p) * p.γ ^ 2)

omit h in
lemma MM_pos : 1 ≤ MM p := le_max_left _ _

omit h in
lemma nn_le : nn p ≤ p.n := Nat.div_le_self _ _

lemma NN_ge : nn p ≤ 8 * NN p := by
  have := h.lg_le_n; have := h.lg_ge
  unfold NN kk; omega

lemma NN_le : NN p ≤ p.n := by
  have := h.lg_le_n; have := h.lg_ge; have := (nn_le (p := p))
  unfold NN kk; omega

noncomputable def chain : Chain p where
  k := kk p
  N := NN p
  M := MM p
  ρ := ρρ p
  r := rr p
  k3 := by have := h.lg_ge; unfold kk; omega
  kd := by have := h.lg_le_d; have := h.lg_ge; unfold kk; omega
  Nodd := by unfold NN; omega
  M1 := (MM_pos (p := p))
  fill := by
    have := h.lg_le_n; have := h.lg_ge
    have h1 : 2 * NN p + kk p - 2 < nn p := by unfold NN kk; omega
    calc MM p * (2 * NN p + kk p - 2) < MM p * nn p :=
          Nat.mul_lt_mul_of_pos_left h1 (by have := (MM_pos (p := p)); omega)
      _ ≤ p.n := Nat.mul_div_le _ _

lemma R_pos : 0 < p.R := by
  have := h.γpos
  have h2 : 0 < p.R ^ 2 := by nlinarith [h.c1]
  rcases h.R0.lt_or_eq with h3 | h3
  · exact h3
  · rw [← h3] at h2; norm_num at h2

omit h in
lemma ρ_sq : ρρ p ^ 2 = p.R ^ 2 / 5 := by
  unfold ρρ; rw [div_pow, Real.sq_sqrt (by norm_num)]

lemma Q_small : Qf (kk p) * p.γ ^ 2 ≤ p.R ^ 2 / 12 := by
  have hq := Qf_le (kk p)
  have hk : kk p + 1 + 1 = lg p := by have := h.lg_ge; unfold kk; omega
  have h4 : (4 : ℝ) ^ (kk p + 1) * 4 ≤ cc p := by
    rw [← pow_succ, hk]; exact h.pow_lg_le
  have hγ := h.γpos
  have hc : cc p * p.γ ^ 2 = p.R ^ 2 := by unfold cc; field_simp
  have : Qf (kk p) ≤ cc p / 12 := by linarith
  nlinarith [sq_nonneg p.γ]

lemma gap_pos : 0 < ρρ p ^ 2 - Qf (kk p) * p.γ ^ 2 := by
  rw [BigGate.ρ_sq (p := p)]; have := h.Q_small; have := h.R_pos; nlinarith

lemma geometry : (h.chain).Geometry where
  γpos := h.γpos
  ρpos := by unfold chain ρρ; simp only; have := h.R_pos; positivity
  ρR := by unfold chain; simp only; rw [BigGate.ρ_sq (p := p)]; ring
  rpos := by
    unfold chain rr; simp only
    have := h.gap_pos; have := h.R_pos; have := h.γpos
    have : 0 < ρρ p := by unfold ρρ; positivity
    positivity
  rR := by
    unfold chain rr; simp only
    have hg := h.gap_pos; have hR := h.R_pos; have hγ := h.γpos
    have hρ : 0 < ρρ p := by unfold ρρ; positivity
    rw [div_le_iff₀ (Real.sqrt_pos.2 hg)]
    have hsq : (ρρ p * p.γ) ^ 2 ≤ (p.R * Real.sqrt (ρρ p ^ 2 - Qf (kk p) * p.γ ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hg.le, BigGate.ρ_sq (p := p)]
      have := h.Q_small
      have hc : 1024 * p.γ ^ 2 ≤ p.R ^ 2 := h.c1
      nlinarith [sq_nonneg p.γ, sq_nonneg p.R]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  R0 := h.R0
  hQ := by
    unfold chain rr Chain.Q; simp only
    have hg := h.gap_pos; have hγ := h.γpos
    have hρ : 0 < ρρ p := by unfold ρρ; have := h.R_pos; positivity
    rw [div_pow, mul_pow, Real.sq_sqrt hg.le, ← Qf]
    field_simp
    ring

lemma U_eq : (h.chain).U = p.η * MM p * p.R ^ 2 / (5 * p.n) := by
  unfold Chain.U chain; simp only; rw [BigGate.ρ_sq (p := p)]; field_simp

lemma MM_ge : 60 * p.n * Real.log (p.n * cc p) ≤ p.η * MM p * p.R ^ 2 := by
  have hR := h.R_pos
  have hpos : 0 < p.η * p.R ^ 2 := by have := h.ηpos; positivity
  have h1 : 60 * p.n * Real.log (p.n * cc p) / (p.η * p.R ^ 2) ≤ MM p := by
    unfold MM
    push_cast
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  rw [div_le_iff₀ hpos] at h1
  linarith

lemma horizon_ok (X : ℝ) (hX0 : 0 ≤ X) (hX : X ≤ p.n * cc p / 2 ^ 14) :
    36 * (h.chain).N * X * Real.exp (-((h.chain).U / 4)) ≤ 1 := by
  have hn : (1 : ℝ) ≤ p.n := by exact_mod_cast p.n.pos
  have hc := h.c_ge
  have hnc : 1 ≤ (p.n : ℝ) * cc p := by nlinarith
  have hU : 3 * Real.log (p.n * cc p) ≤ (h.chain).U / 4 := by
    rw [h.U_eq]
    have := h.MM_ge
    have hpos : (0 : ℝ) < p.n := by linarith
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), le_div_iff₀ (by positivity)]
    nlinarith
  have he : ((p.n : ℝ) * cc p) ^ 3 ≤ Real.exp ((h.chain).U / 4) := by
    calc ((p.n : ℝ) * cc p) ^ 3 = Real.exp (3 * Real.log (p.n * cc p)) := by
          rw [show (3 : ℝ) * Real.log (p.n * cc p) = Real.log ((p.n * cc p) ^ 3) by
            rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.2 hU
  have hN : ((h.chain).N : ℝ) ≤ p.n := by exact_mod_cast h.NN_le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  refine le_trans ?_ he
  have hN0 : (0 : ℝ) ≤ (h.chain).N := by positivity
  calc 36 * ((h.chain).N : ℝ) * X ≤ 36 * p.n * (p.n * cc p / 2 ^ 14) := by
        have := mul_le_mul hN hX hX0 (by linarith); nlinarith
    _ ≤ ((p.n : ℝ) * cc p) ^ 3 := by
        have h1 : (p.n : ℝ) ≤ p.n * cc p := by nlinarith
        have h2 : ((p.n : ℝ) * cc p) ^ 2 ≤ ((p.n : ℝ) * cc p) ^ 3 := by
          rw [pow_succ]; nlinarith [sq_nonneg ((p.n : ℝ) * cc p)]
        nlinarith

lemma time_ok : (nn p : ℝ) * cc p / 2 ^ 14 <
    (2 : ℝ) ^ ((h.chain).k - 1) * 2 ^ ((h.chain).k - 2) * ((h.chain).N * (5 / 12)) := by
  have hk : (h.chain).k = kk p := rfl
  have hk3 : 3 ≤ kk p := by have := h.lg_ge; unfold kk; omega
  have hpow : (2 : ℝ) ^ (kk p - 1) * 2 ^ (kk p - 2) * 8 = 4 ^ (kk p) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show (8 : ℝ) = 2 ^ 3 by norm_num,
      ← pow_add, ← pow_add]
    congr 1; omega
  have hlt : cc p < 4 ^ (kk p) * 64 := by
    have := BigGate.lt_pow_lg (p := p)
    rw [show lg p + 1 = kk p + 3 by have := h.lg_ge; unfold kk; omega, pow_add] at this
    norm_num at this; linarith
  have hN : (nn p : ℝ) ≤ 8 * (h.chain).N := by exact_mod_cast h.NN_ge
  have hn : (0 : ℝ) < nn p := by
    have := h.lg_le_n; have := h.lg_ge; exact_mod_cast (show 0 < nn p by omega)
  rw [hk]
  have h4 : (0 : ℝ) < 4 ^ kk p := by positivity
  have hc : 0 < cc p := by linarith [h.c_ge]
  nlinarith [mul_lt_mul_of_pos_left hlt hn]

end BigGate

lemma nonConvergence :
    NonConvergence spec (fun p _ =>
      let c := p.R ^ 2 / p.γ ^ 2
      let m := (p.n : ℕ) / max 1 ⌈60 * p.n * Real.log (p.n * c) / (p.η * p.R ^ 2)⌉₊
      if 1024 ≤ c ∧ c ≤ 4 ^ (p.d : ℕ) ∧ c ≤ 2 ^ m then ⌊m * c / 2 ^ 14⌋₊ else 0) := by
  intro p hv A hA b hb
  change A = gd p at hA
  subst hA
  obtain ⟨hγ, hη, ⟨z0⟩⟩ := hv
  have hb0 := hb ⟨0, by show 0 < 1; norm_num⟩
  change b ⟨0, _⟩ ≤ (if 1024 ≤ cc p ∧ cc p ≤ 4 ^ (p.d : ℕ) ∧ cc p ≤ 2 ^ nn p then
    ⌊(nn p : ℝ) * cc p / 2 ^ 14⌋₊ else 0) at hb0
  have hγ2 : 0 < p.γ ^ 2 := by positivity
  by_cases hg : 1024 ≤ cc p ∧ cc p ≤ 4 ^ (p.d : ℕ) ∧ cc p ≤ 2 ^ nn p
  · obtain ⟨g1, g2, g3⟩ := hg
    have h : BigGate p :=
      { γpos := hγ, ηpos := hη,
        R0 := LongTails.Proofs.SeparatorLogisticGDFlow.R_nonneg_of_instance z0,
        c1 := by unfold cc at g1; rwa [le_div_iff₀ hγ2] at g1
        cd := by unfold cc at g2; rwa [div_le_iff₀ hγ2] at g2
        cm := by unfold cc at g3; rwa [div_le_iff₀ hγ2] at g3 }
    rw [ite_eq_left ⟨g1, g2, g3⟩] at hb0
    set C := h.chain
    have G := h.geometry
    let I : Instance p := ⟨C.data, C.margin_data G, C.radius_data G⟩
    refine ⟨I, LongTails.Proofs.SeparatorLogisticGDFlow.detOracle C.data, fun _ _ _ => rfl,
      LongTails.Proofs.SeparatorLogisticGDFlow.fails_of_iterate I b ?_⟩
    change ¬ Separates C.data (C.traj (b ⟨0, by show 0 < 1; norm_num⟩))
    have hU : 0 < C.U := by
      rw [h.U_eq]; have := h.R_pos; have : (1 : ℝ) ≤ MM p := by exact_mod_cast (BigGate.MM_pos (p := p))
      positivity
    have hc := h.c_ge
    have hX0 : (0 : ℝ) ≤ nn p * cc p / 2 ^ 14 := by positivity
    have hXn : (nn p : ℝ) * cc p / 2 ^ 14 ≤ p.n * cc p / 2 ^ 14 := by
      have : (nn p : ℝ) ≤ p.n := by exact_mod_cast (BigGate.nn_le (p := p))
      gcongr
    refine C.no_separation hU _ (nn p * cc p / 2 ^ 14) h.time_ok
      (h.horizon_ok _ hX0 hXn) ?_
    exact (Nat.le_floor_iff hX0).1 hb0
  · rw [ite_eq_right hg] at hb0
    refine ⟨z0, LongTails.Proofs.SeparatorLogisticGDFlow.detOracle z0.val, fun _ _ _ => rfl,
      LongTails.Proofs.SeparatorLogisticGDFlow.fails_of_iterate z0 b ?_⟩
    change ¬ Separates z0.val ((step z0.val)^[b ⟨0, by show 0 < 1; norm_num⟩] 0)
    rw [Nat.le_zero.1 hb0]
    exact LongTails.Proofs.SeparatorLogisticGDFlow.zero_not_separates _

end LongTails.Proofs.SeparatorLogisticGDChain
