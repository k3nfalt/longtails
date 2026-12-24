import LongTails.Setups.SeparableLogisticStepPolicy
import LongTails.Proofs.Execution

open LongTails.Setups.SeparableLogisticStepPolicy
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticTelescopingChain

structure Tail (S : ℕ → ℕ) (k : ℕ) : Prop where
  anti : ∀ j, S (j + 1) ≤ S j
  top : S (k + 1) = 0
  pos : ∀ j, j ≤ k → S (j + 1) < S j

def lev (S : ℕ → ℕ) (k x : ℕ) : ℕ := Nat.findGreatest (fun j => x < S j) k

lemma anti_le {S : ℕ → ℕ} {k : ℕ} (h : Tail S k) {i j : ℕ} (hij : i ≤ j) : S j ≤ S i :=
  antitone_nat_of_succ_le h.anti hij

lemma lev_le (S : ℕ → ℕ) (k x : ℕ) : lev S k x ≤ k := Nat.findGreatest_le k

lemma lev_eq {S : ℕ → ℕ} {k : ℕ} (h : Tail S k) {j x : ℕ} (hj : j ≤ k) (h1 : S (j + 1) ≤ x)
    (h2 : x < S j) : lev S k x = j := by
  unfold lev
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hj, fun _ => h2, fun n hn _ => ?_⟩
  have := anti_le h (show j + 1 ≤ n by omega)
  omega

lemma lev_spec {S : ℕ → ℕ} {k : ℕ} (h : Tail S k) {x : ℕ} (hx : x < S 0) :
    x < S (lev S k x) ∧ S (lev S k x + 1) ≤ x := by
  have h1 : x < S (lev S k x) :=
    Nat.findGreatest_spec (P := fun j => x < S j) (Nat.zero_le k) hx
  refine ⟨h1, ?_⟩
  by_cases hk : lev S k x + 1 ≤ k
  · exact not_lt.1 (Nat.findGreatest_is_greatest (P := fun j => x < S j) (Nat.lt_succ_self _) hk)
  · have : lev S k x = k := le_antisymm (lev_le S k x) (by omega)
    rw [this, h.top]; exact Nat.zero_le _

lemma le_lev {S : ℕ → ℕ} {k : ℕ} {t x : ℕ} (ht : t ≤ k) (hx : x < S t) : t ≤ lev S k x :=
  Nat.le_findGreatest ht hx

noncomputable def up (S : ℕ → ℕ) (g : ℝ) (j : ℕ) : ℝ := g * S j / ((S j : ℝ) - S (j + 1))

noncomputable def dn (S : ℕ → ℕ) (g : ℝ) (j : ℕ) : ℝ := g * S (j + 1) / ((S j : ℝ) - S (j + 1))

noncomputable def entry (S : ℕ → ℕ) (k c : ℕ) (g R : ℝ) (i m : ℕ) : ℝ :=
  if i < c * S 0 then
    (if m = lev S k (i / c) then up S g (lev S k (i / c)) else 0) +
      (if m = lev S k (i / c) + 1 then -dn S g (lev S k (i / c)) else 0)
  else if m = 0 then R else 0

lemma gap_pos {S : ℕ → ℕ} {k : ℕ} (h : Tail S k) {j : ℕ} (hj : j ≤ k) :
    (0 : ℝ) < (S j : ℝ) - S (j + 1) := by
  have := h.pos j hj
  have : (S (j + 1) : ℝ) < S j := by exact_mod_cast this
  linarith

lemma up_sub_dn {S : ℕ → ℕ} {k : ℕ} (h : Tail S k) (g : ℝ) {j : ℕ} (hj : j ≤ k) :
    up S g j - dn S g j = g := by
  have := (gap_pos h hj).ne'
  unfold up dn
  field_simp

lemma dn_top {S : ℕ → ℕ} {k : ℕ} (h : Tail S k) (g : ℝ) : dn S g k = 0 := by
  simp [dn, h.top]

lemma entry_block {S : ℕ → ℕ} {k c : ℕ} (h : Tail S k) (hc : 0 < c) (g R : ℝ) {t i : ℕ}
    (ht : t ≤ k) (h1 : c * S (t + 1) ≤ i) (h2 : i < c * S t) (m : ℕ) :
    entry S k c g R i m = (if m = t then up S g t else 0) + (if m = t + 1 then -dn S g t else 0) := by
  have h0 : i < c * S 0 := h2.trans_le (Nat.mul_le_mul_left _ (anti_le h (Nat.zero_le t)))
  have hl : lev S k (i / c) = t :=
    lev_eq h ht ((Nat.le_div_iff_mul_le hc).2 (by rwa [Nat.mul_comm]))
      ((Nat.div_lt_iff_lt_mul hc).2 (by rwa [Nat.mul_comm]))
  simp only [entry, h0, hl, ite_true]

lemma prefix_sum {S : ℕ → ℕ} {k c : ℕ} (h : Tail S k) (hc : 0 < c) (g R : ℝ) (m : ℕ) :
    ∀ d, d ≤ k + 1 → ∑ i ∈ Finset.range (c * S (k + 1 - d)), entry S k c g R i m =
      if m = k + 1 - d then c * g * S (k + 1 - d) else 0 := by
  intro d
  induction d with
  | zero => intro _; simp [h.top]
  | succ d ih =>
    intro hd
    obtain ⟨t, ht⟩ : ∃ t, t = k - d := ⟨_, rfl⟩
    have e1 : k + 1 - (d + 1) = t := by omega
    have e2 : k + 1 - d = t + 1 := by omega
    have htk : t ≤ k := by omega
    have ih' := ih (by omega)
    rw [e2] at ih'
    rw [e1, ← Finset.sum_range_add_sum_Ico _ (Nat.mul_le_mul_left c (h.anti t)), ih',
      Finset.sum_congr rfl (fun i hi => entry_block h hc g R htk (Finset.mem_Ico.1 hi).1
        (Finset.mem_Ico.1 hi).2 m), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub (Nat.mul_le_mul_left c (h.anti t))]
    have hD := (gap_pos h htk).ne'
    push_cast
    unfold up dn
    by_cases a1 : m = t
    · simp only [a1, show t ≠ t + 1 by omega, ite_true, ite_false]
      field_simp
      ring
    · by_cases a2 : m = t + 1
      · simp only [a2, show t + 1 ≠ t by omega, ite_true, ite_false]
        field_simp
        ring
      · simp [a1, a2]

lemma column_sum {S : ℕ → ℕ} {k c N : ℕ} (h : Tail S k) (hc : 0 < c) (g R : ℝ)
    (hN : c * S 0 ≤ N) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range N, entry S k c g R i m = 0 := by
  rw [← Finset.sum_range_add_sum_Ico _ hN]
  have := prefix_sum h hc g R m (k + 1) le_rfl
  simp only [Nat.sub_self] at this
  simp only [this, show (m = 0) = False from eq_false (by omega), ↓reduceIte, zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  have : ¬ i < c * S 0 := not_lt.2 (Finset.mem_Ico.1 hi).1
  simp [entry, this, show m ≠ 0 by omega]

variable {p : Params} {S : ℕ → ℕ} {k c : ℕ} {g : ℝ}

def Low (t : ℕ) (w : Point p) : Prop := ∀ m : Fin p.d, t ≤ (m : ℕ) → w m = 0

lemma low_mono {t : ℕ} {w : Point p} (hw : Low t w) : Low (t + 1) w :=
  fun m hm => hw m (by omega)

noncomputable def exactOracle (D : Data p) : OracleTemplate.Oracle (Point p) (Point p × ℝ) where
  answer _ q _ := answer D q.2

lemma sum_one {k j : ℕ} (hj : j ≤ k) (F : ℝ → ℝ) (hF : F 0 = 0) (x : ℝ) :
    ∑ m ∈ Finset.range (k + 1), F (if m = j then x else 0) = F x := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hm; simp [hm, hF]
  · intro h; simp at h; omega

lemma sum_fin {d k : ℕ} (hd : k + 1 ≤ d) (f : ℕ → ℝ) (hf : ∀ m, k < m → f m = 0) :
    ∑ m : Fin d, f m = ∑ m ∈ Finset.range (k + 1), f m := by
  rw [Fin.sum_univ_eq_sum_range f d, ← Finset.sum_range_add_sum_Ico _ hd,
    Finset.sum_eq_zero (s := Finset.Ico (k + 1) d) (fun m hm => hf m (by simp at hm; omega)),
    add_zero]

noncomputable def dir (p : Params) (k : ℕ) : Point p :=
  WithLp.toLp 2 (fun m : Fin p.d => if (m : ℕ) ≤ k then (Real.sqrt (k + 1))⁻¹ else 0)

lemma norm_sq_eq (x : Point p) : ‖x‖ ^ 2 = ∑ m, (x m) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

lemma sqrt_succ (k : ℕ) : (Real.sqrt (k + 1))⁻¹ ^ 2 * (k + 1) = 1 := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

lemma dir_norm (hd : k + 1 ≤ p.d) : ‖dir p k‖ = 1 := by
  have h : ‖dir p k‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp only [dir, PiLp.toLp_apply]
    rw [sum_fin hd (fun m => (if m ≤ k then (Real.sqrt (k + 1))⁻¹ else 0) ^ 2)
      (fun m hm => by simp [show ¬ m ≤ k by omega])]
    rw [Finset.sum_congr rfl (g := fun _ => (Real.sqrt (k + 1))⁻¹ ^ 2)
      (fun m hm => by simp [show m ≤ k by simp at hm; omega])]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [sqrt_succ k]
  have := norm_nonneg (dir p k)
  nlinarith

noncomputable def row (p : Params) (S : ℕ → ℕ) (k c : ℕ) (g : ℝ) (i : ℕ) : Point p :=
  WithLp.toLp 2 (fun m : Fin p.d => entry S k c g p.R i m)

noncomputable def data (p : Params) (S : ℕ → ℕ) (k c : ℕ) (g : ℝ) : Data p :=
  ⟨fun i => row p S k c g i, fun _ => true⟩

lemma row_apply (i : ℕ) (m : Fin p.d) : row p S k c g i m = entry S k c g p.R i m := rfl

lemma signed_data : signed (data p S k c g) = fun i : Fin p.n => row p S k c g i := by
  funext i; simp [signed, data]

lemma inner_row (w : Point p) (i : ℕ) :
    ⟪w, row p S k c g i⟫ = ∑ m : Fin p.d, w m * entry S k c g p.R i m := by
  simp [row, PiLp.inner_apply, mul_comm]

lemma entry_hidden (h : Tail S k) (hc : 0 < c) {i m t : ℕ} (ht : t ≤ k) (hm : m < t)
    (hi : i < c * S t) : entry S k c g p.R i m = 0 := by
  have h0 : i < c * S 0 := hi.trans_le (Nat.mul_le_mul_left _ (anti_le h (Nat.zero_le t)))
  have hl : t ≤ lev S k (i / c) :=
    le_lev ht ((Nat.div_lt_iff_lt_mul hc).2 (by rwa [Nat.mul_comm]))
  simp [entry, h0, show m ≠ lev S k (i / c) by omega, show m ≠ lev S k (i / c) + 1 by omega]

lemma hidden_of_entry (h : Tail S k) (hc : 0 < c) {i m t : ℕ} (hm : t + 1 ≤ m)
    (he : entry S k c g p.R i m ≠ 0) : i < c * S t := by
  by_cases h0 : i < c * S 0
  · have hx : i / c < S 0 := (Nat.div_lt_iff_lt_mul hc).2 (by rwa [Nat.mul_comm])
    have hs := (lev_spec h hx).1
    have hl : t ≤ lev S k (i / c) := by
      by_contra hcon
      simp [entry, h0, show m ≠ lev S k (i / c) by omega,
        show m ≠ lev S k (i / c) + 1 by omega] at he
    have := (Nat.div_lt_iff_lt_mul hc).1 (hs.trans_le (anti_le h hl))
    rwa [Nat.mul_comm]
  · simp [entry, h0, show m ≠ 0 by omega] at he

lemma inner_hidden (h : Tail S k) (hc : 0 < c) {w : Point p} {i t : ℕ} (ht : t ≤ k)
    (hw : Low t w) (hi : i < c * S t) : ⟪w, row p S k c g i⟫ = 0 := by
  rw [inner_row]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : t ≤ (m : ℕ)
  · rw [hw m hm, zero_mul]
  · rw [entry_hidden h hc ht (by omega) hi, mul_zero]

lemma gradient_low (h : Tail S k) (hc : 0 < c) {w : Point p} {t : ℕ} (ht : t ≤ k)
    (hn : c * S 0 ≤ p.n) (hw : Low t w) : Low (t + 1) (gradient (data p S k c g) w) := by
  intro m hm
  have key : ∀ i : ℕ, Real.sigmoid (-⟪w, row p S k c g i⟫) * entry S k c g p.R i m =
      (1 / 2) * entry S k c g p.R i m := by
    intro i
    by_cases he : entry S k c g p.R i m = 0
    · simp [he]
    · rw [inner_hidden h hc ht hw (hidden_of_entry h hc hm he)]
      simp [Real.sigmoid_zero]
  have col := column_sum (N := p.n) h hc g p.R hn (m := m) (by omega)
  simp only [gradient, signed_data, PiLp.neg_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [row_apply]
  rw [Finset.sum_congr rfl (fun (i : Fin p.n) _ => key i), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun i => entry S k c g p.R i m) p.n, col]
  simp

lemma step_low (h : Tail S k) (hc : 0 < c) {w : Point p} {t : ℕ} (η : ℝ) (ht : t ≤ k)
    (hn : c * S 0 ≤ p.n) (hw : Low t w) :
    Low (t + 1) (w - η • gradient (data p S k c g) w) := by
  intro m hm
  simp [hw m (by omega), gradient_low h hc ht hn hw m hm]

lemma loss_lower (h : Tail S k) (hc : 0 < c) {w : Point p} {t : ℕ} (ht : t ≤ k)
    (hn : c * S 0 ≤ p.n) (hw : Low t w) :
    ((c * S t : ℕ) : ℝ) * Real.log 2 / p.n ≤ loss (data p S k c g) w := by
  have hM : c * S t ≤ p.n := (Nat.mul_le_mul_left _ (anti_le h (Nat.zero_le t))).trans hn
  unfold loss
  rw [signed_data]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.log (1 + Real.exp (-⟪w, row p S k c g i⟫))) p.n]
  calc ((c * S t : ℕ) : ℝ) * Real.log 2
      = ∑ i ∈ Finset.range (c * S t),
          Real.log (1 + Real.exp (-⟪w, row p S k c g i⟫)) := by
        rw [Finset.sum_congr rfl (g := fun _ => Real.log 2)]
        · simp
        · intro i hi
          rw [inner_hidden h hc ht hw (Finset.mem_range.1 hi)]
          norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM)
        (fun i _ _ => Real.log_nonneg (by linarith [Real.exp_pos (-⟪w, row p S k c g i⟫)]))

lemma sum_block {t : ℕ} (ht : t ≤ k) (F : ℝ → ℝ) (hF : F 0 = 0) (x y : ℝ)
    (hy : t = k → y = 0) :
    ∑ m ∈ Finset.range (k + 1), F ((if m = t then x else 0) + (if m = t + 1 then y else 0)) =
      F x + F y := by
  by_cases hk : t = k
  · rw [Finset.sum_eq_single t]
    · simp [hy hk, hF]
    · intro m hm hne
      simp only [Finset.mem_range] at hm
      simp [hne, show m ≠ t + 1 by omega, hF]
    · intro hn; simp at hn; omega
  · rw [Finset.sum_eq_add_of_mem t (t + 1) (by simp; omega) (by simp; omega) (by omega)]
    · simp
    · intro m _ hm
      simp [hm.1, hm.2, hF]

lemma lev_lt (h : Tail S k) (hc : 0 < c) {i : ℕ} (hi : i < c * S 0) :
    c * S (lev S k (i / c) + 1) ≤ i ∧ i < c * S (lev S k (i / c)) := by
  have hx : i / c < S 0 := (Nat.div_lt_iff_lt_mul hc).2 (by rwa [Nat.mul_comm])
  obtain ⟨h1, h2⟩ := lev_spec h hx
  refine ⟨?_, ?_⟩
  · have := (Nat.le_div_iff_mul_le hc).1 h2
    rwa [Nat.mul_comm]
  · have := (Nat.div_lt_iff_lt_mul hc).1 h1
    rwa [Nat.mul_comm]

lemma sum_entry (h : Tail S k) (hc : 0 < c) (i : ℕ) (F : ℝ → ℝ) (hF : F 0 = 0) :
    ∑ m ∈ Finset.range (k + 1), F (entry S k c g p.R i m) =
      if i < c * S 0 then F (up S g (lev S k (i / c))) + F (-dn S g (lev S k (i / c)))
      else F p.R := by
  by_cases h0 : i < c * S 0
  · obtain ⟨h1, h2⟩ := lev_lt h hc h0
    have hl := lev_le S k (i / c)
    simp only [h0, ite_true]
    rw [Finset.sum_congr rfl (fun m _ => congrArg F (entry_block h hc g p.R hl h1 h2 m))]
    exact sum_block hl F hF _ _ (fun e => by rw [e, dn_top h, neg_zero])
  · simp only [entry, h0, ite_false]
    exact sum_one (Nat.zero_le k) F hF _

lemma entry_zero_high (h : Tail S k) {i m : ℕ} (hm : k < m) :
    entry S k c g p.R i m = 0 := by
  by_cases h0 : i < c * S 0
  · have hl := lev_le S k (i / c)
    by_cases e : m = lev S k (i / c) + 1
    · have hk : lev S k (i / c) = k := by omega
      simp [entry, h0, e, hk, dn_top h]
    · simp [entry, h0, e, show m ≠ lev S k (i / c) by omega]
  · simp [entry, h0, show m ≠ 0 by omega]

lemma inner_dir (h : Tail S k) (hc : 0 < c) (hd : k + 1 ≤ p.d) (i : ℕ) :
    ⟪dir p k, row p S k c g i⟫ = (Real.sqrt (k + 1))⁻¹ * (if i < c * S 0 then g else p.R) := by
  rw [inner_row]
  simp only [dir, PiLp.toLp_apply]
  rw [sum_fin hd (fun m => (if m ≤ k then (Real.sqrt (k + 1))⁻¹ else 0) * entry S k c g p.R i m)
    (fun m hm => by simp [show ¬ m ≤ k by omega])]
  rw [Finset.sum_congr rfl (g := fun m => (Real.sqrt (k + 1))⁻¹ * entry S k c g p.R i m)
    (fun m hm => by simp [show m ≤ k by simp at hm; omega]), ← Finset.mul_sum]
  have := sum_entry (g := g) (p := p) h hc i id rfl
  simp only [id] at this
  rw [this]
  by_cases h0 : i < c * S 0
  · simp only [h0, ite_true]
    rw [← sub_eq_add_neg, up_sub_dn h g (lev_le S k (i / c))]
  · simp only [h0, ite_false]

lemma row_norm_sq (h : Tail S k) (hc : 0 < c) (hd : k + 1 ≤ p.d) (i : ℕ) :
    ‖row p S k c g i‖ ^ 2 =
      if i < c * S 0 then up S g (lev S k (i / c)) ^ 2 + (-dn S g (lev S k (i / c))) ^ 2
      else p.R ^ 2 := by
  rw [norm_sq_eq]
  simp only [row_apply]
  rw [sum_fin hd (fun m => entry S k c g p.R i m ^ 2)
    (fun m hm => by simp [entry_zero_high (g := g) (p := p) (i := i) h hm]),
    sum_entry h hc i (· ^ 2) (by simp)]

noncomputable def harm (S : ℕ → ℕ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), ((S i : ℝ))⁻¹

noncomputable def weight (S : ℕ → ℕ) (j : ℕ) : ℝ := ((S j : ℝ) - S (j + 1)) * harm S j

lemma harm_pos (h : Tail S k) {j : ℕ} (hj : j ≤ k) : 0 < harm S j := by
  unfold harm
  apply Finset.sum_pos
  · intro i hi
    have : S (i + 1) < S i := h.pos i (by simp at hi; omega)
    exact inv_pos.2 (by exact_mod_cast (by omega : 0 < S i))
  · simp

lemma weight_pos (h : Tail S k) {j : ℕ} (hj : j ≤ k) : 0 < weight S j :=
  mul_pos (gap_pos h hj) (harm_pos h hj)

lemma rep_block (h : Tail S k) (hc : 0 < c) {j : ℕ} (hj : j ≤ k) (m : ℕ) :
    entry S k c g p.R (c * S (j + 1)) m =
      (if m = j then up S g j else 0) + (if m = j + 1 then -dn S g j else 0) :=
  entry_block h hc g p.R hj le_rfl (Nat.mul_lt_mul_of_pos_left (h.pos j hj) hc) m

lemma certificate_coord (h : Tail S k) (hc : 0 < c) (m : ℕ) :
    ∑ j ∈ Finset.range (k + 1), weight S j * entry S k c g p.R (c * S (j + 1)) m =
      if m ≤ k then g else 0 := by
  have term : ∀ j ∈ Finset.range (k + 1), weight S j * entry S k c g p.R (c * S (j + 1)) m =
      (if m = j then g * S j * harm S j else 0) +
        (if m = j + 1 then -(g * S (j + 1) * harm S j) else 0) := by
    intro j hj
    have hjk : j ≤ k := by simp at hj; omega
    have hD := (gap_pos h hjk).ne'
    rw [rep_block h hc hjk]
    unfold weight up dn
    by_cases a1 : m = j
    · simp only [a1, show j ≠ j + 1 by omega, ite_true, ite_false, add_zero]
      field_simp
    · by_cases a2 : m = j + 1
      · simp only [a2, show j + 1 ≠ j by omega, ite_true, ite_false, zero_add]
        field_simp
      · simp [a1, a2]
  rw [Finset.sum_congr rfl term, Finset.sum_add_distrib, Finset.sum_ite_eq]
  have S0 : ∀ j, j ≤ k → (S j : ℝ) ≠ 0 := by
    intro j hj
    have := h.pos j hj
    exact_mod_cast (by omega : S j ≠ 0)
  rcases m with _ | l
  · have : ∀ j ∈ Finset.range (k + 1), (if 0 = j + 1 then -(g * S (j + 1) * harm S j) else 0)
        = (0 : ℝ) := fun j _ => by simp
    rw [Finset.sum_eq_zero this]
    simp only [Finset.mem_range, Nat.zero_lt_succ, ite_true, Nat.zero_le, add_zero]
    unfold harm
    simp only [zero_add, Finset.sum_range_one]
    field_simp [S0 0 (Nat.zero_le k)]
  · have e : ∀ j ∈ Finset.range (k + 1),
        (if l + 1 = j + 1 then -(g * S (j + 1) * harm S j) else 0) =
          (if l = j then -(g * S (l + 1) * harm S l) else (0 : ℝ)) := by
      intro j _
      by_cases a : l = j
      · simp [a]
      · simp [a]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
    by_cases hl : l + 1 ≤ k
    · simp only [Finset.mem_range, show l + 1 < k + 1 by omega, show l < k + 1 by omega,
        ite_true, hl]
      have hh : harm S (l + 1) = harm S l + ((S (l + 1) : ℝ))⁻¹ := by
        unfold harm; rw [Finset.sum_range_succ]
      rw [hh]
      field_simp [S0 (l + 1) hl]
      ring
    · by_cases hk : l = k
      · simp [hk, h.top]
      · simp [show ¬ l + 1 < k + 1 by omega, show ¬ l < k + 1 by omega, hl]

lemma certificate (h : Tail S k) (hc : 0 < c) :
    ∑ j ∈ Finset.range (k + 1), weight S j • row p S k c g (c * S (j + 1)) =
      (g * Real.sqrt (k + 1)) • dir p k := by
  ext m
  have hs : Real.sqrt (k + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, row_apply, dir]
  rw [certificate_coord h hc]
  split_ifs
  · field_simp
  · simp

lemma margin_data (h : Tail S k) (hc : 0 < c) (hd : k + 1 ≤ p.d) (hn : c * S 0 < p.n)
    (hg : 0 ≤ g) (hgR : g ≤ p.R) :
    margin (data p S k c g) = (Real.sqrt (k + 1))⁻¹ * g := by
  set γ' := (Real.sqrt (k + 1))⁻¹ * g
  have sp : 0 < (Real.sqrt (k + 1))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have row_eq : ∀ i : ℕ, i < c * S 0 → ⟪dir p k, row p S k c g i⟫ = γ' := by
    intro i hi
    rw [inner_dir h hc hd]
    simp only [hi, ite_true]
    rfl
  have row_ge : ∀ i : ℕ, γ' ≤ ⟪dir p k, row p S k c g i⟫ := by
    intro i
    by_cases hi : i < c * S 0
    · exact (row_eq i hi).ge
    · rw [inner_dir h hc hd]
      simp only [hi, ite_false]
      exact mul_le_mul_of_nonneg_left hgR sp.le
  have n0 : 0 < (p.n : ℕ) := by omega
  have bdd : BddAbove (Set.range fun u : {u : Point p // ‖u‖ = 1} =>
      ⨅ i : Fin p.n, ⟪u.val, row p S k c g i⟫) := by
    refine ⟨‖row p S k c g 0‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    refine (ciInf_le (Finite.bddBelow_range _) ⟨0, n0⟩).trans ?_
    refine (real_inner_le_norm _ _).trans ?_
    simp [u.property]
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨dir p k, dir_norm hd⟩⟩
  unfold margin
  rw [signed_data]
  apply le_antisymm
  · apply ciSup_le
    intro v
    set μ := ⨅ i : Fin p.n, ⟪v.val, row p S k c g i⟫
    have inf_le : ∀ i : ℕ, i < p.n → μ ≤ ⟪v.val, row p S k c g i⟫ :=
      fun i hi => ciInf_le (Finite.bddBelow_range _) (⟨i, hi⟩ : Fin p.n)
    have rep_lt : ∀ j ∈ Finset.range (k + 1), c * S (j + 1) < c * S 0 := fun j hj =>
      Nat.mul_lt_mul_of_pos_left
        ((h.pos j (by simp at hj; omega)).trans_le (anti_le h (Nat.zero_le j))) hc
    have wpos : ∀ j ∈ Finset.range (k + 1), 0 < weight S j :=
      fun j hj => weight_pos h (by simp at hj; omega)
    set W := ∑ j ∈ Finset.range (k + 1), weight S j
    have Wp : 0 < W := Finset.sum_pos wpos (by simp)
    have cert := certificate (p := p) (g := g) h hc
    have hv := congrArg (fun x => ⟪v.val, x⟫) cert
    have hu := congrArg (fun x => ⟪dir p k, x⟫) cert
    simp only [inner_sum, inner_smul_right] at hv hu
    have h1 : W * μ ≤ (g * Real.sqrt (k + 1)) * ⟪v.val, dir p k⟫ := by
      rw [← hv, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (inf_le _ ((rep_lt j hj).trans hn)) (wpos j hj).le
    have h2 : W * γ' = (g * Real.sqrt (k + 1)) * ⟪dir p k, dir p k⟫ := by
      rw [← hu, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [row_eq _ (rep_lt j hj)]
    have h3 : ⟪v.val, dir p k⟫ ≤ 1 := by
      have := real_inner_le_norm v.val (dir p k)
      rwa [v.property, dir_norm hd, one_mul] at this
    have h4 : ⟪dir p k, dir p k⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, dir_norm hd]; norm_num
    have aR : 0 ≤ g * Real.sqrt (k + 1) := mul_nonneg hg (Real.sqrt_nonneg _)
    have : W * μ ≤ W * γ' := by
      rw [h2, h4, mul_one]; exact h1.trans (by nlinarith)
    exact le_of_mul_le_mul_left this Wp
  · exact le_ciSup_of_le bdd ⟨dir p k, dir_norm hd⟩ (le_ciInf fun i => row_ge i)

lemma radius_data (h : Tail S k) (hc : 0 < c) (hd : k + 1 ≤ p.d) (hn : c * S 0 < p.n)
    (hR : 0 ≤ p.R) (hb : ∀ j, j ≤ k → up S g j ^ 2 + (-dn S g j) ^ 2 ≤ p.R ^ 2) :
    radius (data p S k c g) = p.R := by
  have le : ∀ i : ℕ, ‖row p S k c g i‖ ≤ p.R := by
    intro i
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1
    rw [row_norm_sq h hc hd]
    split_ifs
    · exact hb _ (lev_le S k (i / c))
    · exact le_rfl
  unfold radius
  apply le_antisymm
  · exact ciSup_le fun i => le i
  · have e : ‖row p S k c g (c * S 0)‖ = p.R := by
      have h2 := row_norm_sq (g := g) (p := p) h hc hd (c * S 0)
      simp only [lt_irrefl, ↓reduceIte] at h2
      exact (pow_left_inj₀ (norm_nonneg _) hR two_ne_zero).1 h2
    exact le_ciSup_of_le (Finite.bddAbove_range _) (⟨c * S 0, hn⟩ : Fin p.n) e.ge

lemma execute_low (h : Tail S k) (hc : 0 < c) (hn : c * S 0 ≤ p.n) (η : Policy p) {b : ℕ}
    (hb : b ≤ k) (s : (gd p η).Seed) (ξ : (j : ℕ) → (exactOracle (data p S k c g)).Seed j) :
    Low b (OracleTemplate.execute (exactOracle (data p S k c g)) (gd p η) (fun _ => b) s ξ) := by
  set D := data p S k c g
  rw [OracleTemplate.execute_eq_of_answer_eq _ (answer D) (fun _ _ _ => rfl),
    OracleTemplate.execute_iterate]
  have key : ∀ t ≤ k, Low t
      (((fun st => (gd p η).update st (answer D ((gd p η).query st).2))^[t]
        ((gd p η).initial s)).1) := by
    intro t
    induction t with
    | zero => intro _ m _; rfl
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply']
      set st := (fun st => (gd p η).update st (answer D ((gd p η).query st).2))^[t]
        ((gd p η).initial s)
      have hlow := ih (by omega)
      change Low (t + 1) (if (answer D st.1).2 ≤ p.ε then st else
        (st.1 - η (st.2 ++ [answer D st.1]) • (answer D st.1).1, st.2 ++ [answer D st.1])).1
      by_cases hstop : (answer D st.1).2 ≤ p.ε
      · simp only [hstop]; exact low_mono hlow
      · simp only [hstop]
        exact step_low h hc _ (by omega) hn hlow
  exact key b hb

lemma tail_instance (p : Params) (hp : spec.valid p) {S : ℕ → ℕ} {k : ℕ} (h : Tail S k)
    (hd : k + 1 ≤ p.d) (hn : S 0 + 1 ≤ p.n) (hε : 2 * (S 0 : ℝ) * p.ε < Real.log 2)
    (hrad : ∀ j, j ≤ k → ((k : ℝ) + 1) * p.γ ^ 2 * ((S j : ℝ) ^ 2 + (S (j + 1) : ℝ) ^ 2) ≤
      p.R ^ 2 * ((S j : ℝ) - S (j + 1)) ^ 2) (η : Policy p) :
    ∃ D : Instance p, ∀ s ξ, p.ε < loss D.val
      (OracleTemplate.execute (exactOracle D.val) (gd p η) (fun _ => k) s ξ) := by
  obtain ⟨hγ, hγR, hε0, -⟩ := hp
  have hR : 0 < p.R := hγ.trans_le hγR
  have S0 : 0 < S 0 := by have := h.pos 0 (Nat.zero_le k); omega
  have Sk : 1 ≤ S k := by have := h.pos k le_rfl; omega
  obtain ⟨c, hcdef⟩ : ∃ c, c = (p.n - 1) / S 0 := ⟨_, rfl⟩
  have hc : 0 < c := hcdef ▸ Nat.div_pos (by omega) S0
  have h1 := Nat.div_add_mod (p.n - 1) (S 0)
  have h2 := Nat.mod_lt (p.n - 1) S0
  rw [← hcdef] at h1
  generalize (p.n - 1) % S 0 = q at h1 h2
  have hcn : c * S 0 < p.n := by
    have : c * S 0 = S 0 * c := Nat.mul_comm _ _
    omega
  have hn2 : (p.n : ℝ) ≤ 2 * c * S 0 := by
    have h3 : (p.n : ℕ) ≤ S 0 * c + S 0 := by omega
    have h4 : S 0 * c + S 0 ≤ 2 * c * S 0 := by nlinarith
    exact_mod_cast h3.trans h4
  have sb : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.2 (by positivity)
  have sq : Real.sqrt (k + 1) ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  set g := p.γ * Real.sqrt (k + 1)
  have hg : 0 ≤ g := by positivity
  have g2 : g ^ 2 = ((k : ℝ) + 1) * p.γ ^ 2 := by simp only [g, mul_pow, sq]; ring
  have hb : ∀ j, j ≤ k → up S g j ^ 2 + (-dn S g j) ^ 2 ≤ p.R ^ 2 := by
    intro j hj
    have hD := gap_pos h hj
    have e : up S g j ^ 2 + (-dn S g j) ^ 2 =
        g ^ 2 * ((S j : ℝ) ^ 2 + (S (j + 1) : ℝ) ^ 2) / ((S j : ℝ) - S (j + 1)) ^ 2 := by
      unfold up dn; field_simp
    rw [e, div_le_iff₀ (by positivity), g2]
    exact hrad j hj
  have hgR : g ≤ p.R := by
    apply (pow_le_pow_iff_left₀ hg hR.le two_ne_zero).1
    have hk := hrad k le_rfl
    rw [h.top] at hk
    have Skr : (1 : ℝ) ≤ S k := by exact_mod_cast Sk
    simp only [Nat.cast_zero, sub_zero] at hk
    have hpos : (0 : ℝ) < (S k : ℝ) ^ 2 := by positivity
    rw [g2]
    have : ((k : ℝ) + 1) * p.γ ^ 2 * (S k : ℝ) ^ 2 ≤ p.R ^ 2 * (S k : ℝ) ^ 2 := by
      simpa using hk
    exact le_of_mul_le_mul_right this hpos
  have hm : margin (data p S k c g) = p.γ := by
    rw [margin_data h hc hd hcn hg hgR]
    simp only [g]; field_simp
  have hrad' : radius (data p S k c g) = p.R := radius_data h hc hd hcn hR.le hb
  refine ⟨⟨data p S k c g, hm, hrad'⟩, fun s ξ => ?_⟩
  have low := execute_low (g := g) h hc hcn.le η le_rfl s ξ
  have hl := loss_lower (g := g) h hc le_rfl hcn.le low
  refine lt_of_lt_of_le ?_ hl
  have hnpos : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  rw [lt_div_iff₀ hnpos]
  have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have : p.ε * p.n ≤ p.ε * (2 * c * S 0) := mul_le_mul_of_nonneg_left hn2 hε0.le
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have Skr : (1 : ℝ) ≤ S k := by exact_mod_cast Sk
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left Skr (mul_pos hcpos l2).le]

def rev (T : ℕ → ℕ) (k j : ℕ) : ℕ := if j ≤ k then T (k - j) else 0

lemma rev_tail {T : ℕ → ℕ} (k : ℕ) (h0 : 0 < T 0) (hT : ∀ i, T i < T (i + 1)) :
    Tail (rev T k) k := by
  refine ⟨fun j => ?_, by simp [rev], fun j hj => ?_⟩
  · unfold rev
    by_cases h1 : j + 1 ≤ k
    · have e : k - j = (k - (j + 1)) + 1 := by omega
      simp only [h1, show j ≤ k by omega, ite_true]
      rw [e]; exact (hT _).le
    · simp [h1]
  · unfold rev
    by_cases h1 : j + 1 ≤ k
    · have e : k - j = (k - (j + 1)) + 1 := by omega
      simp only [h1, hj, ite_true]
      rw [e]; exact hT _
    · have e : k - j = 0 := by omega
      simp [h1, hj, e, h0]

lemma rev_zero (T : ℕ → ℕ) (k : ℕ) : rev T k 0 = T k := by simp [rev]

lemma rev_instance (p : Params) (hp : spec.valid p) {T : ℕ → ℕ} {k : ℕ} (h0 : T 0 = 1)
    (hT : ∀ i, T i < T (i + 1)) (hd : k + 1 ≤ p.d) (hn : T k + 1 ≤ p.n)
    (hε : 2 * (T k : ℝ) * p.ε < Real.log 2) (hk : ((k : ℝ) + 1) * p.γ ^ 2 ≤ p.R ^ 2)
    (hrad : ∀ i, i < k → ((k : ℝ) + 1) * p.γ ^ 2 * ((T (i + 1) : ℝ) ^ 2 + (T i : ℝ) ^ 2) ≤
      p.R ^ 2 * ((T (i + 1) : ℝ) - T i) ^ 2) (η : Policy p) :
    ∃ D : Instance p, ∀ s ξ, p.ε < loss D.val
      (OracleTemplate.execute (exactOracle D.val) (gd p η) (fun _ => k) s ξ) := by
  refine tail_instance p hp (rev_tail k (by omega) hT) hd (by rwa [rev_zero])
    (by rwa [rev_zero]) (fun j hj => ?_) η
  unfold rev
  by_cases h1 : j + 1 ≤ k
  · have e : k - j = (k - (j + 1)) + 1 := by omega
    simp only [h1, hj, ite_true]
    rw [e]
    exact hrad _ (by omega)
  · have e : k - j = 0 := by omega
    simp only [h1, hj, e, h0, ite_true, ite_false]
    norm_num
    linarith

def grow (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => grow q i + (grow q i + q - 1) / q

lemma grow_pos (q i : ℕ) : 0 < grow q i := by
  induction i with
  | zero => simp [grow]
  | succ i ih => exact Nat.add_pos_left ih _

lemma grow_step {q : ℕ} (hq : 0 < q) (i : ℕ) :
    0 < (grow q i + q - 1) / q ∧ grow q i ≤ q * ((grow q i + q - 1) / q) ∧
      q * ((grow q i + q - 1) / q) ≤ grow q i + q - 1 := by
  have hx := grow_pos q i
  have h1 := Nat.div_add_mod (grow q i + q - 1) q
  have h2 := Nat.mod_lt (grow q i + q - 1) hq
  refine ⟨Nat.div_pos (by omega) hq, by omega, Nat.mul_div_le _ _⟩

lemma grow_lt {q : ℕ} (hq : 0 < q) (i : ℕ) : grow q i < grow q (i + 1) := by
  have := (grow_step hq i).1
  simp only [grow]; omega

lemma grow_bound {q : ℕ} (hq : 0 < q) (i : ℕ) : q ^ i * (grow q i + q) ≤ (q + 1) ^ (i + 1) := by
  induction i with
  | zero => simp only [grow, pow_zero, one_mul, zero_add, pow_one]; omega
  | succ i ih =>
    obtain ⟨-, -, h3⟩ := grow_step hq i
    have hx := grow_pos q i
    have step : q * (grow q (i + 1) + q) ≤ (q + 1) * (grow q i + q) := by
      simp only [grow]
      have : q * (grow q i + (grow q i + q - 1) / q + q) =
          q * grow q i + q * ((grow q i + q - 1) / q) + q * q := by ring
      rw [this]
      have : (q + 1) * (grow q i + q) = q * grow q i + grow q i + q * q + q := by ring
      rw [this]
      omega
    calc q ^ (i + 1) * (grow q (i + 1) + q) = q ^ i * (q * (grow q (i + 1) + q)) := by ring
      _ ≤ q ^ i * ((q + 1) * (grow q i + q)) := Nat.mul_le_mul_left _ step
      _ = (q + 1) * (q ^ i * (grow q i + q)) := by ring
      _ ≤ (q + 1) * (q + 1) ^ (i + 1) := Nat.mul_le_mul_left _ ih
      _ = (q + 1) ^ (i + 1 + 1) := by ring

lemma grow_small {q k : ℕ} (hq : 0 < q) {M : ℝ} (hM : 0 ≤ M)
    (h : ((k : ℝ) + 1) < q * Real.log (1 + M / q)) : (grow q k : ℝ) < M := by
  have qp : (0 : ℝ) < q := by exact_mod_cast hq
  have hb : ((q ^ k * (grow q k + q) : ℕ) : ℝ) ≤ ((q + 1) ^ (k + 1) : ℕ) := by
    exact_mod_cast grow_bound hq k
  push_cast at hb
  have e1 : (1 + 1 / (q : ℝ)) ≤ Real.exp (1 / q) := by
    have := Real.add_one_le_exp (1 / (q : ℝ)); linarith
  have e2 : (1 + 1 / (q : ℝ)) ^ (k + 1) ≤ Real.exp (((k : ℝ) + 1) / q) := by
    calc (1 + 1 / (q : ℝ)) ^ (k + 1) ≤ Real.exp (1 / q) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) e1 _
      _ = Real.exp (((k : ℝ) + 1) / q) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (((k : ℝ) + 1) / q) < 1 + M / q := by
    have pos : (0 : ℝ) < 1 + M / q := by positivity
    rw [← Real.lt_log_iff_exp_lt pos, div_lt_iff₀ qp]
    linarith
  have e4 : ((q : ℝ) + 1) ^ (k + 1) = q ^ k * (q * (1 + 1 / (q : ℝ)) ^ (k + 1)) := by
    have : (q : ℝ) + 1 = q * (1 + 1 / (q : ℝ)) := by field_simp
    rw [this, mul_pow]; ring
  rw [e4] at hb
  have e5 := le_of_mul_le_mul_left hb (pow_pos qp k)
  have e6 : (q : ℝ) * (1 + 1 / (q : ℝ)) ^ (k + 1) < q * (1 + M / q) :=
    mul_lt_mul_of_pos_left (e2.trans_lt e3) qp
  have e7 : (q : ℝ) * (1 + M / q) = q + M := by field_simp
  linarith

lemma floor_conditions (p : Params) (hε : 0 < p.ε) {N : ℕ}
    (h : (N : ℝ) < ((min (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊ : ℕ) : ℝ)) :
    N + 1 ≤ p.n ∧ 2 * (N : ℝ) * p.ε < Real.log 2 := by
  have hN : N < min (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊ := by exact_mod_cast h
  rw [lt_min_iff] at hN
  refine ⟨hN.1, ?_⟩
  have h1 : ((N : ℝ) + 1) ≤ ⌊1 / (4 * p.ε)⌋₊ := by exact_mod_cast hN.2
  have h2 := h1.trans (Nat.floor_le (by positivity))
  have l2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; linarith
  rw [le_div_iff₀ (by positivity)] at h2
  nlinarith

lemma greedy_instance (p : Params) (hp : spec.valid p) {q b : ℕ} (hq : 0 < q)
    (hd : b + 1 ≤ p.d) (hκ : ((b : ℝ) + 1) * (5 * (q : ℝ) ^ 2) ≤ (p.R / p.γ) ^ 2)
    (hM : ((b : ℝ) + 1) <
      q * Real.log (1 + ((min (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊ : ℕ) : ℝ) / q)) (η : Policy p) :
    ∃ D : Instance p, ∀ s ξ, p.ε < loss D.val
      (OracleTemplate.execute (exactOracle D.val) (gd p η) (fun _ => b) s ξ) := by
  have hp' := hp
  obtain ⟨hγ, hγR, hε, -⟩ := hp'
  have qp : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hκ' : ((b : ℝ) + 1) * (5 * (q : ℝ) ^ 2) * p.γ ^ 2 ≤ p.R ^ 2 := by
    have := mul_le_mul_of_nonneg_right hκ (sq_nonneg p.γ)
    rw [div_pow] at this
    field_simp at this
    linarith
  obtain ⟨hn, hε'⟩ := floor_conditions p hε (grow_small hq (by positivity) hM)
  have bp : (0 : ℝ) ≤ ((b : ℝ) + 1) * p.γ ^ 2 := by positivity
  refine rev_instance p hp (T := grow q) rfl (grow_lt hq) hd hn hε' ?_ (fun i _ => ?_) η
  · nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 5 * (q : ℝ) ^ 2 by nlinarith) bp]
  · obtain ⟨h1, h2, -⟩ := grow_step hq i
    set x := grow q i
    set m := (x + q - 1) / q
    have e : grow q (i + 1) = x + m := rfl
    rw [e]
    push_cast
    have xm : (x : ℝ) ≤ q * m := by exact_mod_cast h2
    have x0 : (0 : ℝ) ≤ x := by positivity
    have m0 : (0 : ℝ) ≤ m := by positivity
    have s1 : (x : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * (m : ℝ) ^ 2 := by nlinarith
    have s2 : ((x : ℝ) + m) ^ 2 ≤ 4 * (q : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      have : (x : ℝ) + m ≤ 2 * q * m := by nlinarith
      nlinarith
    have s3 : ((x : ℝ) + m) ^ 2 + (x : ℝ) ^ 2 ≤ 5 * (q : ℝ) ^ 2 * (m : ℝ) ^ 2 := by linarith
    calc ((b : ℝ) + 1) * p.γ ^ 2 * (((x : ℝ) + m) ^ 2 + (x : ℝ) ^ 2)
        ≤ ((b : ℝ) + 1) * p.γ ^ 2 * (5 * (q : ℝ) ^ 2 * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left s3 bp
      _ = (((b : ℝ) + 1) * (5 * (q : ℝ) ^ 2) * p.γ ^ 2) * (m : ℝ) ^ 2 := by ring
      _ ≤ p.R ^ 2 * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hκ' (sq_nonneg _)
      _ = p.R ^ 2 * ((x : ℝ) + m - x) ^ 2 := by ring_nf

lemma geom_instance (p : Params) (hp : spec.valid p) {r b : ℕ} (hr : 2 ≤ r)
    (hd : b + 1 ≤ p.d) (hn : r ^ b + 1 ≤ p.n) (hε : 2 * (r : ℝ) ^ b * p.ε < Real.log 2)
    (hκ : (b + 1) * ((r : ℝ) ^ 2 + 1) ≤ (p.R / p.γ) ^ 2 * (r - 1) ^ 2) (η : Policy p) :
    ∃ D : Instance p, ∀ s ξ, p.ε < loss D.val
      (OracleTemplate.execute (exactOracle D.val) (gd p η) (fun _ => b) s ξ) := by
  have hp' := hp
  obtain ⟨hγ, hγR, -, -⟩ := hp'
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hκ' : ((b : ℝ) + 1) * p.γ ^ 2 * ((r : ℝ) ^ 2 + 1) ≤ p.R ^ 2 * ((r : ℝ) - 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hκ (sq_nonneg p.γ)
    rw [div_pow] at this
    field_simp at this
    linarith
  have bp : (0 : ℝ) ≤ ((b : ℝ) + 1) * p.γ ^ 2 := by positivity
  refine rev_instance p hp (T := fun i => r ^ i) (pow_zero r)
    (fun i => Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self i)) hd hn
    (by push_cast; exact hε) ?_ (fun i _ => ?_) η
  · have h1 : ((r : ℝ) - 1) ^ 2 ≤ (r : ℝ) ^ 2 + 1 := by nlinarith
    have h2 : ((b : ℝ) + 1) * p.γ ^ 2 * ((r : ℝ) - 1) ^ 2 ≤ p.R ^ 2 * ((r : ℝ) - 1) ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 bp).trans hκ'
    exact le_of_mul_le_mul_right h2 (by nlinarith)
  · push_cast
    have e1 : ((r : ℝ) ^ (i + 1)) ^ 2 + ((r : ℝ) ^ i) ^ 2 =
        ((r : ℝ) ^ i) ^ 2 * ((r : ℝ) ^ 2 + 1) := by ring
    have e2 : ((r : ℝ) ^ (i + 1) - (r : ℝ) ^ i) ^ 2 =
        ((r : ℝ) ^ i) ^ 2 * ((r : ℝ) - 1) ^ 2 := by ring
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hκ' (sq_nonneg ((r : ℝ) ^ i))
    linarith

lemma log_conditions (p : Params) (hε : 0 < p.ε) {r b : ℕ} (hr : 2 ≤ r)
    (h : b < Nat.log r (min (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊)) :
    r ^ b + 1 ≤ p.n ∧ 2 * (r : ℝ) ^ b * p.ε < Real.log 2 := by
  set M := min (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊
  have hM : M ≠ 0 := by
    intro h0; rw [h0, Nat.log_zero_right] at h; omega
  have hpow : r ^ (b + 1) ≤ M := Nat.pow_le_of_le_log hM h
  have hrb : 1 ≤ r ^ b := Nat.one_le_pow _ _ (by omega)
  have hsucc : 2 * r ^ b ≤ r ^ (b + 1) := by rw [pow_succ]; nlinarith
  refine ⟨by have := min_le_left (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊; omega, ?_⟩
  have h1 : ((2 * r ^ b : ℕ) : ℝ) ≤ ⌊1 / (4 * p.ε)⌋₊ := by
    exact_mod_cast hsucc.trans (hpow.trans (min_le_right _ _))
  have h2 := h1.trans (Nat.floor_le (by positivity))
  push_cast at h2
  have l2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; linarith
  rw [le_div_iff₀ (by positivity)] at h2
  nlinarith

lemma budget_instance (p : Params) (hp : spec.valid p) (η : Policy p) (q b : ℕ)
    (hb : b < min (p.d : ℕ)
      (max (min ⌊(p.R / p.γ) ^ 2 / (5 * (q : ℝ) ^ 2)⌋₊
          (⌈q * Real.log (1 + ((min (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊ : ℕ) : ℝ) / q)⌉₊ - 1))
        (min (⌊(p.R / p.γ) ^ 2⌋₊ - 2)
          (Nat.log (⌈(p.R / p.γ) ^ 2⌉₊ + 1) (min (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊))))) :
    ∃ D : Instance p, ∀ s ξ, p.ε < loss D.val
      (OracleTemplate.execute (exactOracle D.val) (gd p η) (fun _ => b) s ξ) := by
  have hp' := hp
  obtain ⟨hγ, hγR, hε, -⟩ := hp'
  set κ := (p.R / p.γ) ^ 2
  have hκ : 0 < κ := pow_pos (div_pos (hγ.trans_le hγR) hγ) 2
  rw [lt_min_iff, lt_max_iff, lt_min_iff, lt_min_iff] at hb
  obtain ⟨hd, h | h⟩ := hb
  · obtain ⟨h1, h2⟩ := h
    have hq : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at h1; simp at h1
      · exact h0
    have qp : (0 : ℝ) < 5 * (q : ℝ) ^ 2 := by positivity
    have a1 : ((b : ℝ) + 1) * (5 * (q : ℝ) ^ 2) ≤ κ := by
      have := (Nat.cast_le.2 (Nat.succ_le_of_lt h1) : ((b + 1 : ℕ) : ℝ) ≤ _).trans
        (Nat.floor_le (by positivity))
      rw [le_div_iff₀ qp] at this
      push_cast at this
      exact this
    have a2 : ((b : ℝ) + 1) <
        q * Real.log (1 + ((min (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊ : ℕ) : ℝ) / q) := by
      have h3 : b + 1 <
          ⌈q * Real.log (1 + ((min (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊ : ℕ) : ℝ) / q)⌉₊ := by omega
      have h4 := Nat.lt_ceil.1 h3
      rw [Nat.cast_add, Nat.cast_one] at h4
      exact h4
    exact greedy_instance p hp hq (by omega) a1 a2 η
  · have hr : 2 ≤ ⌈κ⌉₊ + 1 := by have := Nat.ceil_pos.2 hκ; omega
    obtain ⟨hn, hε'⟩ := log_conditions p hε hr h.2
    refine geom_instance p hp hr (by omega) hn hε' ?_ η
    have h3 : ((b + 3 : ℕ) : ℝ) ≤ κ :=
      (Nat.cast_le.2 (by omega : b + 3 ≤ ⌊κ⌋₊)).trans (Nat.floor_le hκ.le)
    have hc : κ ≤ (⌈κ⌉₊ : ℝ) := Nat.le_ceil κ
    push_cast at h3 ⊢
    set x : ℝ := (⌈κ⌉₊ : ℝ)
    have hx : 0 ≤ x := by positivity
    nlinarith [sq_nonneg x, mul_nonneg hx hx]

lemma fails_all {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.ProbabilityMeasure Ω)
    (D : Data p) (out : Ω → Point p) (h : ∀ ω, p.ε < loss D (out ω)) :
    ¬ ∀ᵐ ω ∂(P : MeasureTheory.Measure Ω), loss D (out ω) ≤ p.ε := by
  intro hs
  obtain ⟨ω, hω⟩ := hs.exists
  exact absurd hω (not_le.2 (h ω))

lemma fails (D : Instance p) (η : Policy p) (b : Fin 1 → ℕ)
    (hD : ∀ s ξ, p.ε < loss D.val
      (OracleTemplate.execute (exactOracle D.val) (gd p η) (fun _ => b 0) s ξ)) :
    ¬ spec.successful p D (fun ω : (gd p η).Seed × ((j : ℕ) → (exactOracle D.val).Seed j) =>
        OracleTemplate.execute (exactOracle D.val) (gd p η) b ω.1 ω.2)
      ⟨((gd p η).law : MeasureTheory.Measure _).prod
        ((exactOracle D.val).law : MeasureTheory.Measure _), inferInstance⟩ := by
  have hb : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  apply fails_all _ D.val _ (fun ω => ?_)
  rw [hb]
  exact hD ω.1 ω.2

end LongTails.Proofs.SeparableLogisticTelescopingChain
