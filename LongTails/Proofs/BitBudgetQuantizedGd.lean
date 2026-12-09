import LongTails.Algorithms.QuantizedGd
import LongTails.Proofs.Execution
import LongTails.Proofs.GdConvex
import Mathlib.Algebra.Order.Chebyshev

open MeasureTheory OracleTemplate
open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

namespace LongTails.Proofs.BitBudgetQuantizedGd

open LongTails.Setups.BitBudgetedSmoothNonconvex LongTails.Algorithms.QuantizedGd

section Packing

lemma geom_half (n : ℕ) : ∑ a ∈ Finset.range n, (1 / 2 : ℝ) ^ a = 2 - 2 * (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma small_card (d : ℕ) [DecidablePred fun c : Code d => SmallCode c] :
    (Finset.univ.filter fun c : Code d => SmallCode c).card ≤ 2 ^ (2 * d + 5 * d / 2) := by
  have hw : ∑ c : Code d, ∏ i, (1 / 2 : ℝ) ^ ((c i).2 : ℕ) =
      (∑ x : Bool × Fin (5 * d / 2 + 1), (1 / 2 : ℝ) ^ (x.2 : ℕ)) ^ d := by
    have h := Finset.prod_univ_sum
      (fun _ : Fin d => (Finset.univ : Finset (Bool × Fin (5 * d / 2 + 1))))
      (fun (_ : Fin d) (x : Bool × Fin (5 * d / 2 + 1)) => (1 / 2 : ℝ) ^ (x.2 : ℕ))
    rw [Fintype.piFinset_univ] at h
    rw [← h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs : ∑ x : Bool × Fin (5 * d / 2 + 1), (1 / 2 : ℝ) ^ (x.2 : ℕ) ≤ 4 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only
    rw [Fin.sum_univ_eq_sum_range (fun a => (1 / 2 : ℝ) ^ a) (5 * d / 2 + 1), geom_half]
    have : (0 : ℝ) ≤ (1 / 2) ^ (5 * d / 2 + 1) := by positivity
    linarith
  have hlow : ∀ c ∈ Finset.univ.filter fun c : Code d => SmallCode c,
      (1 / 2 : ℝ) ^ (5 * d / 2) ≤ ∏ i, (1 / 2 : ℝ) ^ ((c i).2 : ℕ) := by
    intro c hc
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hc).2
  have h1 : ((Finset.univ.filter fun c : Code d => SmallCode c).card : ℝ) *
      (1 / 2) ^ (5 * d / 2) ≤ 4 ^ d := by
    calc ((Finset.univ.filter fun c : Code d => SmallCode c).card : ℝ) * (1 / 2) ^ (5 * d / 2)
        = ∑ _c ∈ Finset.univ.filter fun c : Code d => SmallCode c, (1 / 2 : ℝ) ^ (5 * d / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ Finset.univ.filter fun c : Code d => SmallCode c,
            ∏ i, (1 / 2 : ℝ) ^ ((c i).2 : ℕ) := Finset.sum_le_sum hlow
      _ ≤ ∑ c : Code d, ∏ i, (1 / 2 : ℝ) ^ ((c i).2 : ℕ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = _ := hw
      _ ≤ 4 ^ d := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hs d
  have h2 : ((Finset.univ.filter fun c : Code d => SmallCode c).card : ℝ) ≤
      ((2 ^ (2 * d + 5 * d / 2) : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < 2 ^ (5 * d / 2) := by positivity
    have e : (1 / 2 : ℝ) ^ (5 * d / 2) * 2 ^ (5 * d / 2) = 1 := by
      rw [← mul_pow]
      norm_num
    have h3 : ((Finset.univ.filter fun c : Code d => SmallCode c).card : ℝ) =
        (Finset.univ.filter fun c : Code d => SmallCode c).card * (1 / 2) ^ (5 * d / 2) *
          2 ^ (5 * d / 2) := by
      rw [mul_assoc, e, mul_one]
    have h4 := mul_le_mul_of_nonneg_right h1 hpos.le
    have h5 : (4 : ℝ) ^ d * 2 ^ (5 * d / 2) = ((2 ^ (2 * d + 5 * d / 2) : ℕ) : ℝ) := by
      push_cast
      rw [pow_add, pow_mul]
      norm_num
    linarith
  exact_mod_cast h2

lemma packing_exists (p : Params) (m : ℕ) (hd : 0 < p.d) (hm : 5 * p.d ≤ p.B * m) :
    ∃ ed : (Code p.d × Bool → Word p m) × (Word p m → Code p.d × Bool),
      ∀ y : Code p.d × Bool, SmallCode y.1 → ed.2 (ed.1 y) = y := by
  classical
  have hcard : Fintype.card {y : Code p.d × Bool // SmallCode y.1} ≤ Fintype.card (Word p m) := by
    rw [Fintype.card_subtype]
    have e : (Finset.univ.filter fun y : Code p.d × Bool => SmallCode y.1) =
        (Finset.univ.filter fun c : Code p.d => SmallCode c) ×ˢ (Finset.univ : Finset Bool) := by
      ext y
      simp
    rw [e, Finset.card_product, Finset.card_univ, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    have h5 : 2 * p.d + 5 * p.d / 2 + 1 ≤ 5 * p.d := by omega
    calc (Finset.univ.filter fun c : Code p.d => SmallCode c).card * 2
        ≤ 2 ^ (2 * p.d + 5 * p.d / 2) * 2 := Nat.mul_le_mul_right _ (small_card p.d)
      _ = 2 ^ (2 * p.d + 5 * p.d / 2 + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ (p.B * m) := Nat.pow_le_pow_right (by norm_num) (h5.trans hm)
      _ = (2 ^ p.B) ^ m := pow_mul _ _ _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have : Nonempty (Message p) := ⟨blank p⟩
  refine ⟨(fun y => if h : SmallCode y.1 then e ⟨y, h⟩ else Classical.arbitrary _,
    fun z => if h : ∃ s : {y : Code p.d × Bool // SmallCode y.1}, e s = z
      then (Classical.choose h).1 else Classical.arbitrary _), ?_⟩
  intro y hy
  have hex : ∃ s : {y : Code p.d × Bool // SmallCode y.1}, e s = e ⟨y, hy⟩ := ⟨⟨y, hy⟩, rfl⟩
  simp only [hy, ↓reduceDIte, hex]
  rw [e.injective (Classical.choose_spec hex)]

lemma packing_spec (p : Params) (m : ℕ) (hd : 0 < p.d) (hm : 5 * p.d ≤ p.B * m)
    (y : Code p.d × Bool) (hy : SmallCode y.1) : (packing p m).2 ((packing p m).1 y) = y := by
  have : Nonempty (Message p) := ⟨blank p⟩
  exact Classical.epsilon_spec (packing_exists p m hd hm) y hy

end Packing

section Quantizer

variable {d : ℕ}

lemma quantize_facts (g : EuclideanSpace ℝ (Fin d)) :
    SmallCode (quantize g) ∧ 3 / 2 * Real.sqrt d * ‖g‖ ≤ ⟪g, direction (quantize g)⟫_ℝ ∧
      ‖direction (quantize g)‖ ≤ 5 / 2 * Real.sqrt d := by
  have hsd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  have hρ0 : 0 ≤ 2 * Real.sqrt d / ‖g‖ := by positivity
  have hρ1 : 2 * Real.sqrt d / ‖g‖ * ‖g‖ ≤ 2 * Real.sqrt d := by
    rcases eq_or_ne ‖g‖ 0 with h | h
    · rw [h, mul_zero]
      positivity
    · rw [div_mul_cancel₀ _ h]
  have hρ2 : 2 * Real.sqrt d / ‖g‖ * ‖g‖ ^ 2 = 2 * Real.sqrt d * ‖g‖ := by
    rcases eq_or_ne ‖g‖ 0 with h | h
    · rw [h]
      ring
    · field_simp
  have hw : ∀ i, 2 * Real.sqrt d * g i / ‖g‖ = 2 * Real.sqrt d / ‖g‖ * g i := fun i => by ring
  have ha1 : ∀ i, ((⌊|2 * Real.sqrt d * g i / ‖g‖| + 1 / 2⌋₊ : ℕ) : ℝ) ≤
      |2 * Real.sqrt d / ‖g‖ * g i| + 1 / 2 := fun i => by
    rw [← hw]
    exact Nat.floor_le (by positivity)
  have ha2 : ∀ i, |2 * Real.sqrt d / ‖g‖ * g i| + 1 / 2 <
      ((⌊|2 * Real.sqrt d * g i / ‖g‖| + 1 / 2⌋₊ : ℕ) : ℝ) + 1 := fun i => by
    rw [← hw]
    exact Nat.lt_floor_add_one _
  have hnorm : ∑ i, g i ^ 2 = ‖g‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq g).symm
  have hsum_abs : ∑ i, |2 * Real.sqrt d / ‖g‖ * g i| ≤ 2 * d := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => |2 * Real.sqrt d / ‖g‖ * g i|)
    have h2 : ∑ i, |2 * Real.sqrt d / ‖g‖ * g i| ^ 2 = (2 * Real.sqrt d / ‖g‖ * ‖g‖) ^ 2 := by
      simp only [sq_abs, mul_pow (2 * Real.sqrt d / ‖g‖)]
      rw [← Finset.mul_sum, hnorm]
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    have h3 : (2 * Real.sqrt d / ‖g‖ * ‖g‖) ^ 2 ≤ (2 * Real.sqrt d) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hρ1 2
    have h4 : (∑ i, |2 * Real.sqrt d / ‖g‖ * g i|) ^ 2 ≤ (2 * (d : ℝ)) ^ 2 := by
      calc (∑ i, |2 * Real.sqrt d / ‖g‖ * g i|) ^ 2
          ≤ (d : ℝ) * (2 * Real.sqrt d / ‖g‖ * ‖g‖) ^ 2 := h1
        _ ≤ d * (2 * Real.sqrt d) ^ 2 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ = (2 * (d : ℝ)) ^ 2 := by
          rw [mul_pow, hsd2]
          ring
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      (by norm_num)).mp h4
  have hsum_a : ∑ i : Fin d, ⌊|2 * Real.sqrt d * g i / ‖g‖| + 1 / 2⌋₊ ≤ 5 * d / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : ((∑ i : Fin d, ⌊|2 * Real.sqrt d * g i / ‖g‖| + 1 / 2⌋₊ : ℕ) : ℝ) ≤
        ∑ i : Fin d, (|2 * Real.sqrt d / ‖g‖ * g i| + 1 / 2) := by
      push_cast
      exact Finset.sum_le_sum fun i _ => ha1 i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have h2 : ((∑ i : Fin d, ⌊|2 * Real.sqrt d * g i / ‖g‖| + 1 / 2⌋₊ : ℕ) : ℝ) * 2 ≤
        ((5 * d : ℕ) : ℝ) := by
      push_cast
      push_cast at h1
      linarith
    exact_mod_cast h2
  have hq2 : ∀ i, ((quantize g i).2 : ℕ) = ⌊|2 * Real.sqrt d * g i / ‖g‖| + 1 / 2⌋₊ :=
    fun i => min_eq_left ((Finset.single_le_sum (f := fun i : Fin d =>
      ⌊|2 * Real.sqrt d * g i / ‖g‖| + 1 / 2⌋₊) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hsum_a)
  have hsmall : SmallCode (quantize g) := by
    unfold SmallCode
    simp only [hq2]
    exact hsum_a
  have hk : ∀ i, direction (quantize g) i =
      (if 0 ≤ g i then 1 else -1) * ((⌊|2 * Real.sqrt d * g i / ‖g‖| + 1 / 2⌋₊ : ℕ) : ℝ) := by
    intro i
    have e : direction (quantize g) i =
        (if (quantize g i).1 then 1 else -1) * (((quantize g i).2 : ℕ) : ℝ) := rfl
    rw [e, hq2]
    simp only [quantize, decide_eq_true_eq]
  have herr : ∀ i, |direction (quantize g) i - 2 * Real.sqrt d / ‖g‖ * g i| ≤ 1 / 2 := by
    intro i
    rw [hk]
    have h1 := ha1 i
    have h2 := ha2 i
    by_cases hg : 0 ≤ g i
    · have habs : |2 * Real.sqrt d / ‖g‖ * g i| = 2 * Real.sqrt d / ‖g‖ * g i :=
        abs_of_nonneg (mul_nonneg hρ0 hg)
      rw [habs] at h1 h2
      simp only [hg, ↓reduceIte, one_mul]
      rw [abs_le]
      constructor <;> linarith
    · have habs : |2 * Real.sqrt d / ‖g‖ * g i| = -(2 * Real.sqrt d / ‖g‖ * g i) :=
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hρ0 (le_of_not_ge hg))
      rw [habs] at h1 h2
      simp only [hg, ↓reduceIte]
      rw [abs_le]
      constructor <;> linarith
  have hdiff : ‖direction (quantize g) - (2 * Real.sqrt d / ‖g‖) • g‖ ≤ Real.sqrt d / 2 := by
    have h1 : ‖direction (quantize g) - (2 * Real.sqrt d / ‖g‖) • g‖ ^ 2 ≤
        (Real.sqrt d / 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, (direction (quantize g) - (2 * Real.sqrt d / ‖g‖) • g) i ^ 2
          ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := herr i
            rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
        _ = (Real.sqrt d / 2) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              div_pow (Real.sqrt d), hsd2]
            ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h1
  refine ⟨hsmall, ?_, ?_⟩
  · have h1 : ⟪g, direction (quantize g)⟫_ℝ = ⟪g, (2 * Real.sqrt d / ‖g‖) • g⟫_ℝ +
        ⟪g, direction (quantize g) - (2 * Real.sqrt d / ‖g‖) • g⟫_ℝ := by
      rw [← inner_add_right]
      congr 1
      abel
    have h2 : ⟪g, (2 * Real.sqrt d / ‖g‖) • g⟫_ℝ = 2 * Real.sqrt d * ‖g‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hρ2]
    have h3 := abs_real_inner_le_norm g (direction (quantize g) - (2 * Real.sqrt d / ‖g‖) • g)
    have h4 : ‖g‖ * ‖direction (quantize g) - (2 * Real.sqrt d / ‖g‖) • g‖ ≤
        ‖g‖ * (Real.sqrt d / 2) := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
    have h5 := (abs_le.mp h3).1
    rw [h1, h2]
    linarith
  · calc ‖direction (quantize g)‖
        = ‖(2 * Real.sqrt d / ‖g‖) • g +
            (direction (quantize g) - (2 * Real.sqrt d / ‖g‖) • g)‖ := by
          congr 1
          abel
      _ ≤ ‖(2 * Real.sqrt d / ‖g‖) • g‖ +
            ‖direction (quantize g) - (2 * Real.sqrt d / ‖g‖) • g‖ := norm_add_le _ _
      _ ≤ 5 / 2 * Real.sqrt d := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0]
          linarith

end Quantizer

section Run

variable (p : Params) (f : Point p → ℝ)

noncomputable def next (x : Point p) : Point p :=
  if ‖gradient f x‖ ≤ p.ε then x else x - stepSize p • direction (quantize (gradient f x))

noncomputable def reply (q : Point p × Encoder p) : Message p := q.2 (f q.1, gradient f q.1)

abbrev St (p : Params) := Point p × ℕ × (ℕ → Message p)

noncomputable def step (s : St p) : St p :=
  (quantizedGd p).update s (reply p f ((quantizedGd p).query s).2)

noncomputable def word (x : Point p) : Word p (blocks p) :=
  (packing p (blocks p)).1 (quantize (gradient f x), decide (‖gradient f x‖ ≤ p.ε))

lemma step_mid (x : Point p) (j : ℕ) (acc : ℕ → Message p) (hj : j + 1 < blocks p) :
    step p f ((x, j, acc) : St p) =
      ((x, j + 1, Function.update acc j (word p f x ⟨j, by omega⟩)) : St p) := by
  have hj' : j < blocks p := by omega
  have hne : ¬(j + 1 = blocks p) := by omega
  simp only [step, quantizedGd, reply, hj', ↓reduceDIte, hne, ↓reduceIte, word]

lemma inner_run (x : Point p) (acc : ℕ → Message p) :
    ∀ j, j < blocks p → ∃ acc' : ℕ → Message p,
      (step p f)^[j] ((x, 0, acc) : St p) = ((x, j, acc') : St p) ∧
        ∀ i (hi : i < blocks p), i < j → acc' i = word p f x ⟨i, hi⟩
  | 0, _ => ⟨acc, rfl, fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩
  | j + 1, hj => by
    obtain ⟨acc', h1, h2⟩ := inner_run x acc j (by omega)
    refine ⟨Function.update acc' j (word p f x ⟨j, by omega⟩), ?_, ?_⟩
    · rw [Function.iterate_succ_apply', h1, step_mid p f x j acc' hj]
    · intro i hi hij
      by_cases e : i = j
      · subst e
        rw [Function.update_self]
      · rw [Function.update_of_ne e]
        exact h2 i hi (by omega)

lemma block_run (hd : 0 < p.d) (hm : 5 * p.d ≤ p.B * blocks p) (hb : 0 < blocks p)
    (x : Point p) (acc : ℕ → Message p) :
    ∃ acc' : ℕ → Message p,
      (step p f)^[blocks p] ((x, 0, acc) : St p) = ((next p f x, 0, acc') : St p) := by
  obtain ⟨acc', h1, h2⟩ := inner_run p f x acc (blocks p - 1) (by omega)
  have hlast : blocks p - 1 + 1 = blocks p := by omega
  have hlt : blocks p - 1 < blocks p := by omega
  have hw : (fun j : Fin (blocks p) => Function.update acc' (blocks p - 1)
      (word p f x ⟨blocks p - 1, hlt⟩) j) = word p f x := by
    funext j
    by_cases e : (j : ℕ) = blocks p - 1
    · rw [e, Function.update_self]
      congr 1
      exact Fin.ext e.symm
    · rw [Function.update_of_ne e]
      exact h2 j j.2 (by omega)
  have hdec : (packing p (blocks p)).2 (word p f x) =
      (quantize (gradient f x), decide (‖gradient f x‖ ≤ p.ε)) :=
    packing_spec p (blocks p) hd hm _ (quantize_facts (gradient f x)).1
  refine ⟨Function.update acc' (blocks p - 1) (word p f x ⟨blocks p - 1, hlt⟩), ?_⟩
  have e : (step p f)^[blocks p - 1 + 1] ((x, 0, acc) : St p) =
      step p f ((step p f)^[blocks p - 1] ((x, 0, acc) : St p)) :=
    Function.iterate_succ_apply' (step p f) (blocks p - 1) ((x, 0, acc) : St p)
  rw [hlast] at e
  rw [e, h1]
  have hs : step p f ((x, blocks p - 1, acc') : St p) =
      ((if ((packing p (blocks p)).2 fun j : Fin (blocks p) => Function.update acc'
          (blocks p - 1) (word p f x ⟨blocks p - 1, hlt⟩) j).2 then x
        else x - stepSize p • direction ((packing p (blocks p)).2 fun j : Fin (blocks p) =>
          Function.update acc' (blocks p - 1) (word p f x ⟨blocks p - 1, hlt⟩) j).1,
        0, Function.update acc' (blocks p - 1) (word p f x ⟨blocks p - 1, hlt⟩)) : St p) := by
    simp only [step, quantizedGd, reply, hlt, ↓reduceDIte, hlast, ↓reduceIte, word]
    rfl
  rw [hs, hw, hdec]
  by_cases hg : ‖gradient f x‖ ≤ p.ε
  · simp [next, hg]
  · simp [next, hg]

lemma outer_run (hd : 0 < p.d) (hm : 5 * p.d ≤ p.B * blocks p) (hb : 0 < blocks p) :
    ∀ K : ℕ, ∃ acc : ℕ → Message p,
      (step p f)^[blocks p * K] ((p.x0, 0, fun _ => blank p) : St p) =
        (((next p f)^[K] p.x0, 0, acc) : St p)
  | 0 => ⟨fun _ => blank p, rfl⟩
  | K + 1 => by
    obtain ⟨acc, h⟩ := outer_run hd hm hb K
    obtain ⟨acc', h'⟩ := block_run p f hd hm hb ((next p f)^[K] p.x0) acc
    refine ⟨acc', ?_⟩
    rw [show blocks p * (K + 1) = blocks p + blocks p * K by ring, Function.iterate_add_apply, h,
      h', Function.iterate_succ_apply']

end Run

section Descent

variable (p : Params) (f : Point p → ℝ)

lemma step_descent (hd : 0 < p.d) (hL : 0 < p.L) (hε : 0 < p.ε) (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖) (x : Point p)
    (hx : p.ε < ‖gradient f x‖) :
    f (x - stepSize p • direction (quantize (gradient f x))) ≤
      f x - 9 / 50 * p.ε ^ 2 / p.L := by
  obtain ⟨-, hk1, hk2⟩ := quantize_facts (gradient f x)
  have hsd : 0 < Real.sqrt p.d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hη : 0 < stepSize p := by
    unfold stepSize
    positivity
  have hθ : stepSize p * Real.sqrt p.d = 6 * p.ε / (25 * p.L) := by
    unfold stepSize
    field_simp
  have hup := OracleTemplate.Gradient.smooth_upper_bound (f := f) (oracle := gradient f)
    (L := p.L) (fun x => (hf x).hasGradientAt) hlip x
    (x - stepSize p • direction (quantize (gradient f x)))
  have e1 : x - stepSize p • direction (quantize (gradient f x)) - x =
      -(stepSize p • direction (quantize (gradient f x))) := by abel
  rw [e1, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos hη] at hup
  have t1 : stepSize p * (3 / 2 * Real.sqrt p.d * ‖gradient f x‖) ≤
      stepSize p * ⟪gradient f x, direction (quantize (gradient f x))⟫_ℝ :=
    mul_le_mul_of_nonneg_left hk1 hη.le
  have t2 : stepSize p * ‖direction (quantize (gradient f x))‖ ≤
      stepSize p * (5 / 2 * Real.sqrt p.d) := mul_le_mul_of_nonneg_left hk2 hη.le
  have t3 : (stepSize p * ‖direction (quantize (gradient f x))‖) ^ 2 ≤
      (5 / 2 * (6 * p.ε / (25 * p.L))) ^ 2 := by
    have : stepSize p * (5 / 2 * Real.sqrt p.d) = 5 / 2 * (6 * p.ε / (25 * p.L)) := by
      rw [← hθ]
      ring
    rw [← this]
    exact pow_le_pow_left₀ (by positivity) t2 2
  have t4 : stepSize p * (3 / 2 * Real.sqrt p.d * ‖gradient f x‖) =
      3 / 2 * (6 * p.ε / (25 * p.L)) * ‖gradient f x‖ := by
    rw [← hθ]
    ring
  have t5 : 3 / 2 * (6 * p.ε / (25 * p.L)) * p.ε ≤
      3 / 2 * (6 * p.ε / (25 * p.L)) * ‖gradient f x‖ :=
    mul_le_mul_of_nonneg_left hx.le (by positivity)
  have t6 : p.L / 2 * (stepSize p * ‖direction (quantize (gradient f x))‖) ^ 2 ≤
      p.L / 2 * (5 / 2 * (6 * p.ε / (25 * p.L))) ^ 2 :=
    mul_le_mul_of_nonneg_left t3 (by positivity)
  have t7 : 3 / 2 * (6 * p.ε / (25 * p.L)) * p.ε - p.L / 2 * (5 / 2 * (6 * p.ε / (25 * p.L))) ^ 2 =
      9 / 50 * p.ε ^ 2 / p.L := by
    field_simp
    ring
  linarith

lemma next_fixed (x : Point p) (hx : ‖gradient f x‖ ≤ p.ε) : ∀ k, (next p f)^[k] x = x
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', next_fixed x hx k]
    simp only [next, hx, ↓reduceIte]

theorem final_small (hd : 0 < p.d) (hL : 0 < p.L) (hΔ : 0 < p.Δ) (hε : 0 < p.ε)
    (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖)
    (hgap : ∀ x, f p.x0 - f x ≤ p.Δ) (K : ℕ) (hK : 6 * p.L * p.Δ / p.ε ^ 2 ≤ K) :
    ‖gradient f ((next p f)^[K] p.x0)‖ ≤ p.ε := by
  by_contra hcon
  have hbig : ∀ t, t ≤ K → p.ε < ‖gradient f ((next p f)^[t] p.x0)‖ := by
    intro t ht
    by_contra hsm
    apply hcon
    have h1 := next_fixed p f ((next p f)^[t] p.x0) (not_lt.mp hsm) (K - t)
    rw [← Function.iterate_add_apply, show K - t + t = K by omega] at h1
    rw [h1]
    exact not_lt.mp hsm
  have hdec : ∀ t, t ≤ K →
      f ((next p f)^[t] p.x0) ≤ f p.x0 - t * (9 / 50 * p.ε ^ 2 / p.L) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hbig t (by omega)
      have h3 := step_descent p f hd hL hε hf hlip _ h2
      rw [Function.iterate_succ_apply']
      have e : next p f ((next p f)^[t] p.x0) = (next p f)^[t] p.x0 - stepSize p •
          direction (quantize (gradient f ((next p f)^[t] p.x0))) := by
        simp only [next, not_le.mpr h2, ↓reduceIte]
      rw [e]
      push_cast
      linarith
  have h1 := hdec K le_rfl
  have h2 := hgap ((next p f)^[K] p.x0)
  have h3 : (K : ℝ) * (9 / 50 * p.ε ^ 2 / p.L) ≤ p.Δ := by linarith
  have h4 : 6 * p.L * p.Δ / p.ε ^ 2 * (9 / 50 * p.ε ^ 2 / p.L) ≤ K * (9 / 50 * p.ε ^ 2 / p.L) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  have h5 : 6 * p.L * p.Δ / p.ε ^ 2 * (9 / 50 * p.ε ^ 2 / p.L) = 27 / 25 * p.Δ := by
    field_simp
    ring
  linarith

end Descent

theorem upper_bound (p : Params) (hp : spec.valid p) (f : Point p → ℝ)
    (O : Oracle (Point p × Encoder p) (Message p)) (hO : spec.admissible p f O) :
    spec.successful p f (fun seed : (quantizedGd p).Seed × ((k : ℕ) → O.Seed k) =>
      execute O (quantizedGd p)
        (fun _ => ⌈5 * (p.d : ℝ) / p.B⌉₊ * ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊) seed.1 seed.2)
      ⟨((quantizedGd p).law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨hd, hB, hL, hΔ, hε⟩ := hp
  obtain ⟨hf, hlip, hgap, hans⟩ := hO
  have hBr : (0 : ℝ) < p.B := by exact_mod_cast hB
  have hdr : (0 : ℝ) < p.d := by exact_mod_cast hd
  have hb : 0 < blocks p := Nat.ceil_pos.mpr (by positivity)
  have hm : 5 * p.d ≤ p.B * blocks p := by
    have h1 : 5 * (p.d : ℝ) / p.B ≤ blocks p := Nat.le_ceil _
    rw [div_le_iff₀ hBr] at h1
    have h2 : ((5 * p.d : ℕ) : ℝ) ≤ ((p.B * blocks p : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have hrun : ∀ seed : (quantizedGd p).Seed × ((k : ℕ) → O.Seed k),
      execute O (quantizedGd p)
        (fun _ => ⌈5 * (p.d : ℝ) / p.B⌉₊ * ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊) seed.1 seed.2 =
      (next p f)^[⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊] p.x0 := by
    intro seed
    rw [execute_eq_of_answer_eq O (reply p f) (fun k q s => hans k s q) (quantizedGd p),
      execute_iterate]
    obtain ⟨acc, h⟩ := outer_run p f hd hm hb ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊
    change (quantizedGd p).output ((step p f)^[blocks p * ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊]
      ((p.x0, 0, fun _ => blank p) : St p)) = _
    rw [h]
    rfl
  have hfin := final_small p f hd hL hΔ hε hf hlip hgap ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊ (Nat.le_ceil _)
  let P : ProbabilityMeasure ((quantizedGd p).Seed × ((k : ℕ) → O.Seed k)) :=
    ⟨((quantizedGd p).law : Measure _).prod (O.law : Measure _), inferInstance⟩
  change Measurable (fun seed : (quantizedGd p).Seed × ((k : ℕ) → O.Seed k) =>
      execute O (quantizedGd p)
        (fun _ => ⌈5 * (p.d : ℝ) / p.B⌉₊ * ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊) seed.1 seed.2) ∧
    Integrable (fun seed : (quantizedGd p).Seed × ((k : ℕ) → O.Seed k) =>
      ‖gradient f (execute O (quantizedGd p)
        (fun _ => ⌈5 * (p.d : ℝ) / p.B⌉₊ * ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊) seed.1 seed.2)‖)
      (P : Measure _) ∧
    (∫ seed : (quantizedGd p).Seed × ((k : ℕ) → O.Seed k),
      ‖gradient f (execute O (quantizedGd p)
        (fun _ => ⌈5 * (p.d : ℝ) / p.B⌉₊ * ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊) seed.1 seed.2)‖
      ∂(P : Measure _)) ≤ p.ε
  simp only [hrun]
  refine ⟨measurable_const, integrable_const _, ?_⟩
  rw [integral_const]
  simp only [probReal_univ, one_smul]
  exact hfin

end LongTails.Proofs.BitBudgetQuantizedGd
