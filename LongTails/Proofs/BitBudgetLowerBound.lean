import LongTails.Proofs.BitBudgetCounting
import LongTails.Proofs.BitBudgetHard
import LongTails.Proofs.CorruptedFirstOrderLowerBound
import LongTails.Setups.HighDimensionalBitBudgetedSmoothNonconvex
import LongTails.TemplateLowerBound

open MeasureTheory OracleTemplate
open scoped BigOperators ENNReal

namespace LongTails.Proofs.BitBudgetLowerBound

open LongTails.Proofs.BitBudgetLeaves LongTails.Proofs.BitBudgetInstance
open LongTails.Proofs.BitBudgetStationarity LongTails.Proofs.BitBudgetHard
open LongTails.Proofs.BitBudgetCounting
open LongTails.Proofs.BitBudgetProfiles (isq)
open LongTails.Proofs.CorruptedFirstOrderAveraging (some_bad_set)

section Signs

variable {ι : Type}

noncomputable def uvec (n : ℕ) (a : ι → Bool) : ι → ℝ := fun i => sgn (a i) / Real.sqrt n

lemma nsq_uvec (S : Finset ι) (hS : 0 < S.card) (a : ι → Bool) : nsq S (uvec S.card a) = 1 := by
  unfold nsq uvec
  have h : ∀ i ∈ S, (sgn (a i) / Real.sqrt S.card) ^ 2 = 1 / (S.card : ℝ) := by
    intro i _
    rw [div_pow, sgn_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < S.card := by exact_mod_cast hS
  field_simp

lemma nsq_uvec_le (S : Finset ι) (a : ι → Bool) : nsq S (uvec S.card a) ≤ 1 := by
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    simp [nsq]
  · exact (nsq_uvec S h a).le

variable [Fintype ι]

lemma dot_uvec (S : Finset ι) (n : ℕ) (a : ι → Bool) (p : ι → ℝ) :
    dot S (uvec n a) p = ∑ i, sgn (a i) * (msk S p i / Real.sqrt n) := by
  have h1 : ∑ i ∈ S, sgn (a i) * (msk S p i / Real.sqrt n) =
      ∑ i, sgn (a i) * (msk S p i / Real.sqrt n) :=
    Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [msk, hi])
  rw [← h1]
  unfold dot uvec
  exact Finset.sum_congr rfl fun i hi => by simp only [msk, hi, ↓reduceIte]; ring

lemma sq_msk_sum (S : Finset ι) (n : ℕ) (p : ι → ℝ) :
    ∑ i, (msk S p i / Real.sqrt n) ^ 2 = nsq S p / n := by
  have h : ∀ i, (msk S p i / Real.sqrt n) ^ 2 = msk S p i ^ 2 / n := fun i => by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [h]
  rw [← Finset.sum_div, ← nsq_univ_msk S p]
  rfl

lemma card_signs [DecidableEq ι] : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool]
  push_cast
  rfl

theorem cert_count [DecidableEq ι] (S : Finset ι) (hS : 0 < S.card) (p : ι → ℝ)
    [DecidablePred fun a : ι → Bool => 1 / 8 < qv S (uvec S.card a) p] :
    ((Finset.univ.filter fun a : ι → Bool => 1 / 8 < qv S (uvec S.card a) p).card : ℝ) ≤
      Real.exp (-(S.card / 128)) * Fintype.card (ι → Bool) := by
  classical
  have hD : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hν := nsq_nonneg S p
  have hR : 0 < Real.sqrt (1 + nsq S p) := Real.sqrt_pos.mpr (by linarith)
  have hR2 : Real.sqrt (1 + nsq S p) ^ 2 = 1 + nsq S p := Real.sq_sqrt (by linarith)
  let y : ι → ℝ := fun i => msk S p i / Real.sqrt S.card
  have hy : ∑ i, y i ^ 2 = nsq S p / S.card := sq_msk_sum S S.card p
  have hsub : (Finset.univ.filter fun a : ι → Bool => 1 / 8 < qv S (uvec S.card a) p) ⊆
      Finset.univ.filter fun a : ι → Bool =>
        Real.sqrt (1 + nsq S p) / 8 ≤ ∑ i, sgn (a i) * y i := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    have h1 := ha.2
    unfold qv rv at h1
    rw [dot_uvec] at h1
    have h2 : isq (1 + nsq S p) = (Real.sqrt (1 + nsq S p))⁻¹ := rfl
    rw [h2] at h1
    have h3 := mul_lt_mul_of_pos_right h1 hR
    rw [mul_assoc, inv_mul_cancel₀ hR.ne', mul_one] at h3
    linarith
  have hcard : ((Finset.univ.filter fun a : ι → Bool =>
      1 / 8 < qv S (uvec S.card a) p).card : ℝ) ≤
      (Finset.univ.filter fun a : ι → Bool =>
        Real.sqrt (1 + nsq S p) / 8 ≤ ∑ i, sgn (a i) * y i).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hch := chernoff_count y ((S.card : ℝ) / (8 * Real.sqrt (1 + nsq S p)))
    (Real.sqrt (1 + nsq S p) / 8) (by positivity)
  have e1 : (S.card : ℝ) / (8 * Real.sqrt (1 + nsq S p)) * (Real.sqrt (1 + nsq S p) / 8) =
      S.card / 128 + S.card / 128 := by
    field_simp
    ring
  have e2 : ((S.card : ℝ) / (8 * Real.sqrt (1 + nsq S p))) ^ 2 * (∑ i, y i ^ 2) / 2 ≤
      S.card / 128 := by
    rw [hy]
    have e3 : ((S.card : ℝ) / (8 * Real.sqrt (1 + nsq S p))) ^ 2 * (nsq S p / S.card) / 2 =
        S.card / 128 * (nsq S p / (1 + nsq S p)) := by
      rw [div_pow, mul_pow, hR2]
      field_simp
      ring
    rw [e3]
    have e4 : nsq S p / (1 + nsq S p) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    nlinarith
  rw [e1, Real.exp_add] at hch
  have h2 := hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e2) (by positivity))
  have hE := Real.exp_pos ((S.card : ℝ) / 128)
  have h3 := mul_le_mul_of_nonneg_right hcard (mul_pos hE hE).le
  have h4 : ((Finset.univ.filter fun a : ι → Bool =>
      1 / 8 < qv S (uvec S.card a) p).card : ℝ) * Real.exp ((S.card : ℝ) / 128) ≤
      2 ^ Fintype.card ι := by
    refine le_of_mul_le_mul_right ?_ hE
    linarith
  rw [Real.exp_neg, card_signs, ← div_eq_inv_mul, le_div_iff₀ hE]
  exact h4

theorem gate_count [DecidableEq ι] (X : Finset ι) (hX : 0 < X.card) (p : ι → ℝ)
    [DecidablePred fun a : ι → Bool => nsq X (p - (2 : ℝ) • uvec X.card a) < 2] :
    ((Finset.univ.filter fun a : ι → Bool =>
      nsq X (p - (2 : ℝ) • uvec X.card a) < 2).card : ℝ) ≤
      Real.exp (-(X.card / 8)) * Fintype.card (ι → Bool) := by
  classical
  have hm : (0 : ℝ) < X.card := by exact_mod_cast hX
  have hν := nsq_nonneg X p
  let y : ι → ℝ := fun i => msk X p i / Real.sqrt X.card
  have hy : ∑ i, y i ^ 2 = nsq X p / X.card := sq_msk_sum X X.card p
  have hexp : ∀ a : ι → Bool, nsq X (p - (2 : ℝ) • uvec X.card a) =
      nsq X p - 4 * dot X (uvec X.card a) p + 4 := by
    intro a
    have h1 := nsq_line X p (uvec X.card a) (-2)
    have e : p + (-2 : ℝ) • uvec X.card a = p - (2 : ℝ) • uvec X.card a := by
      rw [neg_smul, sub_eq_add_neg]
    rw [e, nsq_uvec X hX, dot_comm X p] at h1
    rw [h1]
    ring
  have hsub : (Finset.univ.filter fun a : ι → Bool =>
      nsq X (p - (2 : ℝ) • uvec X.card a) < 2) ⊆
      Finset.univ.filter fun a : ι → Bool => (nsq X p + 2) / 4 ≤ ∑ i, sgn (a i) * y i := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    have h1 := ha.2
    rw [hexp, dot_uvec] at h1
    linarith
  have hcard : ((Finset.univ.filter fun a : ι → Bool =>
      nsq X (p - (2 : ℝ) • uvec X.card a) < 2).card : ℝ) ≤
      (Finset.univ.filter fun a : ι → Bool =>
        (nsq X p + 2) / 4 ≤ ∑ i, sgn (a i) * y i).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hch := chernoff_count y ((X.card : ℝ) / 4) ((nsq X p + 2) / 4) (by positivity)
  have e1 : (X.card : ℝ) / 4 * ((nsq X p + 2) / 4) = X.card / 8 + X.card * nsq X p / 16 := by
    ring
  have e2 : ((X.card : ℝ) / 4) ^ 2 * (∑ i, y i ^ 2) / 2 ≤ X.card * nsq X p / 16 := by
    rw [hy]
    have e3 : ((X.card : ℝ) / 4) ^ 2 * (nsq X p / X.card) / 2 = X.card * nsq X p / 32 := by
      field_simp
      ring
    rw [e3]
    nlinarith [mul_nonneg hm.le hν]
  rw [e1, Real.exp_add] at hch
  have h2 := hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e2) (by positivity))
  have hE := Real.exp_pos ((X.card : ℝ) / 8)
  have hE2 := Real.exp_pos ((X.card : ℝ) * nsq X p / 16)
  have h3 := mul_le_mul_of_nonneg_right hcard (mul_pos hE hE2).le
  have h4 : ((Finset.univ.filter fun a : ι → Bool =>
      nsq X (p - (2 : ℝ) • uvec X.card a) < 2).card : ℝ) * Real.exp ((X.card : ℝ) / 8) ≤
      2 ^ Fintype.card ι := by
    refine le_of_mul_le_mul_right ?_ hE2
    linarith
  rw [Real.exp_neg, card_signs, ← div_eq_inv_mul, le_div_iff₀ hE]
  exact h4

end Signs

section Family

variable {ι : Type} [Fintype ι]

abbrev Sig (T : ℕ) (ι : Type) := Fin T ⊕ Fin T → ι → Bool

noncomputable def inst (blk : ι → ℕ) (T : ℕ) (w : Sig T ι) : Inst ι where
  u j := if h : j < T then uvec (blockSet blk j).card (w (Sum.inl ⟨j, h⟩)) else 0
  v j := if h : j < T then uvec (workSet blk T).card (w (Sum.inr ⟨j, h⟩)) else 0

lemma inst_u (blk : ι → ℕ) (T : ℕ) (w : Sig T ι) {j : ℕ} (hj : j < T) :
    (inst blk T w).u j = uvec (blockSet blk j).card (w (Sum.inl ⟨j, hj⟩)) := by
  simp only [inst, hj, ↓reduceDIte]

lemma inst_v (blk : ι → ℕ) (T : ℕ) (w : Sig T ι) {j : ℕ} (hj : j < T) :
    (inst blk T w).v j = uvec (workSet blk T).card (w (Sum.inr ⟨j, hj⟩)) := by
  simp only [inst, hj, ↓reduceDIte]

lemma inst_ok (blk : ι → ℕ) (T : ℕ) (w : Sig T ι) : (inst blk T w).Ok blk T where
  hu j := by
    by_cases h : j < T
    · rw [inst_u blk T w h]
      exact nsq_uvec_le _ _
    · have e : (inst blk T w).u j = 0 := by simp only [inst, h, ↓reduceDIte]
      rw [e]
      simp [nsq]
  hv j := by
    by_cases h : j < T
    · rw [inst_v blk T w h]
      exact nsq_uvec_le _ _
    · have e : (inst blk T w).v j = 0 := by simp only [inst, h, ↓reduceDIte]
      rw [e]
      simp [nsq]

lemma inst_zeroU_update (blk : ι → ℕ) (T : ℕ) (w : Sig T ι) {j : ℕ} (hj : j < T)
    (c : ι → Bool) :
    (inst blk T (Function.update w (Sum.inl ⟨j, hj⟩) c)).zeroU j = (inst blk T w).zeroU j := by
  have hu : Function.update (inst blk T (Function.update w (Sum.inl ⟨j, hj⟩) c)).u j 0 =
      Function.update (inst blk T w).u j 0 := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      by_cases hT : i < T
      · rw [inst_u _ _ _ hT, inst_u _ _ _ hT, Function.update_of_ne]
        intro h
        apply hi
        simpa using h
      · simp only [inst, hT, ↓reduceDIte]
  have hv : (inst blk T (Function.update w (Sum.inl ⟨j, hj⟩) c)).v = (inst blk T w).v := by
    funext i
    by_cases hT : i < T
    · rw [inst_v _ _ _ hT, inst_v _ _ _ hT, Function.update_of_ne (by simp)]
    · simp only [inst, hT, ↓reduceDIte]
  unfold Inst.zeroU
  rw [hu, hv]

lemma inst_zeroV_update (blk : ι → ℕ) (T : ℕ) (w : Sig T ι) {j : ℕ} (hj : j < T)
    (c : ι → Bool) :
    (inst blk T (Function.update w (Sum.inr ⟨j, hj⟩) c)).zeroV j = (inst blk T w).zeroV j := by
  have hv : Function.update (inst blk T (Function.update w (Sum.inr ⟨j, hj⟩) c)).v j 0 =
      Function.update (inst blk T w).v j 0 := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      by_cases hT : i < T
      · rw [inst_v _ _ _ hT, inst_v _ _ _ hT, Function.update_of_ne]
        intro h
        apply hi
        simpa using h
      · simp only [inst, hT, ↓reduceDIte]
  have hu : (inst blk T (Function.update w (Sum.inr ⟨j, hj⟩) c)).u = (inst blk T w).u := by
    funext i
    by_cases hT : i < T
    · rw [inst_u _ _ _ hT, inst_u _ _ _ hT, Function.update_of_ne (by simp)]
    · simp only [inst, hT, ↓reduceDIte]
  unfold Inst.zeroV
  rw [hu, hv]

noncomputable def model (blk : ι → ℕ) (T : ℕ) (a s : ℝ) (x0 : EuclideanSpace ℝ ι) (R : Type) :
    Model (Inst ι) (EuclideanSpace ℝ ι × (ℝ × EuclideanSpace ℝ ι → R)) R (EuclideanSpace ℝ ι) where
  ora h q := q.2 (hardFn blk T h a s x0 q.1, gradient (hardFn blk T h a s x0) q.1)
  pt q := q.1
  cert j h x := 1 / 8 < qv (blockSet blk j) (h.u j) (coords s x0 x)
  gate j h x := nsq (workSet blk T) (coords s x0 x - (2 : ℝ) • h.v j) < 2
  zu j h := h.zeroU j
  zv j h := h.zeroV j
  iso_u j h q hc hg := by
    have e := hard_iso blk T h (h.zeroU j) a s x0 q.1
      (fun η => FJ_congr_u blk T h j _ η (not_lt.mp hc) (not_lt.mp hg))
    change q.2 (hardFn blk T h a s x0 q.1, gradient (hardFn blk T h a s x0) q.1) =
      q.2 (hardFn blk T (h.zeroU j) a s x0 q.1, gradient (hardFn blk T (h.zeroU j) a s x0) q.1)
    rw [e.1, e.2]
  iso_v j h q hn := by
    rw [not_or] at hn
    have e := hard_iso blk T h (h.zeroV j) a s x0 q.1
      (fun η => FJ_congr_v blk T h j (Nat.pos_of_ne_zero hn.1) _ η
        ((not_lt.mp hn.2).trans (by norm_num)))
    change q.2 (hardFn blk T h a s x0 q.1, gradient (hardFn blk T h a s x0) q.1) =
      q.2 (hardFn blk T (h.zeroV j) a s x0 q.1, gradient (hardFn blk T (h.zeroV j) a s x0) q.1)
    rw [e.1, e.2]

noncomputable def hardOracle {H : Type} {Q R P : Type} (M : Model H Q R P) (h : H) : Oracle Q R where
  answer _ q _ := M.ora h q.2

lemma run_eq {H : Type} {Q R P : Type} (M : Model H Q R P) (A : Algorithm Q R P) (h : H)
    (N : ℕ) (z : A.Seed) (ξ : (k : ℕ) → (hardOracle M h).Seed k) :
    execute (hardOracle M h) A (fun _ => N) z ξ = A.output (st M A z h N) := by
  have hξ : ξ = fun _ => () := rfl
  rw [hξ]
  exact execute_iterate (M.ora h) A N z

end Family

section Count

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [Fintype R] [Inhabited R]
  (blk : ι → ℕ) (T : ℕ) (a s : ℝ) (x0 : EuclideanSpace ℝ ι)
  (A : Algorithm (EuclideanSpace ℝ ι × (ℝ × EuclideanSpace ℝ ι → R)) R (EuclideanSpace ℝ ι))

omit [Fintype R] [Inhabited R] in
theorem bad1_count (z : A.Seed) (N : ℕ) {j : ℕ} (hj : j < T) (hS : 0 < (blockSet blk j).card)
    [DecidablePred fun w : Sig T ι => Bad1 (model blk T a s x0 R) A z N j (inst blk T w)] :
    ((Finset.univ.filter fun w : Sig T ι =>
      Bad1 (model blk T a s x0 R) A z N j (inst blk T w)).card : ℝ) ≤
      (N + 1) * Real.exp (-((blockSet blk j).card / 128)) * Fintype.card (Sig T ι) := by
  classical
  let S : Sig T ι → Finset (ι → Bool) := fun w =>
    (Finset.range (N + 1)).biUnion fun t => Finset.univ.filter fun c : ι → Bool =>
      1 / 8 < qv (blockSet blk j) (uvec (blockSet blk j).card c)
        (coords s x0 (probe (model blk T a s x0 R) A z N ((inst blk T w).zeroU j) t))
  refine fiber_count_real (Sum.inl ⟨j, hj⟩) _ S _ (by positivity) ?_ ?_ ?_
  · intro w
    have h := card_biUnion_le_mul (Finset.range (N + 1)) (fun t =>
      Finset.univ.filter fun c : ι → Bool =>
        1 / 8 < qv (blockSet blk j) (uvec (blockSet blk j).card c)
          (coords s x0 (probe (model blk T a s x0 R) A z N ((inst blk T w).zeroU j) t)))
      (Real.exp (-((blockSet blk j).card / 128)) * Fintype.card (ι → Bool))
      (fun t _ => cert_count _ hS _)
    rw [Finset.card_range] at h
    push_cast at h
    rw [mul_assoc]
    exact h
  · intro w c
    simp only [S, inst_zeroU_update blk T w hj c]
  · intro w hb
    obtain ⟨t, ht, hc⟩ := bad1_mem (model blk T a s x0 R) A z N j _ hb
    rw [Finset.mem_biUnion]
    refine ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change 1 / 8 < qv (blockSet blk j) ((inst blk T w).u j)
      (coords s x0 (probe (model blk T a s x0 R) A z N ((inst blk T w).zeroU j) t)) at hc
    rw [inst_u blk T w hj] at hc
    exact hc

theorem bad2_count (z : A.Seed) (N n : ℕ) {j : ℕ} (hj : j < T) (hX : 0 < (workSet blk T).card)
    [DecidablePred fun w : Sig T ι => Bad2 (model blk T a s x0 R) A z N n j (inst blk T w)] :
    ((Finset.univ.filter fun w : Sig T ι =>
      Bad2 (model blk T a s x0 R) A z N n j (inst blk T w)).card : ℝ) ≤
      (N + 1) * ((n + 1) * ((Fintype.card R : ℝ) ^ n *
        Real.exp (-((workSet blk T).card / 8)))) * Fintype.card (Sig T ι) := by
  classical
  let G : Sig T ι → ℕ → ℕ → (Fin n → R) → Finset (ι → Bool) := fun w τ k rs =>
    Finset.univ.filter fun c : ι → Bool =>
      nsq (workSet blk T) (coords s x0 ((model blk T a s x0 R).pt
        (A.query (adv A (st (model blk T a s x0 R) A z ((inst blk T w).zeroV j) τ)
          (ext rs) k)).2) - (2 : ℝ) • uvec (workSet blk T).card c) < 2
  let S : Sig T ι → Finset (ι → Bool) := fun w =>
    (Finset.range (N + 1)).biUnion fun τ => (Finset.range (n + 1)).biUnion fun k =>
      (Finset.univ : Finset (Fin n → R)).biUnion fun rs => G w τ k rs
  refine fiber_count_real (Sum.inr ⟨j, hj⟩) _ S _ (by positivity) ?_ ?_ ?_
  · intro w
    have h3 : ∀ τ k, (((Finset.univ : Finset (Fin n → R)).biUnion fun rs => G w τ k rs).card : ℝ) ≤
        (Fintype.card R : ℝ) ^ n *
          (Real.exp (-((workSet blk T).card / 8)) * Fintype.card (ι → Bool)) := by
      intro τ k
      have h := card_biUnion_le_mul (Finset.univ : Finset (Fin n → R)) (fun rs => G w τ k rs)
        (Real.exp (-((workSet blk T).card / 8)) * Fintype.card (ι → Bool))
        (fun rs _ => gate_count _ hX _)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
      push_cast at h
      exact h
    have h2 : ∀ τ, (((Finset.range (n + 1)).biUnion fun k =>
        (Finset.univ : Finset (Fin n → R)).biUnion fun rs => G w τ k rs).card : ℝ) ≤
        (n + 1) * ((Fintype.card R : ℝ) ^ n *
          (Real.exp (-((workSet blk T).card / 8)) * Fintype.card (ι → Bool))) := by
      intro τ
      have h := card_biUnion_le_mul (Finset.range (n + 1)) (fun k =>
        (Finset.univ : Finset (Fin n → R)).biUnion fun rs => G w τ k rs) _ (fun k _ => h3 τ k)
      rw [Finset.card_range] at h
      push_cast at h
      exact h
    have h1 := card_biUnion_le_mul (Finset.range (N + 1)) (fun τ =>
      (Finset.range (n + 1)).biUnion fun k =>
        (Finset.univ : Finset (Fin n → R)).biUnion fun rs => G w τ k rs) _ (fun τ _ => h2 τ)
    rw [Finset.card_range] at h1
    push_cast at h1
    refine h1.trans (le_of_eq ?_)
    ring
  · intro w c
    simp only [S, G, inst_zeroV_update blk T w hj c]
  · intro w hb
    obtain ⟨τ, k, hτ, hk, rs, hg⟩ := bad2_mem (model blk T a s x0 R) A z N n j _ hb
    simp only [S, G, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and,
      Finset.mem_filter]
    refine ⟨τ, by omega, k, by omega, rs, ?_⟩
    change nsq (workSet blk T) (coords s x0 ((model blk T a s x0 R).pt
        (A.query (adv A (st (model blk T a s x0 R) A z ((inst blk T w).zeroV j) τ)
          (ext rs) k)).2) - (2 : ℝ) • (inst blk T w).v j) < 2 at hg
    rw [inst_v blk T w hj] at hg
    exact hg

theorem bad_count (z : A.Seed) (N n : ℕ) (D : ℝ)
    (hD : ∀ j, j < T → 0 < (blockSet blk j).card ∧ D ≤ (blockSet blk j).card)
    (hX : 0 < (workSet blk T).card)
    [DecidablePred fun w : Sig T ι => ∃ j, j < T ∧
      (Bad1 (model blk T a s x0 R) A z N j (inst blk T w) ∨
        Bad2 (model blk T a s x0 R) A z N n j (inst blk T w))] :
    ((Finset.univ.filter fun w : Sig T ι => ∃ j, j < T ∧
      (Bad1 (model blk T a s x0 R) A z N j (inst blk T w) ∨
        Bad2 (model blk T a s x0 R) A z N n j (inst blk T w))).card : ℝ) ≤
      T * ((N + 1) * Real.exp (-(D / 128)) + (N + 1) * ((n + 1) * ((Fintype.card R : ℝ) ^ n *
        Real.exp (-((workSet blk T).card / 8))))) * Fintype.card (Sig T ι) := by
  classical
  have hsub : (Finset.univ.filter fun w : Sig T ι => ∃ j, j < T ∧
      (Bad1 (model blk T a s x0 R) A z N j (inst blk T w) ∨
        Bad2 (model blk T a s x0 R) A z N n j (inst blk T w))) ⊆
      (Finset.range T).biUnion fun j =>
        (Finset.univ.filter fun w : Sig T ι =>
          Bad1 (model blk T a s x0 R) A z N j (inst blk T w)) ∪
        (Finset.univ.filter fun w : Sig T ι =>
          Bad2 (model blk T a s x0 R) A z N n j (inst blk T w)) := by
    intro w hw
    obtain ⟨j, hj, hb⟩ := (Finset.mem_filter.mp hw).2
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hb with hb | hb
    · exact Or.inl ⟨Finset.mem_univ _, hb⟩
    · exact Or.inr ⟨Finset.mem_univ _, hb⟩
  have h1 : ((Finset.univ.filter fun w : Sig T ι => ∃ j, j < T ∧
      (Bad1 (model blk T a s x0 R) A z N j (inst blk T w) ∨
        Bad2 (model blk T a s x0 R) A z N n j (inst blk T w))).card : ℝ) ≤
      (((Finset.range T).biUnion fun j =>
        (Finset.univ.filter fun w : Sig T ι =>
          Bad1 (model blk T a s x0 R) A z N j (inst blk T w)) ∪
        (Finset.univ.filter fun w : Sig T ι =>
          Bad2 (model blk T a s x0 R) A z N n j (inst blk T w))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := card_biUnion_le_mul (Finset.range T) (fun j =>
        (Finset.univ.filter fun w : Sig T ι =>
          Bad1 (model blk T a s x0 R) A z N j (inst blk T w)) ∪
        (Finset.univ.filter fun w : Sig T ι =>
          Bad2 (model blk T a s x0 R) A z N n j (inst blk T w)))
    (((N + 1) * Real.exp (-(D / 128)) + (N + 1) * ((n + 1) * ((Fintype.card R : ℝ) ^ n *
        Real.exp (-((workSet blk T).card / 8))))) * Fintype.card (Sig T ι)) (by
      intro j hj
      have hjT := Finset.mem_range.mp hj
      have hu : (((Finset.univ.filter fun w : Sig T ι =>
          Bad1 (model blk T a s x0 R) A z N j (inst blk T w)) ∪
        (Finset.univ.filter fun w : Sig T ι =>
          Bad2 (model blk T a s x0 R) A z N n j (inst blk T w))).card : ℝ) ≤
          ((Finset.univ.filter fun w : Sig T ι =>
            Bad1 (model blk T a s x0 R) A z N j (inst blk T w)).card : ℝ) +
          ((Finset.univ.filter fun w : Sig T ι =>
            Bad2 (model blk T a s x0 R) A z N n j (inst blk T w)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hb1 := bad1_count blk T a s x0 A z N hjT (hD j hjT).1
      have hb2 := bad2_count blk T a s x0 A z N n hjT hX
      have hexp : Real.exp (-((blockSet blk j).card / 128)) ≤ Real.exp (-(D / 128)) := by
        apply Real.exp_le_exp.mpr
        have := (hD j hjT).2
        linarith
      have hW : (0 : ℝ) ≤ Fintype.card (Sig T ι) := Nat.cast_nonneg _
      have hb1' : (N + 1) * Real.exp (-((blockSet blk j).card / 128)) *
          Fintype.card (Sig T ι) ≤ (N + 1) * Real.exp (-(D / 128)) * Fintype.card (Sig T ι) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hW
      linarith)
  rw [Finset.card_range] at h2
  refine (h1.trans h2).trans (le_of_eq ?_)
  ring

end Count

section Final

open LongTails.Setups.BitBudgetedSmoothNonconvex

def blkOf (D : ℕ) {d : ℕ} (i : Fin d) : ℕ := i.val / D

lemma block_card {d D : ℕ} (hD : 0 < D) {j : ℕ} (h : (j + 1) * D ≤ d) :
    D ≤ (blockSet (blkOf D (d := d)) j).card := by
  have he : (j + 1) * D = j * D + D := by ring
  have hd : 0 < d := by omega
  refine Finset.le_card_of_inj_on_range
    (fun k => (⟨(j * D + k) % d, Nat.mod_lt _ hd⟩ : Fin d)) ?_ ?_
  · intro k hk
    have hlt : j * D + k < d := by omega
    have hmem : ∀ i : Fin d, i.val / D = j → i ∈ blockSet (blkOf D (d := d)) j := by
      intro i hi
      unfold blockSet
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    apply hmem
    change (j * D + k) % d / D = j
    rw [Nat.mod_eq_of_lt hlt, add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hk,
      zero_add]
  · intro k hk k' hk' hkk
    have h1 : j * D + k < d := by omega
    have h2 : j * D + k' < d := by omega
    have h3 := congrArg Fin.val hkk
    simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h3
    omega

lemma work_card {d D : ℕ} (hD : 0 < D) (T : ℕ) (hd : 0 < d) :
    d - T * D ≤ (workSet (blkOf D (d := d)) T).card := by
  refine Finset.le_card_of_inj_on_range
    (fun k => (⟨(T * D + k) % d, Nat.mod_lt _ hd⟩ : Fin d)) ?_ ?_
  · intro k hk
    have hlt : T * D + k < d := by omega
    have hmem : ∀ i : Fin d, T ≤ i.val / D → i ∈ workSet (blkOf D (d := d)) T := by
      intro i hi
      unfold workSet
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    apply hmem
    change T ≤ (T * D + k) % d / D
    rw [Nat.mod_eq_of_lt hlt, Nat.le_div_iff_mul_le hD]
    omega
  · intro k hk k' hk' hkk
    have h1 : T * D + k < d := by omega
    have h2 : T * D + k' < d := by omega
    have h3 := congrArg Fin.val hkk
    simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h3
    omega

lemma two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h2 k
    _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]

lemma numeric_half {T N n d l B : ℕ} {m Dr : ℝ} (hl : 2 * d < 2 ^ l)
    (hdim : 1024 * T * l ≤ d) (hN : N < T * (n + 2)) (hn : 32 * B * n ≤ d) (hB : 0 < B)
    (hm : (d : ℝ) ≤ 2 * m) (hT : 0 < T) (hl2 : 2 ≤ l) (hDr : 512 * (l : ℝ) ≤ Dr) :
    (T : ℝ) * ((N + 1) * Real.exp (-(Dr / 128)) + (N + 1) * ((n + 1) * (((2 : ℝ) ^ B) ^ n *
      Real.exp (-(m / 8))))) ≤ 1 / 2 := by
  have hd2048 : 2048 ≤ d := by
    have : 1024 * 1 * 2 ≤ 1024 * T * l := by gcongr; omega
    omega
  have hTd : T ≤ d := by
    have : 1024 * T * 2 ≤ 1024 * T * l := by gcongr
    omega
  have hnd : n + 2 ≤ d := by
    have : 32 * 1 * n ≤ 32 * B * n := by gcongr; omega
    omega
  have hdr : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hE1 : Real.exp (-(Dr / 128)) ≤ Real.exp (-(4 * (l : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hBn : ((B * n : ℕ) : ℝ) ≤ m / 16 := by
    have h1 : ((32 * B * n : ℕ) : ℝ) ≤ d := by exact_mod_cast hn
    push_cast at h1 ⊢
    linarith
  have hml : 4 * (l : ℝ) ≤ m / 16 := by
    have h1 : ((1024 * T * l : ℕ) : ℝ) ≤ d := by exact_mod_cast hdim
    have h2 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    push_cast at h1
    have h3 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    nlinarith
  have hE2 : ((2 : ℝ) ^ B) ^ n * Real.exp (-(m / 8)) ≤ Real.exp (-(4 * (l : ℝ))) := by
    have h1 : ((2 : ℝ) ^ B) ^ n ≤ Real.exp (m / 16) := by
      rw [← pow_mul]
      exact (two_pow_le_exp (B * n)).trans (Real.exp_le_exp.mpr hBn)
    calc ((2 : ℝ) ^ B) ^ n * Real.exp (-(m / 8))
        ≤ Real.exp (m / 16) * Real.exp (-(m / 8)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (m / 16 + -(m / 8)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(4 * (l : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  have hE3 : Real.exp (-(4 * (l : ℝ))) * (16 * (d : ℝ) ^ 4) ≤ 1 := by
    have h1 : (2 * (d : ℝ)) ^ 4 ≤ ((2 : ℝ) ^ l) ^ 4 := by
      have : ((2 * d : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hl.le
      push_cast at this
      exact pow_le_pow_left₀ (by positivity) this 4
    have h2 : ((2 : ℝ) ^ l) ^ 4 ≤ Real.exp (4 * (l : ℝ)) := by
      rw [← pow_mul]
      have := two_pow_le_exp (l * 4)
      push_cast at this
      rw [mul_comm (4 : ℝ)]
      exact this
    have h3 : 16 * (d : ℝ) ^ 4 ≤ Real.exp (4 * (l : ℝ)) := by
      have : (2 * (d : ℝ)) ^ 4 = 16 * (d : ℝ) ^ 4 := by ring
      linarith
    rw [Real.exp_neg]
    rw [inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact h3
  have hE0 := (Real.exp_pos (-(4 * (l : ℝ)))).le
  have hN1 : ((N : ℝ) + 1) ≤ (d : ℝ) * d := by
    have h1 : N + 1 ≤ T * (n + 2) := hN
    have h2 : T * (n + 2) ≤ d * d := Nat.mul_le_mul hTd hnd
    have h3 : ((N + 1 : ℕ) : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    push_cast at h3
    exact h3
  have hTr : (T : ℝ) ≤ d := by exact_mod_cast hTd
  have hnr : (n : ℝ) + 2 ≤ d := by exact_mod_cast hnd
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hmain : (T : ℝ) * ((N + 1) * Real.exp (-(Dr / 128)) + (N + 1) * ((n + 1) *
      (((2 : ℝ) ^ B) ^ n * Real.exp (-(m / 8))))) ≤
      (T : ℝ) * ((N + 1) * ((n + 2) * Real.exp (-(4 * (l : ℝ))))) := by
    refine mul_le_mul_of_nonneg_left ?_ hT0
    have h1 : (N + 1 : ℝ) * Real.exp (-(Dr / 128)) ≤ (N + 1) * Real.exp (-(4 * (l : ℝ))) :=
      mul_le_mul_of_nonneg_left hE1 (by positivity)
    have h2 : (N + 1 : ℝ) * ((n + 1) * (((2 : ℝ) ^ B) ^ n * Real.exp (-(m / 8)))) ≤
        (N + 1) * ((n + 1) * Real.exp (-(4 * (l : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE2 (by positivity)) (by positivity)
    have h3 : (N + 1 : ℝ) * ((n + 2) * Real.exp (-(4 * (l : ℝ)))) =
        (N + 1) * Real.exp (-(4 * (l : ℝ))) + (N + 1) * ((n + 1) * Real.exp (-(4 * (l : ℝ)))) := by
      ring
    linarith
  have hprod : (T : ℝ) * ((N + 1) * (n + 2)) ≤ (d : ℝ) * ((d * d) * d) :=
    mul_le_mul hTr (mul_le_mul hN1 hnr (by positivity) (by positivity)) (by positivity) hdr.le
  have hfin : (T : ℝ) * ((N + 1) * ((n + 2) * Real.exp (-(4 * (l : ℝ))))) ≤
      (d : ℝ) * ((d * d) * d) * Real.exp (-(4 * (l : ℝ))) := by
    have := mul_le_mul_of_nonneg_right hprod hE0
    linarith
  have h16 : (d : ℝ) * ((d * d) * d) * Real.exp (-(4 * (l : ℝ))) ≤ 1 / 16 := by
    have : (d : ℝ) * ((d * d) * d) * Real.exp (-(4 * (l : ℝ))) =
        Real.exp (-(4 * (l : ℝ))) * (16 * (d : ℝ) ^ 4) / 16 := by ring
    rw [this]
    linarith
  linarith

lemma exists_failure (p : Params)
    (hp : LongTails.Setups.HighDimensionalBitBudgetedSmoothNonconvex.spec.valid p)
    (A : Algorithm (Point p × Encoder p) (Message p) (Point p)) (N : ℕ)
    (hN : N ≤ ⌊(1 + (p.d : ℝ) / p.B) * p.L * p.Δ / (2 ^ 72 * p.ε ^ 2)⌋₊) :
    ∃ (f : Point p → ℝ) (O : Oracle (Point p × Encoder p) (Message p)),
      LongTails.Setups.HighDimensionalBitBudgetedSmoothNonconvex.spec.admissible p f O ∧
      ¬LongTails.Setups.HighDimensionalBitBudgetedSmoothNonconvex.spec.successful p f
        (fun z : A.Seed × ((j : ℕ) → O.Seed j) => execute O A (fun _ => N) z.1 z.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  classical
  obtain ⟨⟨hd, hB, hL, hΔ, hε⟩, hT0, hdim⟩ := hp
  have hT1 : 2 ^ 65 * p.ε ^ 2 ≤ p.L * p.Δ := by nlinarith [sq_nonneg p.ε]
  have hK : (0 : ℝ) < 2 ^ 65 * p.ε ^ 2 := by positivity
  have hTpos : 0 < ⌊p.L * p.Δ / (2 ^ 65 * p.ε ^ 2)⌋₊ :=
    Nat.floor_pos.mpr ((one_le_div hK).mpr hT1)
  have hTle : (⌊p.L * p.Δ / (2 ^ 65 * p.ε ^ 2)⌋₊ : ℝ) * (2 ^ 65 * p.ε ^ 2) ≤ p.L * p.Δ :=
    (le_div_iff₀ hK).mp (Nat.floor_le (by positivity))
  have hTlt : p.L * p.Δ < ((⌊p.L * p.Δ / (2 ^ 65 * p.ε ^ 2)⌋₊ : ℝ) + 1) * (2 ^ 65 * p.ε ^ 2) :=
    (div_lt_iff₀ hK).mp (Nat.lt_floor_add_one _)
  generalize hTdef : ⌊p.L * p.Δ / (2 ^ 65 * p.ε ^ 2)⌋₊ = T at hTpos hTle hTlt hdim
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hTpos
  have hl : 2 * p.d < 2 ^ (Nat.log 2 p.d + 2) := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.d
    have h2 : 2 ^ (Nat.log 2 p.d + 2) = 2 ^ (Nat.log 2 p.d).succ * 2 := pow_succ _ _
    rw [h2]
    omega
  generalize hldef : Nat.log 2 p.d + 2 = l at hl hdim
  have hl2 : 2 ≤ l := by omega
  have hDpos : 0 < 512 * l := by omega
  have hTD : 2 * (T * (512 * l)) ≤ p.d := by
    have : 2 * (T * (512 * l)) = 1024 * T * l := by ring
    omega
  have hblock : ∀ j, j < T → 512 * l ≤ (blockSet (blkOf (512 * l) (d := p.d)) j).card := by
    intro j hj
    refine block_card hDpos ?_
    have : (j + 1) * (512 * l) ≤ T * (512 * l) := Nat.mul_le_mul_right _ hj
    omega
  have hwork : p.d ≤ 2 * (workSet (blkOf (512 * l) (d := p.d)) T).card := by
    have := work_card (d := p.d) hDpos T hd
    omega
  have hXpos : 0 < (workSet (blkOf (512 * l) (d := p.d)) T).card := by omega
  have hBr : (0 : ℝ) < p.B := by exact_mod_cast hB
  have hdr : (0 : ℝ) < p.d := by exact_mod_cast hd
  have hn : 32 * p.B * (p.d / (32 * p.B)) ≤ p.d := Nat.mul_div_le _ _
  have hnlt : (p.d : ℝ) < 32 * p.B * ((p.d / (32 * p.B) : ℕ) + 1) := by
    have h1 := Nat.lt_mul_div_succ p.d (show 0 < 32 * p.B by omega)
    have h2 : ((p.d : ℕ) : ℝ) < ((32 * p.B * (p.d / (32 * p.B) + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2
  generalize hndef : p.d / (32 * p.B) = n at hn hnlt
  have hNT : N < T * (n + 2) := by
    have h1 : (N : ℝ) ≤ (1 + (p.d : ℝ) / p.B) * p.L * p.Δ / (2 ^ 72 * p.ε ^ 2) :=
      (Nat.cast_le.mpr hN).trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity)] at h1
    have hq : (0 : ℝ) < 1 + (p.d : ℝ) / p.B := by positivity
    have h2 : 1 + (p.d : ℝ) / p.B < 32 * ((n : ℝ) + 2) := by
      have : (p.d : ℝ) / p.B < 32 * ((n : ℝ) + 1) := by
        rw [div_lt_iff₀ hBr]
        linarith
      linarith
    have h3 : p.L * p.Δ ≤ 2 * (T : ℝ) * (2 ^ 65 * p.ε ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hTr) hK.le]
    have h4 : (N : ℝ) * 128 * (2 ^ 65 * p.ε ^ 2) ≤
        (1 + (p.d : ℝ) / p.B) * (2 * (T : ℝ)) * (2 ^ 65 * p.ε ^ 2) := by
      have e : (N : ℝ) * 128 * (2 ^ 65 * p.ε ^ 2) = N * (2 ^ 72 * p.ε ^ 2) := by ring
      rw [e]
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left h3 hq.le
      linarith
    have h5 : (N : ℝ) * 128 ≤ (1 + (p.d : ℝ) / p.B) * (2 * (T : ℝ)) :=
      le_of_mul_le_mul_right h4 hK
    have h6 : (1 + (p.d : ℝ) / p.B) * (T : ℝ) ≤ 32 * ((n : ℝ) + 2) * T :=
      mul_le_mul_of_nonneg_right h2.le (by linarith)
    have h7 : (N : ℝ) < (T : ℝ) * ((n : ℝ) + 2) := by
      have hpos : (0 : ℝ) < (T : ℝ) * ((n : ℝ) + 2) := by positivity
      nlinarith
    have h8 : ((N : ℕ) : ℝ) < ((T * (n + 2) : ℕ) : ℝ) := by
      push_cast
      exact h7
    exact_mod_cast h8
  have : Inhabited (Message p) := ⟨⟨0, Nat.two_pow_pos p.B⟩⟩
  have hsL : (0 : ℝ) < 36 * 2 ^ 39 * p.ε / p.L := by positivity
  have haL : (0 : ℝ) < 432 * 2 ^ 39 * p.ε ^ 2 / p.L := by positivity
  generalize hsdef : 36 * 2 ^ 39 * p.ε / p.L = s at hsL
  generalize hadef : 432 * 2 ^ 39 * p.ε ^ 2 / p.L = a at haL
  have hsm : 3 * (a * 2 ^ 39 * (s⁻¹) ^ 2) = p.L := by
    rw [← hsdef, ← hadef]
    field_simp
    ring
  have hlg : a / (3 * s) = 4 * p.ε := by
    rw [← hsdef, ← hadef]
    field_simp
    ring
  have hgapc : a * (134 + T * 2 ^ 16) ≤ p.Δ := by
    have h1 : a * (134 + (T : ℝ) * 2 ^ 16) ≤ a * ((T : ℝ) * 2 ^ 17) :=
      mul_le_mul_of_nonneg_left (by nlinarith) haL.le
    have h2 : a * ((T : ℝ) * 2 ^ 17) = 432 * 2 ^ 56 * ((T : ℝ) * p.ε ^ 2) / p.L := by
      rw [← hadef]
      ring
    have h3 : 432 * 2 ^ 56 * ((T : ℝ) * p.ε ^ 2) / p.L ≤ p.Δ := by
      rw [div_le_iff₀ hL]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (sq_nonneg p.ε)]
    linarith
  let blk : Fin p.d → ℕ := blkOf (512 * l)
  let M := model blk T a s p.x0 (Message p)
  let f : Sig T (Fin p.d) → Point p → ℝ := fun w => hardFn blk T (inst blk T w) a s p.x0
  let B : Sig T (Fin p.d) → Set (A.Seed × (ℕ → Unit)) := fun w => {z |
    4 * p.ε ≤ ‖gradient (f w) (execute (hardOracle M (inst blk T w)) A (fun _ => N) z.1 z.2)‖}
  let Q : Measure (ℕ → Unit) := Measure.dirac (fun _ => ())
  let P : Measure (A.Seed × (ℕ → Unit)) := (A.law : Measure _).prod Q
  have hc : 0 < Fintype.card (Sig T (Fin p.d)) := Fintype.card_pos
  have hw (z : A.Seed × (ℕ → Unit)) : (Fintype.card (Sig T (Fin p.d)) : ℝ) / 2 ≤
      ∑ w, if z ∈ B w then (1 : ℝ) else 0 := by
    let bad : Sig T (Fin p.d) → Prop := fun w => ∃ j, j < T ∧
      (Bad1 M A z.1 N j (inst blk T w) ∨ Bad2 M A z.1 N n j (inst blk T w))
    have hbad := bad_count blk T a s p.x0 A z.1 N n ((512 * l : ℕ) : ℝ)
      (fun j hj => ⟨lt_of_lt_of_le hDpos (hblock j hj), by exact_mod_cast hblock j hj⟩) hXpos
    have hnum := numeric_half (m := ((workSet blk T).card : ℝ)) (Dr := ((512 * l : ℕ) : ℝ))
      hl hdim hNT hn hB (by exact_mod_cast hwork) hTpos hl2 (by push_cast; exact le_rfl)
    rw [Fintype.card_fin] at hbad
    push_cast at hbad hnum
    have hW : (0 : ℝ) ≤ Fintype.card (Sig T (Fin p.d)) := Nat.cast_nonneg _
    have hbad2 : ((Finset.univ.filter bad).card : ℝ) ≤
        1 / 2 * Fintype.card (Sig T (Fin p.d)) :=
      hbad.trans (mul_le_mul_of_nonneg_right hnum hW)
    have hpoint (w : Sig T (Fin p.d)) :
        1 ≤ (if bad w then (1 : ℝ) else 0) + (if z ∈ B w then (1 : ℝ) else 0) := by
      by_cases hh : bad w
      · simp only [hh, ↓reduceIte]
        split <;> norm_num
      · have hgood : ∀ j, j < T → ¬Bad1 M A z.1 N j (inst blk T w) ∧
            ¬Bad2 M A z.1 N n j (inst blk T w) := by
          intro j hj
          constructor
          · intro hb
            exact hh ⟨j, hj, Or.inl hb⟩
          · intro hb
            exact hh ⟨j, hj, Or.inr hb⟩
        have hlate := good_late M A z.1 N n T (inst blk T w) hgood (T - 1) (by omega) N le_rfl
        have hnc : ¬M.cert (T - 1) (inst blk T w) (probe M A z.1 N (inst blk T w) N) := by
          intro hcert
          have := hlate hcert
          rw [show T - 1 + 1 = T by omega] at this
          omega
        have hpN : probe M A z.1 N (inst blk T w) N = A.output (st M A z.1 (inst blk T w) N) := by
          simp only [probe, lt_irrefl, ↓reduceIte]
        rw [hpN] at hnc
        have hq : qv (blockSet blk (T - 1)) ((inst blk T w).u (T - 1))
            (coords s p.x0 (A.output (st M A z.1 (inst blk T w) N))) < 1 / 2 := by
          have : qv (blockSet blk (T - 1)) ((inst blk T w).u (T - 1))
              (coords s p.x0 (A.output (st M A z.1 (inst blk T w) N))) ≤ 1 / 8 := not_lt.mp hnc
          linarith
        have hunit : ∀ j, j < T → nsq (blockSet blk j) ((inst blk T w).u j) = 1 := by
          intro j hj
          rw [inst_u blk T w hj]
          exact nsq_uvec _ (lt_of_lt_of_le hDpos (hblock j hj)) _
        have hlarge := hard_large (inst_ok blk T w) hunit haL hsL p.x0
          (A.output (st M A z.1 (inst blk T w) N)) ⟨T - 1, by omega, hq⟩
        rw [hlg] at hlarge
        have hz : z ∈ B w := by
          change 4 * p.ε ≤ ‖gradient (f w)
            (execute (hardOracle M (inst blk T w)) A (fun _ => N) z.1 z.2)‖
          rw [run_eq M A (inst blk T w) N z.1 z.2]
          exact hlarge
        simp only [hh, hz, ↓reduceIte]
        norm_num
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hpoint w)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Finset.sum_boole] at hs
    linarith
  have : IsProbabilityMeasure Q :=
    inferInstanceAs (IsProbabilityMeasure (Measure.dirac (fun _ : ℕ => ())))
  have : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure ((A.law : Measure A.Seed).prod Q))
  obtain ⟨w, hw⟩ := some_bad_set P B hc hw
  refine ⟨f w, hardOracle M (inst blk T w), ⟨d_hard blk T (inst blk T w) a s p.x0, ?_, ?_,
    fun _ _ _ => rfl⟩, ?_⟩
  · intro x y
    have := hard_smooth (inst_ok blk T w) (s := s) haL.le p.x0 x y
    rw [hsm] at this
    exact this
  · intro x
    exact (hard_gap (inst_ok blk T w) (s := s) haL.le p.x0 x).trans hgapc
  intro hs
  obtain ⟨-, hint, hle⟩ := hs
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun z => ‖gradient (f w) (execute (hardOracle M (inst blk T w)) A (fun _ => N) z.1 z.2)‖)
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hint (4 * p.ε)
  have hreal : (1 / 4 : ℝ) < P.real (B w) := by
    have h1 : P (B w) ≠ ⊤ := measure_ne_top _ _
    have h2 := (ENNReal.toReal_lt_toReal (by norm_num) h1).mpr hw
    have h3 : ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 := by norm_num
    rw [h3] at h2
    exact h2
  have hB : P.real (B w) = P.real {z : A.Seed × (ℕ → Unit) |
      4 * p.ε ≤ ‖gradient (f w)
        (execute (hardOracle M (inst blk T w)) A (fun _ => N) z.1 z.2)‖} := rfl
  rw [hB] at hreal
  have hfin : 4 * p.ε * P.real {z : A.Seed × (ℕ → Unit) |
      4 * p.ε ≤ ‖gradient (f w)
        (execute (hardOracle M (inst blk T w)) A (fun _ => N) z.1 z.2)‖} ≤ p.ε :=
    hmark.trans hle
  nlinarith

lemma regime_nonempty :
    ∃ p : Params, LongTails.Setups.HighDimensionalBitBudgetedSmoothNonconvex.spec.valid p := by
  refine ⟨⟨2 ^ 22, 1, 1, 2 ^ 72, 1, 0⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, ?_⟩
  have h1 : ⌊(1 : ℝ) * 2 ^ 72 / (2 ^ 65 * 1 ^ 2)⌋₊ = 128 := by
    rw [show (1 : ℝ) * 2 ^ 72 / (2 ^ 65 * 1 ^ 2) = ((128 : ℕ) : ℝ) by norm_num]
    exact Nat.floor_natCast 128
  have h2 : Nat.log 2 (2 ^ 22) = 22 := Nat.log_pow (by norm_num) 22
  change 1024 * ⌊(1 : ℝ) * 2 ^ 72 / (2 ^ 65 * 1 ^ 2)⌋₊ * (Nat.log 2 (2 ^ 22) + 2) ≤ 2 ^ 22
  rw [h1, h2]
  norm_num

end Final

end LongTails.Proofs.BitBudgetLowerBound
