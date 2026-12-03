import LongTails.Algorithms.FlatPreferenceSearch
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Setups.FlatPreferenceConvex

namespace LongTails.Proofs.PreferenceSearchCosts

lemma copies_calls {Q X Y : Type} (A : Block Q X Y) (n : ℕ) :
    (A.copies n).calls = n*A.calls := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => change (A.copies n).calls + A.calls = _; rw [ih,Nat.succ_mul]

lemma iterate_calls {Q X : Type} (A : ℕ → Block Q X X) (n : ℕ) :
    (Block.iterate A n).calls = ∑ i ∈ Finset.range n, (A i).calls := by
  induction n with
  | zero => simp [Block.iterate,Block.pure,Block.draw]
  | succ n ih =>
    change (A n).calls + (Block.iterate A n).calls = _
    rw [ih,Finset.sum_range_succ,Nat.add_comm]

lemma score_calls {d : ℕ} (n : ℕ) : (repeatedScore (d := d) n).calls = n := by
  change ((Block.ask id _).copies n).calls = _
  rw [copies_calls]; exact Nat.mul_one n

lemma scanLevel_calls {d : ℕ} [NeZero d] (M n K : ℕ) (h t : ℝ) :
    (scanLevel (d := d) M n K h t).calls = (K+1)*M*n := by
  change ((scoutingBlock (d := d) M n t).copies (K+1)).calls = _
  rw [copies_calls]
  change (K+1)*((scout (d := d) n t).copies M).calls = _
  rw [copies_calls]
  change _ * (_*((repeatedScore (d := d) n).calls+0)) = _
  simp [score_calls,Nat.mul_assoc]

lemma growthLevel_calls {d : ℕ} [NeZero d] (N n K : ℕ) (c : ℝ) (q : ℕ) :
    (growthLevel (d := d) N n K c q).calls = (K+1)*(N+n) := by
  change ((growthCandidate (d := d) N n c q).copies (K+1)).calls = _
  rw [copies_calls]
  change (K+1)*((repeatedScore (d := d) n).calls+((directionSample (d := d)).copies N).calls) = _
  rw [score_calls,copies_calls]
  change (K+1)*(n+N*1) = _
  rw [Nat.mul_one,Nat.add_comm n]

lemma descent_calls {d : ℕ} [NeZero d] (N : ℕ) (ε cutoff s : ℝ) :
    (descent (d := d) N ε cutoff s).calls = N := by
  change (Block.iterate (fun _ => descentStep (d := d) N) N).calls = _
  rw [iterate_calls]
  change ∑ _i ∈ Finset.range N, 1 = _
  simp

lemma dyadic_cover {a : ℝ} (ha : 1 ≤ a) :
    a ≤ (2:ℝ)^Nat.clog 2 ⌈a⌉₊ ∧ (2:ℝ)^Nat.clog 2 ⌈a⌉₊ ≤ 2*a := by
  let n := Nat.clog 2 ⌈a⌉₊
  have hlow : (⌈a⌉₊ : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈a⌉₊
  refine ⟨(Nat.le_ceil _).trans hlow,?_⟩
  change (2:ℝ)^n ≤ _
  cases he : n with
  | zero => simp; linarith
  | succ k =>
    have hk : ¬ ⌈a⌉₊ ≤ 2^k := fun h => by
      have h' : n ≤ k := Nat.clog_le_of_le_pow h
      omega
    have hlt : (2:ℝ)^k < a := by
      have h := (Nat.lt_ceil).mp (Nat.lt_of_not_ge hk)
      exact_mod_cast h
    rw [pow_succ]; linarith

lemma level_log {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (j : ℕ) :
    Real.log (128*((j:ℝ)+1)*(j+2)/δ) ≤ 4*((j:ℝ)+1)*Real.log (128/δ) := by
  have hL : 1 ≤ Real.log (128/δ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    apply (le_div_iff₀ hδ).mpr
    have h : Real.exp 1 ≤ 4 := Real.exp_one_lt_three.le.trans (by norm_num)
    linarith only [h,mul_le_mul_of_nonneg_left hδ' (Real.exp_pos 1).le]
  have h1 : 0 < (j:ℝ)+1 := by positivity
  have h2 : 0 < (j:ℝ)+2 := by positivity
  rw [show (128*((j:ℝ)+1)*(j+2)/δ) = (128/δ)*(((j:ℝ)+1)*(j+2)) by ring,
    Real.log_mul (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne']
  nlinarith only [Real.log_le_sub_one_of_pos h1,Real.log_le_sub_one_of_pos h2,hL,
    mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg j)]

lemma powers_with_linear_weight (n : ℕ) :
    (∑ j ∈ Finset.range n, (((j:ℝ)+1)^2)/2^j) ≤ 12 := by
  have hh (k : ℕ) : (∑ j ∈ Finset.range k, (((j:ℝ)+1)^2)/2^j) =
      12 - 2*((k:ℝ)^2+4*k+6)/2^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      push_cast
      field_simp
      ring
  rw [hh]
  have h : 0 ≤ 2*((n:ℝ)^2+4*n+6)/2^n := by positivity
  linarith

end LongTails.Proofs.PreferenceSearchCosts
