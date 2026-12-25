import LongTails.Proofs.SeparableLogisticPairRuns.Step

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

lemma Crossing.follow {f g : ℝ → ℝ} {l r x y u v : ℝ} (C : Crossing f l r x y)
    (gc : ContinuousOn g (Icc l r)) (uv : u ≤ v)
    (ends : (∀ a ∈ Icc l r, f a = x → g a ≤ u) ∧ (∀ a ∈ Icc l r, f a = y → v ≤ g a) ∨
      (∀ a ∈ Icc l r, f a = x → v ≤ g a) ∧ (∀ a ∈ Icc l r, f a = y → g a ≤ u)) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Crossing g l' r' u v := by
  apply trim C.order gc uv
  have L := left_mem_Icc.mpr C.order
  have R := right_mem_Icc.mpr C.order
  rcases C.ends with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases ends with ⟨c,d⟩ | ⟨c,d⟩
  · exact Or.inl ⟨c _ L a, d _ R b⟩
  · exact Or.inr ⟨c _ L a, d _ R b⟩
  · exact Or.inr ⟨d _ L a, c _ R b⟩
  · exact Or.inl ⟨d _ L a, c _ R b⟩

namespace Plan

variable (F : Plan)

noncomputable def P : ℕ := ⌊F.H/10^48⌋₊
noncomputable def N : ℕ := ⌊F.c/10^20⌋₊

lemma P_le : (F.P : ℝ) ≤ F.H/10^48 := Nat.floor_le (div_nonneg F.H0.le (by norm_num))
lemma N_le : (F.N : ℝ) ≤ F.c/10^20 := Nat.floor_le (div_nonneg F.c0.le (by norm_num))

lemma horizon : F.c*F.H/10^74 ≤ ((F.N*F.P : ℕ):ℝ) := by
  have n : F.c/10^21 ≤ (F.N:ℝ) := by
    unfold N
    linarith only [F.big, F.high, Nat.lt_floor_add_one (F.c/10^20)]
  have p : F.H/10^49 ≤ (F.P:ℝ) := by
    unfold P
    linarith only [F.big, Nat.lt_floor_add_one (F.H/10^48)]
  rw [Nat.cast_mul]
  linarith only [mul_le_mul n p (div_nonneg F.H0.le (by norm_num)) (by positivity), mul_pos F.c0 F.H0]

lemma Z_le {a : ℝ} (ha : a ∈ Range) : (F.N:ℝ) * F.S a ≤ 30/10^20 := by
  calc
    _ ≤ F.c/10^20 * (30/F.c) := mul_le_mul F.N_le (F.S_mem ha).2
      (F.S_pos ha).le (div_nonneg F.c0.le (by norm_num))
    _ = _ := by have := F.c0; field_simp

variable {F} {t : ℕ} {a : ℝ}

lemma Past.succ (h : F.Past t a) (q : F.Live a (F.orb t a)) : F.Past (t+1) a := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact h _ lt
  · exact q

lemma repeat_runs (Ready : ℕ → ℕ → Prop)
    (start : ∃ t, Ready 0 t)
    (advance : ∀ i < F.N, ∀ t, Ready i t → ∃ t', t+F.P ≤ t' ∧ Ready (i+1) t')
    (finish : ∀ t, Ready F.N t → ∃ a ∈ Range, F.Past t a) :
    ∃ t : ℕ, F.c*F.H/10^74 ≤ (t:ℝ) ∧ ∃ a ∈ Range, F.Past t a := by
  have go (i : ℕ) (hi : i ≤ F.N) : ∃ t, i*F.P ≤ t ∧ Ready i t := by
    induction i with
    | zero =>
      obtain ⟨t, h⟩ := start
      exact ⟨t, by simp, h⟩
    | succ i ih =>
      obtain ⟨t, ht, h⟩ := ih (by omega)
      obtain ⟨u, hu, r⟩ := advance i hi t h
      refine ⟨u, ?_, r⟩
      rw [Nat.succ_mul]
      omega
  obtain ⟨t, h, r⟩ := go F.N le_rfl
  exact ⟨t, F.horizon.trans (Nat.cast_le.mpr h), finish t r⟩

end Plan

end LongTails.Proofs.SeparableLogisticPairRuns
