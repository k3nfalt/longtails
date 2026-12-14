import LongTails.Proofs.LogisticNeighborWalk

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

variable {d : ℕ} {C : Chain d} {i : Site d} {f g : Site d → ℝ} {q : ℝ}

structure Segment (C : Chain d) (start : Site d → ℝ) where
  J : ℕ
  F : ℕ → Site d → ℝ
  index : ℕ → Site d
  amount : ℕ → ℝ
  beginAt : F 0 = start
  finish : ∀ j, F J j < C.B
  pos : ∀ t, t ≤ J → ∀ j, 0 < F t j
  bound : ∀ t, t ≤ J → C.potential (F t) ≤ 2*C.D
  step : ∀ t, t < J → Move C (index t) (amount t) (F t) (F (t+1))
  cost : J*(C.s*C.B/32) ≤ C.potential start

def cons {α : Type} (x : α) (u : ℕ → α) : ℕ → α
  | 0 => x
  | n+1 => u n

def prepend (R : Ready C i f) (M : Move C i q f g) (S : Segment C g) :
    Segment C f where
  J := S.J + 1
  F := cons f S.F
  index := cons i S.index
  amount := cons q S.amount
  beginAt := rfl
  finish := S.finish
  pos := by
    rintro (_|t) ht
    · exact R.pos
    · exact S.pos t (Nat.le_of_succ_le_succ ht)
  bound := by
    rintro (_|t) ht
    · exact R.total
    · exact S.bound t (Nat.le_of_succ_le_succ ht)
  step := by
    rintro (_|t) ht
    · change Move C i q f (S.F 0)
      rwa [S.beginAt]
    · exact S.step t (Nat.lt_of_succ_lt_succ ht)
  cost := by
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left M.lower C.s_pos.le,S.cost,M.total]

lemma run (n : ℕ) (R : Ready C i f) (lt : C.potential f < n*(C.s*C.B/32)) :
    Nonempty (Segment C f) := by
  induction n generalizing i f with
  | zero =>
    have h : 0 ≤ C.potential f :=
      Finset.sum_nonneg fun j _ => mul_nonneg (C.pos j).le (R.pos j).le
    rw [Nat.cast_zero, zero_mul] at lt
    exact (h.not_gt lt).elim
  | succ n ih =>
    obtain ⟨q,g,M⟩ := R.move
    have q0 : 0 < q := by linarith only [M.lower,C.b_pos]
    suffices h : Nonempty (Segment C g) by
      obtain ⟨S⟩ := h
      exact ⟨prepend R M S⟩
    rcases R.advance M with hend|⟨j,R'⟩
    · have hp : 0 ≤ C.potential g :=
        Finset.sum_nonneg fun k _ => mul_nonneg (C.pos k).le (M.positive k).le
      exact ⟨⟨0,fun _ => g,fun _ => i,fun _ => 0,rfl,hend,fun _ _ => M.positive,
        fun _ _ => M.total.le.trans ((sub_le_self _ (mul_pos C.s_pos q0).le).trans R.total),
        fun t ht => (Nat.not_lt_zero t ht).elim, by simpa using hp⟩⟩
    · apply ih R'
      rw [Nat.cast_succ] at lt
      linarith only [lt,M.total,mul_le_mul_of_nonneg_left M.lower C.s_pos.le]

lemma path_exists (C : Chain d) : Nonempty (Path C) := by
  have h : 0 < C.s*C.B/32 := div_pos (mul_pos C.s_pos C.b_pos) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (C.potential (initial C)/(C.s*C.B/32))
  obtain ⟨S⟩ := run n (initial_ready C) ((div_lt_iff₀ h).mp hn)
  refine ⟨⟨S.J,S.F,S.index,S.amount,?_,S.finish,S.pos,S.bound,S.step,?_⟩⟩
  · exact fun j => congrFun S.beginAt j
  · apply le_of_mul_le_mul_right _ (mul_pos C.s_pos C.b_pos)
    linarith only [S.cost,(initial_ready C).total,C.visits]

namespace Path

variable (P : Path C)

def mass (i : Site d) : ℝ :=
  ∑ t ∈ Finset.range P.J, if P.i t = i then P.q t else 0

def total : ℝ := ∑ t ∈ Finset.range P.J, P.q t

lemma sum_mass : ∑ i, P.mass i = P.total := by
  unfold mass total
  rw [Finset.sum_comm]
  simp

lemma mass_nonneg (j : Site d) : 0 ≤ P.mass j := by
  apply Finset.sum_nonneg
  intro t ht
  have h := P.step t (Finset.mem_range.mp ht)
  split
  · linarith only [C.b_pos,h.lower]
  · exact le_rfl

lemma terminal_mass : P.mass (Fin.last d) ≤ P.J*(100*C.B) := by
  have h := Finset.sum_le_sum (s := Finset.range P.J) (f := fun t =>
    if P.i t = Fin.last d then P.q t else 0) (g := fun _ => 100*C.B) (by
      intro t ht
      split
      · exact (P.step t (Finset.mem_range.mp ht)).upper (by assumption)
      · linarith only [C.b_pos])
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mass] using h

lemma total_drop : C.s * P.total = C.potential (P.f 0) - C.potential (P.f P.J) := by
  unfold total
  rw [Finset.mul_sum,← Finset.sum_range_sub' (fun t => C.potential (P.f t)) P.J]
  exact Finset.sum_congr rfl (fun t ht => by
    linarith only [(P.step t (Finset.mem_range.mp ht)).total])

lemma total_lower : C.D / 22 ≤ C.s * P.total := by
  have hf : C.potential (P.f P.J) ≤ C.B := by
    calc
      _ ≤ ∑ i, C.π i * C.B :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (P.finish j).le (C.pos j).le
      _ = _ := by rw [← Finset.sum_mul,C.sum,one_mul]
  have h0 : C.π 0 * P.f 0 0 ≤ C.potential (P.f 0) :=
    Finset.single_le_sum (f := fun j => C.π j * P.f 0 j)
      (fun j _ => mul_nonneg (C.pos j).le (P.pos 0 (Nat.zero_le _) j).le) (Finset.mem_univ 0)
  simp only [P.start,ite_true] at h0
  linarith only [P.total_drop,hf,h0,mul_le_mul_of_nonneg_right C.first C.d_pos.le,C.b_small,C.d_pos]

lemma relation (i : Site d) :
    ∑ j, C.A i j * P.mass j = P.f 0 i - P.f P.J i := by
  unfold mass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_range_sub' (fun t => P.f t i) P.J]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [(P.step t (Finset.mem_range.mp ht)).update i,C.symm i (P.i t)]
  ring

end Path

end LongTails.Proofs.LogisticNeighbor
