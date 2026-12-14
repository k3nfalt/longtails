import LongTails.Proofs.LogisticNeighborInverse

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

variable {d : ℕ} (C : Chain d)

def tail (j : Fin (d+1)) (f : Fin (d+1) → ℝ) : ℝ :=
  ∑ k, if j ≤ k then C.π k * f k else 0

def limit (j : Fin (d+1)) : ℝ :=
  3*C.D * (2/3:ℝ)^j.val + 3*C.B

structure Ready (i : Fin (d+1)) (f : Fin (d+1) → ℝ) : Prop where
  pos : ∀ j, 0 < f j
  total : C.potential f ≤ 2*C.D
  cap : ∀ j, j ≤ i → tail C j f ≤ limit C j
  active : C.B/8 ≤ f i
  left : ∀ j, j < i → C.B/4 ≤ f j ∨ (j.val+1 = i.val ∧ C.B ≤ f i)
  right : ∀ j, i < j → (C.B/32 ≤ f j ∨ i.val+1 = j.val) ∧ f j < C.B

def initial (j : Fin (d+1)) : ℝ := if j = 0 then C.D else C.B/2

lemma initial_ready : Ready C 0 (initial C) := by
  have hb := C.b_pos
  have hd := C.b_small
  have ht : C.potential (initial C) ≤ C.D := by
    calc
      _ ≤ ∑ j, C.π j * C.D := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (C.pos j).le
        unfold initial
        split <;> linarith
      _ = _ := by rw [← Finset.sum_mul, C.sum, one_mul]
  refine ⟨?_, by linarith, ?_, ?_, ?_, ?_⟩
  · intro j
    unfold initial
    split <;> linarith
  · intro j hj
    have hj' : j = 0 := le_antisymm hj (Fin.zero_le _)
    subst j
    simp only [tail, Fin.zero_le, ite_true, limit, Fin.val_zero, pow_zero, mul_one]
    unfold Chain.potential at ht
    linarith
  · simp only [initial, ite_true]; linarith
  · intro j hj; exact (not_lt_of_ge (Fin.zero_le _) hj).elim
  · intro j hj
    rw [initial, ite_eq_right (ne_of_gt hj)]
    exact ⟨Or.inl (by linarith),by linarith⟩

variable {C} {i : Fin (d+1)} {f g : Fin (d+1) → ℝ} {q : ℝ}

lemma Move.total (M : Move C i q f g) :
    C.potential g = C.potential f - C.s*q := by
  simp only [Chain.potential, M.update, mul_sub, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.sum_mul, C.weighted]

lemma Move.tail_le (M : Move C i q f g) (j : Fin (d+1)) (hj : j ≤ i) :
    tail C j g ≤ tail C j f := by
  have hq : 0 ≤ q := by linarith only [C.b_pos,M.lower]
  have hsum : C.s ≤ ∑ k, if j ≤ k then C.π k * C.A i k else 0 := by
    rw [← C.weighted i]
    apply Finset.sum_le_sum
    intro k _
    split
    · exact le_rfl
    · rename_i hk
      have h : i ≠ k := fun e => hk (e ▸ hj)
      rw [Chain.A,ite_eq_right h,zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (C.pos k).le (neg_nonpos.mpr (edge_nonneg _ _))
  have h (k : Fin (d+1)) :
      (if j ≤ k then C.π k * g k else 0) =
      (if j ≤ k then C.π k * f k else 0) -
        (if j ≤ k then C.π k * C.A i k else 0)*q := by
    rw [M.update]; split <;> ring
  unfold tail
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  exact sub_le_self _ (mul_nonneg (C.s_pos.le.trans hsum) hq)

lemma Ready.weighted (R : Ready C i f) :
    C.π i * f i ≤ tail C i f := by
  have hn (j : Fin (d+1)) (_ : j ∈ Finset.univ) :
      0 ≤ if i ≤ j then C.π j * f j else 0 :=
    ite_nonneg (mul_nonneg (C.pos j).le (R.pos j).le) le_rfl
  simpa only [tail, le_refl, ite_true] using Finset.single_le_sum hn (Finset.mem_univ i)

lemma Ready.move (R : Ready C i f) : ∃ q g, Move C i q f g := by
  have hc := R.weighted.trans (R.cap i le_rfl)
  have hi : f i ≤ C.h*C.μ i/100 := by
    apply le_of_mul_le_mul_left _ (C.pos i)
    exact (hc.trans (C.cap i)).trans_eq (by ring)
  obtain ⟨y,q,hy,hy',hq,eq,lo,up⟩ := scalar_exists C i (f i) R.active hi
  let g := fun j => f j - C.A i j * q
  have gy : g i = y := by dsimp only [g]; rw [C.diag,eq]; ring
  have hq' : C.B/32 ≤ q := by linarith only [lo,R.active]
  have hb := C.b_pos
  refine ⟨q,g,fun j => rfl,by rw [gy,hq],hq',?_,by rw [gy]; exact ⟨hy,hy'⟩,?_,R.active,hi⟩
  · intro hl
    subst i
    unfold limit at hc
    rw [Fin.val_last] at hc
    have hh := mul_le_mul_of_nonneg_right C.last (R.pos (Fin.last d)).le
    linarith only [hh,hc,C.end_cap,up,hb]
  · intro j hj
    dsimp only [g]
    rw [Chain.A,ite_eq_right (Ne.symm hj),zero_sub,neg_mul,sub_neg_eq_add]
    have he := mul_nonneg (edge_nonneg i j) (show 0 ≤ q by linarith)
    rcases lt_or_gt_of_ne hj with h|h
    · rcases R.left j h with hh|⟨hh,_⟩
      · linarith
      · rw [edge,ite_eq_left (Or.inr hh),one_mul]
        linarith only [hq',R.pos j]
    · rcases (R.right j h).1 with hh|hh
      · linarith
      · rw [edge,ite_eq_left (Or.inl hh),one_mul]
        linarith only [hq',R.pos j]


lemma Move.positive (M : Move C i q f g) (j : Fin (d+1)) : 0 < g j := by
  by_cases h : j = i
  · subst j; exact lt_trans zero_lt_one M.score.1
  linarith only [C.b_pos,M.quiet j h]

lemma Move.below (M : Move C i q f g) : g i < C.B := by
  linarith only [M.score.2,C.b_pos,C.b_min]

lemma Move.unchanged (M : Move C i q f g) (j : Fin (d+1)) (hj : i.val+1 < j.val) :
    g j = f j := by
  have h : i ≠ j := by omega
  rw [M.update,Chain.A,ite_eq_right h,edge,ite_eq_right (by omega)]
  ring

lemma Ready.child (R : Ready C i f) (M : Move C i q f g)
    (j : Fin (d+1)) (hj : i.val+1 = j.val) :
    tail C j g ≤ limit C j := by
  have hf : tail C j f ≤ C.B := by
    calc
      _ ≤ ∑ k, C.π k * C.B := by
        apply Finset.sum_le_sum
        intro k _
        split
        · rename_i hk
          exact mul_le_mul_of_nonneg_left (R.right k (by omega)).2.le (C.pos k).le
        · exact mul_nonneg (C.pos k).le C.b_pos.le
      _ = _ := by rw [← Finset.sum_mul,C.sum,one_mul]
  have h (k : Fin (d+1)) :
      (if j ≤ k then C.π k * g k else 0) =
      (if j ≤ k then C.π k * f k else 0) + (if j = k then C.π j*q else 0) := by
    by_cases he : j = k
    · subst k
      have hn : i ≠ j := by omega
      simp only [le_refl,ite_true,M.update,Chain.A,ite_eq_right hn,edge,ite_eq_left (Or.inl hj)]
      ring
    rw [ite_eq_right he,add_zero]
    split
    · rw [M.unchanged k (by omega)]
    · rfl
  have eq : tail C j g = tail C j f + C.π j*q := by
    unfold tail
    simp_rw [h]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have hq : 0 ≤ q := by linarith only [C.b_pos,M.lower]
  have loss := mul_le_mul_of_nonneg_left (M.positive i).le (C.pos i).le
  rw [M.update,C.diag] at loss
  rw [eq]
  unfold limit
  rw [← hj,pow_succ]
  by_cases h₀ : i.val = 0
  · have hi : i = 0 := Fin.ext h₀
    have hπ : C.π j ≤ C.π i * C.a i := by
      have hb := Finset.single_le_sum (s := Finset.univ) (f := fun k => C.π k * edge i k)
        (fun k _ => mul_nonneg (C.pos k).le (edge_nonneg i k)) (Finset.mem_univ j)
      rw [show edge i j = 1 from ite_eq_left (Or.inl hj),mul_one] at hb
      rw [C.balance]
      linarith only [hb,C.s_pos]
    have hw : C.π i * f i ≤ 2*C.D := by
      apply R.weighted.trans
      rw [hi]
      simpa only [tail,Fin.zero_le,ite_true,Chain.potential] using R.total
    rw [h₀,pow_zero]
    nlinarith only [hw,loss,mul_le_mul_of_nonneg_right hπ hq,hf,C.b_pos]
  · have ha := mul_le_mul_of_nonneg_right (C.split i j (by omega) hj) hq
    have hw := R.weighted.trans (R.cap i le_rfl)
    unfold limit at hw
    nlinarith only [hw,loss,ha,hf]

lemma Ready.advance (R : Ready C i f) (M : Move C i q f g) :
    (∀ j, g j < C.B) ∨ ∃ j, Ready C j g := by
  have hq : 0 < q := by linarith only [M.lower,C.b_pos]
  have hp := M.positive
  have ht : C.potential g ≤ 2*C.D := by
    rw [M.total]
    exact (sub_le_self _ (mul_pos C.s_pos hq).le).trans R.total
  have hc (j : Fin (d+1)) (hj : j ≤ i) : tail C j g ≤ limit C j :=
    (M.tail_le j hj).trans (R.cap j hj)
  have hl (j : Fin (d+1)) (hj : j < i) : C.B/4 ≤ g j := by
    rw [M.update,Chain.A,ite_eq_right (ne_of_gt hj),zero_sub,neg_mul,sub_neg_eq_add]
    rcases R.left j hj with h|⟨h,h'⟩
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg (edge_nonneg _ _) hq.le))
    have h₁ := M.score.2
    rw [M.update,C.diag] at h₁
    have h₂ := mul_le_mul_of_nonneg_right ((C.norm_upper i).trans C.c_le) hq.le
    rw [edge, ite_eq_left (Or.inr h),one_mul]
    linarith only [R.pos j,h',h₁,h₂,C.b_min,C.b_pos]
  by_cases high : ∃ j, i < j ∧ C.B ≤ g j
  · obtain ⟨j,hj,hB⟩ := high
    have next : i.val+1 = j.val := by
      by_contra h
      rw [M.unchanged j (by omega)] at hB
      exact (R.right j hj).2.not_ge hB
    refine Or.inr ⟨j,hp,ht,?_,by linarith only [C.b_pos,hB],?_,?_⟩
    · intro k hk
      by_cases he : k = j
      · subst k; exact R.child M j next
      exact hc k (by omega)
    · intro k hk
      by_cases he : k = i
      · subst k; exact Or.inr ⟨next,hB⟩
      exact Or.inl (hl k (by omega))
    · intro k hk
      have h := R.right k (hj.trans hk)
      rw [M.unchanged k (by omega)]
      exact ⟨Or.inl (h.1.resolve_right (by omega)),h.2⟩
  have hr (j : Fin (d+1)) (hj : i ≤ j) : g j < C.B := by
    rcases hj.eq_or_lt with h|h
    · subst j; exact M.below
    · exact lt_of_not_ge (fun e => high ⟨j,h,e⟩)
  by_cases zero : i.val = 0
  · exact Or.inl (fun j => hr j (by omega))
  let j : Fin (d+1) := ⟨i.val-1,by omega⟩
  have hj : j.val+1 = i.val := by dsimp [j]; omega
  have hji : j < i := by omega
  refine Or.inr ⟨j,hp,ht,fun k hk => hc k (hk.trans hji.le),
    by linarith only [C.b_pos,hl j hji],fun k hk => Or.inl (hl k (hk.trans hji)),?_⟩
  intro k hk
  have hki : i ≤ k := by omega
  refine ⟨?_,hr k hki⟩
  rcases hki.eq_or_lt with h|h
  · subst k
    exact Or.inr hj
  · exact Or.inl (M.quiet k h.ne')

end LongTails.Proofs.LogisticNeighbor
