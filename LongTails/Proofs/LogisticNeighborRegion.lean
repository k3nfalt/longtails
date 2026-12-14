import LongTails.Proofs.LogisticNeighborUpdate

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

variable {d : ℕ} (C : Chain d)

def tail (j : Fin (d+1)) (f : Fin (d+1) → ℝ) : ℝ :=
  ∑ k, if j ≤ k then C.π k * f k else 0

def limit (j : Fin (d+1)) : ℝ :=
  3*C.D * (2/3:ℝ)^j.val + 3*C.B

structure Region (f : Fin (d+1) → ℝ) : Prop where
  pos : ∀ j, 0 < f j
  total : C.potential f ≤ 2*C.D
  cap : ∀ j, tail C j f ≤ limit C j
  member : ∃ j, f j < C.B ∧ (∀ k, k < j → C.B/4 ≤ f k) ∧
    (∀ k, j < k → C.B/32 ≤ f k) ∧ (∀ k, j.val+1 < k.val → f k < C.B)

def target (j : Fin (d+1)) : ℝ := if j = 0 then C.D else C.B/2

private lemma tail_small (j : Fin (d+1)) (f : Fin (d+1) → ℝ) (h : ∀ k, j ≤ k → f k < C.B) :
    tail C j f ≤ C.B := by
  calc
    _ ≤ ∑ k, C.π k * C.B := by
      apply Finset.sum_le_sum
      intro k _
      split
      · rename_i hk
        exact mul_le_mul_of_nonneg_left (h k hk).le (C.pos k).le
      · exact mul_nonneg (C.pos k).le C.b_pos.le
    _ = _ := by rw [← Finset.sum_mul,C.sum,one_mul]

private lemma small_le_limit (j : Fin (d+1)) : C.B ≤ limit C j := by
  have hp := C.d_pos
  unfold limit
  linarith only [C.b_pos, show 0 < 3*C.D*(2/3:ℝ)^j.val by positivity]

lemma target_mem : Region C (target C) := by
  have hb := C.b_pos
  have hd := C.b_small
  have small (j : Fin (d+1)) (hj : 0 < j.val) : target C j < C.B := by
    have hn : j ≠ 0 := fun e => by rw [e,Fin.val_zero] at hj; exact lt_irrefl _ hj
    rw [target,ite_eq_right hn]
    linarith
  have lower (j : Fin (d+1)) : C.B/4 ≤ target C j := by
    unfold target
    split <;> linarith
  have ht : C.potential (target C) ≤ C.D := by
    calc
      _ ≤ ∑ j, C.π j * C.D := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (C.pos j).le
        unfold target
        split <;> linarith
      _ = _ := by rw [← Finset.sum_mul, C.sum, one_mul]
  refine ⟨?_, by linarith, ?_, ?_⟩
  · exact fun j => by linarith only [lower j,hb]
  · intro j
    by_cases hj : j.val = 0
    · have he : j = 0 := Fin.ext hj
      subst j
      simp only [tail, Fin.zero_le, ite_true, limit, Fin.val_zero, pow_zero, mul_one]
      unfold Chain.potential at ht
      linarith
    apply le_trans (tail_small C j _ _) (small_le_limit C j)
    exact fun k hk => small k (by omega)
  · let j : Fin (d+1) := ⟨1, Nat.succ_lt_succ C.depth⟩
    exact ⟨j,small j Nat.zero_lt_one,fun k _ => lower k,
      fun k _ => by linarith only [lower k,hb],fun k hk => small k (by omega)⟩

variable {C} {i : Fin (d+1)} {f g : Fin (d+1) → ℝ} {q : ℝ}

private lemma Region.weighted (R : Region C g) (j : Fin (d+1)) :
    C.π j * g j ≤ tail C j g := by
  have hn (k : Fin (d+1)) (_ : k ∈ Finset.univ) :
      0 ≤ if j ≤ k then C.π k * g k else 0 :=
    ite_nonneg (mul_nonneg (C.pos k).le (R.pos k).le) le_rfl
  simpa only [tail, le_refl, ite_true] using Finset.single_le_sum hn (Finset.mem_univ j)

private lemma Move.tail_mono (M : Move C i q f g) (j : Fin (d+1)) (hj : j ≤ i) :
    tail C j f ≤ tail C j g := by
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
      (if j ≤ k then C.π k * f k else 0) +
        (if j ≤ k then C.π k * C.A i k else 0)*q := by
    rw [M.update]; split <;> ring
  unfold tail
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  exact le_add_of_nonneg_right (mul_nonneg (C.s_pos.le.trans hsum) hq)

private lemma Move.unchanged (M : Move C i q f g) (j : Fin (d+1)) (hj : i.val+1 < j.val) :
    g j = f j := by
  have h : i ≠ j := by omega
  rw [M.update,Chain.A,ite_eq_right h,edge,ite_eq_right (by omega)]
  ring

private lemma Region.child (R : Region C g) (M : Move C i q f g)
    (hr : ∀ k, i < k → g k < C.B) (j : Fin (d+1)) (hj : i.val+1 = j.val) :
    tail C j f ≤ limit C j := by
  have hg := tail_small C j g (fun k hk => hr k (by omega))
  have h (k : Fin (d+1)) :
      (if j ≤ k then C.π k * g k else 0) =
      (if j ≤ k then C.π k * f k else 0) - (if j = k then C.π j*q else 0) := by
    by_cases he : j = k
    · subst k
      have hn : i ≠ j := by omega
      simp only [le_refl,ite_true,M.update,Chain.A,ite_eq_right hn,edge,ite_eq_left (Or.inl hj)]
      ring
    rw [ite_eq_right he,sub_zero]
    split
    · rw [M.unchanged k (by omega)]
    · rfl
  have eq : tail C j g = tail C j f - C.π j*q := by
    unfold tail
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have hq : 0 ≤ q := by linarith only [C.b_pos,M.lower]
  have ht : C.a i*q ≤ g i := by
    rw [M.update,C.diag]
    linarith only [M.score.1]
  have loss := mul_le_mul_of_nonneg_left ht (C.pos i).le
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
    have hw : C.π i * g i ≤ 2*C.D := by
      apply (R.weighted i).trans
      rw [hi]
      simpa only [tail,Fin.zero_le,ite_true,Chain.potential] using R.total
    rw [h₀,pow_zero]
    nlinarith only [hw,loss,mul_le_mul_of_nonneg_right hπ hq,hg,eq,C.b_pos]
  · have ha := mul_le_mul_of_nonneg_right (C.split i j (by omega) hj) hq
    have hw := (R.weighted i).trans (R.cap i)
    unfold limit at hw
    nlinarith only [hw,loss,ha,hg,eq]

private lemma Region.cover_at (R : Region C g) (i : Fin (d+1))
    (hactive : C.B/8 ≤ g i)
    (hleft : ∀ k, k < i → C.B/4 ≤ g k ∨ (k.val+1 = i.val ∧ C.B ≤ g i))
    (hright : ∀ k, i < k → g k < C.B)
    (hfar : ∀ k : Fin (d+1), i.val+1 < k.val → C.B/32 ≤ g k) :
    ∃ f q, Region C f ∧ Move C i q f g := by
  have hc := (R.weighted i).trans (R.cap i)
  have hi : g i ≤ C.h*C.μ i/100 := by
    apply le_of_mul_le_mul_left _ (C.pos i)
    exact (hc.trans (C.cap i)).trans_eq (by ring)
  obtain ⟨y,q,hy,hy',hq,eq,lo,up⟩ := scalar_exists C i (g i) hactive hi
  let f := fun k => g k - C.A i k * q
  have fy : f i = y := by dsimp only [f]; rw [C.diag,eq]; ring
  have hb := C.b_pos
  have hq' : C.B/32 ≤ q := by linarith only [lo,hactive]
  have hp : 0 < q := by linarith only [hb,hq']
  have off (k) (hk : k ≠ i) : f k = g k + edge i k * q := by
    dsimp only [f]
    rw [Chain.A,ite_eq_right (Ne.symm hk),zero_sub,neg_mul,sub_neg_eq_add]
  have left (k) (hk : k < i) : C.B/4 ≤ f k := by
    rw [off k (ne_of_lt hk)]
    rcases hleft k hk with h|⟨h,h'⟩
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg (edge_nonneg _ _) hp.le))
    rw [edge,ite_eq_left (Or.inr h),one_mul]
    linarith only [lo,h',R.pos k]
  have quiet (k) (hk : k ≠ i) : C.B/32 ≤ f k := by
    rcases lt_or_gt_of_ne hk with h|h
    · linarith only [left k h,hb]
    rw [off k hk]
    by_cases ha : i.val+1 = k.val
    · rw [edge,ite_eq_left (Or.inl ha),one_mul]
      linarith only [hq',R.pos k]
    exact (hfar k (by omega)).trans (le_add_of_nonneg_right
      (mul_nonneg (edge_nonneg _ _) hp.le))
  have M : Move C i q f g := by
    refine ⟨fun k => (sub_add_cancel _ _).symm,by rw [fy,hq],hq',?_,
      by rw [fy]; exact ⟨hy,hy'⟩,quiet⟩
    intro hl
    subst i
    unfold limit at hc
    rw [Fin.val_last] at hc
    have hh := mul_le_mul_of_nonneg_right C.last (R.pos (Fin.last d)).le
    linarith only [hh,hc,C.end_cap,up,hb]
  have far (k : Fin (d+1)) (hk : i.val+1 < k.val) : f k < C.B := by
    rw [← M.unchanged k hk]
    exact hright k (by omega)
  refine ⟨f,q,⟨?_,?_,?_,i,?_,left,fun k hk => quiet k (ne_of_gt hk),far⟩,M⟩
  · intro k
    by_cases hk : k = i
    · rw [hk,fy]
      linarith only [hy]
    linarith only [quiet k hk,hb]
  · linarith only [M.total,R.total,mul_pos C.s_pos hp]
  · intro j
    by_cases h : j ≤ i
    · exact (M.tail_mono j h).trans (R.cap j)
    by_cases h' : i.val+1 = j.val
    · exact R.child M hright j h'
    apply le_trans (tail_small C j _ _) (small_le_limit C j)
    exact fun k hk => far k (by omega)
  · rw [fy]
    linarith only [hy',C.b_min,hb]

lemma Region.cover (R : Region C g) :
    (∀ j, g j < C.B) ∨ ∃ f i q, Region C f ∧ Move C i q f g := by
  obtain ⟨j,hj,hl,hr,hf⟩ := R.member
  by_cases high : ∃ i : Fin (d+1), j.val+1 = i.val ∧ C.B ≤ g i
  · obtain ⟨i,hi,hB⟩ := high
    have left (k) (hk : k < i) : C.B/4 ≤ g k ∨ (k.val+1 = i.val ∧ C.B ≤ g i) := by
      by_cases he : k = j
      · subst k; exact Or.inr ⟨hi,hB⟩
      exact Or.inl (hl k (by omega))
    obtain ⟨f,q,hf',M⟩ := R.cover_at i (by linarith only [C.b_pos,hB]) left
      (fun k hk => hf k (by omega)) (fun k hk => hr k (by omega))
    exact Or.inr ⟨f,i,q,hf',M⟩
  have below (k) (hk : j ≤ k) : g k < C.B := by
    by_cases he : j = k
    · subst k; exact hj
    by_cases ha : j.val+1 = k.val
    · exact lt_of_not_ge (fun h => high ⟨k,ha,h⟩)
    exact hf k (by omega)
  by_cases zero : j.val = 0
  · exact Or.inl (fun k => below k (by omega))
  let i : Fin (d+1) := ⟨j.val-1,by omega⟩
  have hi : i.val+1 = j.val := by dsimp [i]; omega
  have hij : i < j := by omega
  obtain ⟨f,q,hf',M⟩ := R.cover_at i (by linarith only [C.b_pos,hl i hij])
    (fun k hk => Or.inl (hl k (hk.trans hij))) (fun k hk => below k (by omega))
    (fun k hk => hr k (by omega))
  exact Or.inr ⟨f,i,q,hf',M⟩

end LongTails.Proofs.LogisticNeighbor
