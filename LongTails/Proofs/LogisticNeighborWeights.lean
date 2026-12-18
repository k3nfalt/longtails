import LongTails.Proofs.LogisticNeighborChain

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

variable {d : ℕ}

private lemma geometric_sum (d : ℕ) :
    (∑ i : Site d, (9/10:ℝ)^i.val) ≤ 10 := by
  let f (i : ℕ) := 10*(9/10:ℝ)^i
  have diff (i : ℕ) : (9/10:ℝ)^i = f i - f (i+1) := by
    dsimp only [f]; rw [pow_succ]; ring
  rw [Fin.sum_univ_eq_sum_range (fun i => (9/10:ℝ)^i)]
  simp_rw [diff]
  rw [Finset.sum_range_sub']
  exact (sub_le_self _ (show 0 ≤ f (d+1) by dsimp [f]; positivity)).trans (by norm_num [f])

private lemma geometric_adjacent {i j : ℕ} (h : i+1=j ∨ j+1=i) :
    9/10 * (9/10:ℝ)^i ≤ (9/10:ℝ)^j := by
  rcases h with rfl | rfl
  · rw [pow_succ, mul_comm]
  · rw [pow_succ]
    linarith only [show 0 ≤ (9/10:ℝ)^j by positivity]

lemma weights (d : ℕ) :
    ∃ π : Site d → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i) = 1 ∧
      1/21 ≤ π 0 ∧ 1/21 ≤ π (Fin.last d) ∧
      (∀ i, 1/(21*((d:ℝ)+1)) ≤ π i) ∧ (∀ i, (9/10:ℝ)^i.val ≤ 21*π i) ∧
      (∀ i j, i.val+1=j.val ∨ j.val+1=i.val → 9/10 * π i ≤ π j) := by
  let w (i : Site d) := (9/10:ℝ)^i.val + (9/10:ℝ)^(d-i.val) + 1/((d:ℝ)+1)
  let M := ∑ i, w i
  have wp (i) : 0 < w i := by dsimp only [w]; positivity
  have mp : 0 < M := Finset.sum_pos (fun i _ => wp i) Finset.univ_nonempty
  have mr : (∑ i : Site d, (9/10:ℝ)^(d-i.val)) = ∑ i : Site d, (9/10:ℝ)^i.val := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := d+1)) (fun i => (9/10:ℝ)^i.val)]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    change d-i.val=d+1-(i.val+1)
    omega
  have mb : M ≤ 21 := by
    simp only [M, w, Finset.sum_add_distrib, mr, Finset.sum_const, Finset.card_univ,
      Site, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    rw [mul_one_div, div_self (by positivity : (d:ℝ)+1 ≠ 0)]
    linarith only [geometric_sum d]
  have bound (i) : w i ≤ 21 * (w i / M) := by
    rw [← mul_div_assoc, le_div_iff₀ mp]
    nlinarith only [mul_le_mul_of_nonneg_left mb (wp i).le]
  refine ⟨fun i => w i / M, fun i => div_pos (wp i) mp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.sum_div _ w M).symm.trans (div_self mp.ne')
  · have lo : 1 ≤ w 0 := by
      simp only [w, Fin.val_zero, pow_zero]
      exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
    linarith only [lo, bound 0]
  · have lo : 1 ≤ w (Fin.last d) := by
      simp only [w, Fin.val_last, Nat.sub_self, pow_zero]
      exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
    linarith only [lo, bound (Fin.last d)]
  · intro i
    have lo : 1/((d:ℝ)+1) ≤ w i := by
      dsimp only [w]; exact le_add_of_nonneg_left (by positivity)
    rw [mul_comm (21:ℝ), ← div_div]
    linarith only [lo, bound i]
  · intro i
    apply le_trans _ (bound i)
    dsimp only [w]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · intro i j h
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ mp.le
    dsimp only [w]
    linarith only [geometric_adjacent h,
      geometric_adjacent (i := d-i.val) (j := d-j.val) (by omega),
      show 0 ≤ 1/((d:ℝ)+1) by positivity]

private lemma adjacent_sum (hd : 0 < d) (π : Site d → ℝ)
    (hp : ∀ i, 0 < π i) (hr : ∀ i j : Site d, i.val+1=j.val ∨ j.val+1=i.val → 9/10 * π i ≤ π j)
    (i : Site d) :
    9/10 * π i ≤ ∑ j, π j * edge i j ∧
    (∑ j, π j * edge i j) ≤ 20/9 * π i ∧
    ∀ j : Site d, 0 < i.val → i.val + 1 = j.val → π j ≤ 2/3 * ∑ k, π k * edge i k := by
  let S := Finset.univ.filter (fun j : Site d => i.val+1=j.val ∨ j.val+1=i.val)
  let l : Site d := ⟨i.val-1,by omega⟩
  let r : Site d := ⟨min d (i.val+1),by omega⟩
  have mem (j) : j ∈ S ↔ i.val+1=j.val ∨ j.val+1=i.val := by simp [S]
  have size : S.card ≤ 2 := by
    apply le_trans _ (Finset.card_le_two (a := l) (b := r))
    apply Finset.card_le_card
    intro j hj
    have := (mem j).mp hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, l, r]
    omega
  have hsum : ∑ j, π j * edge i j = ∑ j ∈ S, π j := by
    simp only [edge, mul_ite, mul_one, mul_zero, S, Finset.sum_filter]
  rw [hsum]
  refine ⟨?_, ?_, ?_⟩
  · have ne : S.Nonempty := by
      by_cases hi : 0 < i.val
      · exact ⟨l, (mem l).mpr (by dsimp [l]; omega)⟩
      · exact ⟨r, (mem r).mpr (by dsimp [r]; omega)⟩
    obtain ⟨j,hj⟩ := ne
    exact (hr i j ((mem j).mp hj)).trans (Finset.single_le_sum (fun k _ => (hp k).le) hj)
  · apply le_trans (Finset.sum_le_card_nsmul S π (10/9*π i) (by
      intro j hj
      linarith only [hr j i (Or.symm ((mem j).mp hj))]))
    rw [nsmul_eq_mul]
    have sz : (S.card:ℝ) ≤ 2 := by exact_mod_cast size
    nlinarith only [mul_le_mul_of_nonneg_right sz (hp i).le]
  · intro j hi hj
    have hl : l ∈ S := (mem l).mpr (by dsimp [l]; omega)
    have sub : ({l,j} : Finset _) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hl, (mem j).mpr (.inl hj)⟩
    have two := Finset.sum_le_sum_of_subset_of_nonneg sub (f := π) (fun k _ _ => (hp k).le)
    rw [Finset.sum_pair (by intro he; have h := congrArg Fin.val he; dsimp [l] at h; omega : l ≠ j)] at two
    linarith only [two, hr i l ((mem l).mp hl), hr j i (.inr hj), hp i]

lemma chain_diagonal (hd : 0 < d) {s : ℝ} (hs : 0 < s) (π : Site d → ℝ)
    (hp : ∀ i, 0 < π i) (hsπ : ∀ i, s ≤ π i/2)
    (hr : ∀ i j : Site d, i.val+1=j.val ∨ j.val+1=i.val → 9/10 * π i ≤ π j) :
    ∃ a : Site d → ℝ, ∃ c : ℝ, c ≤ 3 ∧ (∃ i, a i = c) ∧ (∀ i, 9/10 ≤ a i) ∧
      (∀ i, a i ≤ c) ∧ (∀ i, π i * a i = s + ∑ j, π j * edge i j) ∧
      (∀ i j, 0 < i.val → i.val + 1 = j.val → π j ≤ 2/3 * (π i * a i)) := by
  let a (i : Site d) := (s + ∑ j, π j * edge i j) / π i
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have bal (i) : π i * a i = s + ∑ j, π j * edge i j :=
    mul_div_cancel₀ _ (hp i).ne'
  refine ⟨a, a k, ?_, ⟨k,rfl⟩, ?_, fun i => hk i (Finset.mem_univ i), bal, ?_⟩
  · apply (div_le_iff₀ (hp k)).mpr
    linarith only [hsπ k, hp k, (adjacent_sum hd π hp hr k).2.1]
  · intro i
    apply (le_div_iff₀ (hp i)).mpr
    linarith only [hs, (adjacent_sum hd π hp hr i).1]
  · intro i j hi hj
    rw [bal]
    linarith only [hs, (adjacent_sum hd π hp hr i).2.2 j hi hj]

lemma chain_copies {n : ℕ} {L : ℝ} (hL : 128 ≤ L) (hn : 512*L ≤ (n:ℝ))
    (hd : (d:ℝ)+1 ≤ 5*L) (π : Site d → ℝ) (hp : ∀ i, 0 < π i) (hπ : ∑ i, π i = 1)
    (hmin : ∀ i, 1/(105*L) ≤ π i) :
    ∃ copies : Site d → ℕ, ∃ b : ℕ, (∀ i, 0 < copies i) ∧ (∑ i, copies i) + b + 1 = n ∧
      19/20 ≤ (b:ℝ)/(n:ℝ) ∧ (b:ℝ)/(n:ℝ) ≤ 1 ∧
      (∀ i, π i/64 ≤ (copies i:ℝ)/(n:ℝ)) ∧ (∀ i, (copies i:ℝ)/(n:ℝ) ≤ π i) ∧
      (∑ i, (copies i:ℝ)/(n:ℝ)) ≤ 1/32 := by
  have np : 0 < (n:ℝ) := by linarith only [hn,hL]
  have lp : 0 < L := by linarith only [hL]
  let copies (i : Site d) := ⌈n * π i / 64⌉₊
  have val (i) : 0 < n * π i / 64 := div_pos (mul_pos np (hp i)) (by norm_num)
  have bound (i) : (copies i : ℝ) ≤ n * π i / 64 + 1 :=
    (Nat.ceil_lt_add_one (val i).le).le
  have total : ((∑ i, copies i):ℝ) ≤ (n:ℝ)/32 := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)).trans
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hπ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    linarith only [hn,hd,hL]
  have room : (∑ i, copies i) + 1 ≤ n := by
    have h : ((∑ i, copies i):ℝ) + 1 ≤ (n:ℝ) := by linarith only [total, hn, hL]
    exact_mod_cast h
  let b := n - ((∑ i, copies i) + 1)
  have eq : (∑ i, copies i) + b + 1 = n := by dsimp only [b]; omega
  have eq' : ((∑ i, copies i):ℝ) + b + 1 = (n:ℝ) := by exact_mod_cast eq
  refine ⟨copies, b, fun i => Nat.ceil_pos.mpr (val i), eq, ?_, ?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ np).mpr
    linarith only [eq',total,hn,hL]
  · apply (div_le_one np).mpr
    exact_mod_cast (show b ≤ n by omega)
  · intro i
    apply (le_div_iff₀ np).mpr
    exact (show π i/64 * n = n * π i / 64 by ring).le.trans (Nat.le_ceil _)
  · intro i
    apply (div_le_iff₀ np).mpr
    have h1 := (div_le_iff₀ (show 0 < 105*L by positivity)).mp (hmin i)
    have h2 := mul_le_mul_of_nonneg_left hn (hp i).le
    linarith only [h1,h2,bound i]
  · rw [← Finset.sum_div, div_le_iff₀ np]
    linarith only [total]

end LongTails.Proofs.LogisticNeighbor
