import LongTails.Proofs.RpcdBlocks
import LongTails.Proofs.RpcdModes

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent

namespace LongTails.Proofs.Rpcd.Layout

variable {m k r n : ℕ} (E : Layout m k r n)

def count (S : Finset (Fin n)) := (S.filter fun i => E.tag i ≠ none).card

def left (S : Finset (Fin n)) (g : Fin m) :=
  (univ.filter fun t => E.cell g t ∉ S).card

lemma count_all : E.count univ = m*k := by
  have he : (E.count univ : ℝ) = E.load E.initial := by
    have hh := E.total E.initial
    have hw : (E.count univ : ℝ) = ∑ i, E.initial i := by
      unfold count
      rw [← sum_boole]
      simp [initial, ite_not]
    rw [hw, hh]
    simp [load, mass, initial, tag_blank]
  rw [E.initial_load] at he
  exact_mod_cast he

lemma count_cell (g : Fin m) (t : Fin k) (S : Finset (Fin n)) (hi : E.cell g t ∉ S) :
    E.count (insert (E.cell g t) S) = E.count S + 1 := by
  simp [count, filter_insert, tag_cell, hi]

lemma count_blank (j : Fin r) (S : Finset (Fin n)) :
    E.count (insert (E.blank j) S) = E.count S := by
  simp [count, filter_insert, tag_blank]

lemma left_blank (j : Fin r) (S : Finset (Fin n)) (g : Fin m) :
    E.left (insert (E.blank j) S) g = E.left S g := by
  unfold left
  congr 1
  ext
  simp only [mem_filter, mem_univ, mem_insert, cell, blank, E.injective.eq_iff]
  grind

lemma left_other {g j : Fin m} (t : Fin k) (S : Finset (Fin n)) (h : j ≠ g) :
    E.left (insert (E.cell g t) S) j = E.left S j := by
  unfold left
  congr 1
  ext
  simp only [mem_filter, mem_univ, mem_insert, cell, E.injective.eq_iff,
    Sum.inl.injEq, Prod.mk.injEq]
  grind

lemma left_cell (g : Fin m) (t : Fin k) (S : Finset (Fin n)) (hi : E.cell g t ∉ S) :
    E.left S g = E.left (insert (E.cell g t) S) g + 1 := by
  let T := univ.filter (fun u => E.cell g u ∉ S)
  have he : (univ.filter (fun u => E.cell g u ∉ insert (E.cell g t) S)) = T.erase t := by
    ext u
    simp only [T, mem_filter, mem_univ, mem_insert, mem_erase, cell, E.injective.eq_iff,
      Sum.inl.injEq, Prod.mk.injEq]
    grind
  have ht : t ∈ T := mem_filter.mpr ⟨mem_univ _,hi⟩
  unfold left
  rw [he]
  exact (card_erase_add_one ht).symm

lemma mass_move (s : ℝ) (x : Point n) (i : Fin n) (g : Fin m) :
    E.mass (move (E.matrix s) i x) g = E.mass x g -
      (if E.tag i = some g then (E.matrix s).mulVec x i else 0) := by
  unfold mass
  simp only [move, Pi.sub_apply, sum_sub_distrib]
  rcases E.all i with ⟨j,t,rfl⟩|⟨b,rfl⟩
  · simp [pulse, Pi.single_apply, cell, tag, eq_comm, ite_and]
  · simp [pulse, cell, blank, tag]

def hub (s : ℝ) (x : Point n) := s + (1-s)/2*k + (1-s)/2*E.load x

def leaf (s : ℝ) (x : Point n) (g : Fin m) := (1-s)/2*(k - E.mass x g)

def start (s : ℝ) (m k : ℕ) := s + (1-s)/2*k + (1-s)/2*(m*k:ℝ)

lemma conserve (s : ℝ) (x : Point n) :
    E.hub s x + ∑ g, E.leaf s x g = start s m k := by
  simp only [hub, leaf, load, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, start]
  ring

lemma cell_update (s : ℝ) (x : Point n) (g : Fin m) (t : Fin k)
    (hi : x (E.cell g t) = 1) :
    E.hub s (move (E.matrix s) (E.cell g t) x) =
      (1-(1-s)/2)*E.hub s x + (1-s)/2 * E.leaf s x g ∧
    E.leaf s (move (E.matrix s) (E.cell g t) x) g =
      (1-(1-s)/2)*E.leaf s x g + (1-s)/2 * E.hub s x := by
  have he : E.load (move (E.matrix s) (E.cell g t) x) =
      E.load x - (E.matrix s).mulVec x (E.cell g t) := by
    simp [load, mass_move, tag_cell, sum_sub_distrib]
  unfold leaf hub
  rw [he, E.mass_move, E.tag_cell, E.grad, hi]
  simp only [↓reduceIte]
  constructor <;> ring

lemma leaf_other (s : ℝ) (x : Point n) {g j : Fin m} (t : Fin k) (h : j ≠ g) :
    E.leaf s (move (E.matrix s) (E.cell g t) x) j = E.leaf s x j := by
  simp [leaf, mass_move, tag_cell, Ne.symm h]

end LongTails.Proofs.Rpcd.Layout

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent

namespace LongTails.Proofs.Rpcd.Layout

variable {m k r n : ℕ}

def quota (c U : ℝ) (k l : ℕ) :=
  c/2 * ((1-c)^k)^2 * (1-((1-c)^l)^2) * U^2

lemma quota_step {c U u w : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1) (hp : 0 ≤ U) (hw : 0 ≤ w)
    {l d k : ℕ} (hd : d ≤ k) (hm : (1-c)^l*U ≤ u) :
    quota c U k (l+1) + ((1-c)^(d+1))^2*w^2 ≤
      quota c U k l + ((1-c)^d)^2*((1-c)*w+c*u)^2 := by
  let q := 1-c
  have hq : 0 ≤ q := sub_nonneg.mpr hu
  have hh : q ≤ 1 := sub_le_self _ hc
  have hy : 0 ≤ q^l * U := by positivity
  have hz : 0 ≤ u := hy.trans hm
  have hv : q^k ≤ q^d := pow_le_pow_of_le_one hq hh hd
  have he : (q^k)^2 * (q^l * U)^2 ≤ (q^d)^2 * u^2 :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hv 2)
      (pow_le_pow_left₀ hy hm 2) (sq_nonneg _) (sq_nonneg _)
  have he' : quota c U k (l+1) ≤ quota c U k l + c^2 * ((q^d)^2 * u^2) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sq_nonneg c)))
    have hn : 0 ≤ c^3 * (q^k)^2 * (q^l)^2 * U^2 := by positivity
    unfold quota
    rw [pow_succ (1-c) l]
    unfold q at *
    linarith only [hn]
  change _ + (q^(d+1))^2*w^2 ≤ _ + (q^d)^2*(q*w+c*u)^2
  rw [pow_succ q d]
  linarith only [he', show 0 ≤ (q^d)^2 * q*w*c*u by positivity]

variable (E : Layout m k r n)

def retained (s : ℝ) (S : Finset (Fin n)) (x : Point n) : ℝ :=
  ∑ g, ((1-(1-s)/2)^(E.left S g))^2 * (E.leaf s x g)^2

def invariant (s : ℝ) (S : Finset (Fin n)) (x : Point n) : Prop :=
  (1-(1-s)/2)^(E.count S)*start s m k ≤ E.hub s x ∧
  (∀ g, 0 ≤ E.leaf s x g) ∧ quota ((1-s)/2) (start s m k) k (E.count S) ≤ E.retained s S x

lemma initial_invariant (s : ℝ) : E.invariant s ∅ E.initial := by
  simp [invariant, count, quota, hub, initial_load, leaf, initial_mass, start,
    retained]

lemma advance {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (x : Point n) (S : Finset (Fin n))
    (g : Fin m) (t : Fin k) (hi : E.cell g t ∉ S) (hx : x (E.cell g t) = 1)
    (h : E.invariant s S x) :
    E.invariant s (insert (E.cell g t) S) (move (E.matrix s) (E.cell g t) x) := by
  obtain ⟨hl,hw,hv⟩ := h
  have hc : 0 ≤ (1-s)/2 := by linarith
  have hq : 0 ≤ 1-(1-s)/2 := by linarith
  have hp : 0 ≤ start s m k := by unfold start; positivity
  have hz : 0 ≤ E.hub s x := le_trans (by positivity) hl
  obtain ⟨ha,hb⟩ := E.cell_update s x g t hx
  unfold invariant
  rw [E.count_cell g t S hi, ha]
  refine ⟨?_,?_,?_⟩
  · rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl hq).trans
      (le_add_of_nonneg_right (mul_nonneg hc (hw g)))
  · intro j
    by_cases hj : j = g
    · subst j
      rw [hb]
      exact add_nonneg (mul_nonneg hq (hw _)) (mul_nonneg hc hz)
    · rw [E.leaf_other _ _ _ hj]
      exact hw j
  · have hd : E.left (insert (E.cell g t) S) g ≤ k :=
      (card_filter_le _ _).trans (by simp)
    have ht := quota_step hc (by linarith) hp (hw g) hd hl
    unfold retained at *
    rw [← add_sum_erase _ _ (mem_univ g), E.left_cell g t S hi] at hv
    rw [← add_sum_erase _ _ (mem_univ g), hb]
    have he : (∑ j ∈ univ.erase g,
        ((1-(1-s)/2)^E.left (insert (E.cell g t) S) j)^2 *
          E.leaf s (move (E.matrix s) (E.cell g t) x) j ^ 2) =
        ∑ j ∈ univ.erase g, ((1-(1-s)/2)^E.left S j)^2 * E.leaf s x j ^ 2 := by
      apply sum_congr rfl
      intro j hj
      have hn := (mem_erase.mp hj).1
      rw [E.left_other t S hn, E.leaf_other s x t hn]
    rw [he]
    linarith only [hv,ht]

lemma advance_blank (s : ℝ) (x : Point n) (S : Finset (Fin n)) (j : Fin r)
    (h : E.invariant s S x) :
    E.invariant s (insert (E.blank j) S) (move (E.matrix s) (E.blank j) x) := by
  simpa only [invariant, retained, E.count_blank, E.left_blank, leaf, hub, load,
    mass_move, tag_blank, reduceCtorEq, ↓reduceIte, sub_zero] using h

lemma invariant_sweep {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) {S : Finset (Fin n)}
    {l : List (Fin n)} (hl : l ∈ words S) :
    E.invariant s S (sweep (E.matrix s) E.initial l) := by
  induction l generalizing S with
  | nil =>
    have he : S = ∅ := by
      ext i
      rw [← (words_mem.mp hl).2]
      simp
    rw [he]
    exact E.initial_invariant _
  | cons i l ih =>
    obtain ⟨hi,hT⟩ := words_cons.mp hl
    have hh := ih hT
    have he : sweep (E.matrix s) E.initial l i = E.initial i :=
      sweep_away _ (List.nodup_cons.mp (words_mem.mp hl).1).1 _
    rw [sweep, ← insert_erase hi]
    rcases E.all i with ⟨g,t,rfl⟩|⟨b,rfl⟩
    · exact E.advance hs hu _ _ _ _ (notMem_erase _ _) (he.trans (E.initial_cell _ _)) hh
    · exact E.advance_blank _ _ _ _ hh

lemma retained_full (s : ℝ) (x : Point n) :
    E.retained s univ x = ∑ g, E.leaf s x g ^ 2 := by simp [retained, left]

lemma initial_quota {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) {l : List (Fin n)}
    (hl : l ∈ words univ) :
    let y := sweep (E.matrix s) E.initial l
    quota ((1-s)/2) (start s m k) k (m*k) ≤ ∑ g, E.leaf s y g ^ 2 ∧
      (∑ g, E.leaf s y g)^2 ≤ (start s m k)^2 := by
  let y := sweep (E.matrix s) E.initial l
  obtain ⟨ha,hb,hc⟩ := E.invariant_sweep hs hu hl
  rw [E.count_all, retained_full] at hc
  refine ⟨hc, ?_⟩
  have hp : 0 ≤ (1-s)/2 := by linarith
  have hq : 0 ≤ 1-(1-s)/2 := by linarith
  have ht : 0 ≤ start s m k := by unfold start; positivity
  have hh : 0 ≤ E.hub s y := le_trans (by positivity) ha
  apply pow_le_pow_left₀ (sum_nonneg fun i _ => hb i)
  linarith [E.conserve s y]

end LongTails.Proofs.Rpcd.Layout

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd.Layout

variable {m k r n : ℕ} (E : Layout m k r n)

lemma first_dispersion {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) {l : List (Fin n)}
    (hl : l ∈ words univ) :
    2 * (m * quota ((1-s)/2) (start s m k) k (m*k) - (start s m k)^2) ≤
      ((1-s)/2)^2 * E.dispersion (sweep (E.matrix s) E.initial l) := by
  let y := sweep (E.matrix s) E.initial l
  obtain ⟨hlow,hhigh⟩ := E.initial_quota hs hu hl
  have he : ((1-s)/2)^2 * E.dispersion y =
      ∑ g, ∑ j, (E.leaf s y g - E.leaf s y j)^2 := by
    unfold dispersion leaf
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [squares] at he
  change _ ≤ _ * E.dispersion y
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) m), hhigh]

lemma lasting {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hk : 0 < k) (l : ℕ) :
    persistent s ((1-s)/2*k)^l *
      (m * quota ((1-s)/2) (start s m k) k (m*k) - (start s m k)^2) ≤
      ((1-s)/2)^2 * (m*k:ℝ) * repeats (E.matrix s) (l+1) squaredDistance E.initial := by
  have he : 2 * (m * quota ((1-s)/2) (start s m k) k (m*k) - (start s m k)^2) ≤
      ((1-s)/2)^2 * epoch (E.matrix s) E.dispersion E.initial := by
    unfold epoch av
    rw [mul_expect]
    refine le_trans (expect_const (words_nonempty (univ : Finset (Fin n))) _).symm.le ?_
    exact expect_le_expect fun _ hl => E.first_dispersion hs hu hl
  have hh := epoch_mono (E.dispersion_repeats hs hu hk · l) (E.matrix s) E.initial
  rw [← repeat_first] at hh
  have hw : epoch (E.matrix s) (fun x => persistent s ((1-s)/2*k)^l * E.dispersion x)
      E.initial = persistent s ((1-s)/2*k)^l * epoch (E.matrix s) E.dispersion E.initial := by
    simp only [epoch, av, ← mul_expect]
  rw [hw] at hh
  have ht := repeats_mono E.dispersion_bound (E.matrix s) (l+1) E.initial
  rw [repeats_mul] at ht
  have hp : 0 ≤ persistent s ((1-s)/2*k)^l := pow_nonneg (sq_nonneg _) _
  linarith only [mul_le_mul_of_nonneg_left he hp,
    mul_le_mul_of_nonneg_left (hh.trans ht) (sq_nonneg ((1-s)/2))]

lemma baseline {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hk : 0 < k) (l : ℕ) (g j : Fin m)
    (hne : g ≠ j) :
    persistent s ((1-s)/2*k)^l * squaredDistance (E.difference g j) ≤
      repeats (E.matrix s) l squaredDistance (E.difference g j) := by
  let x := E.difference g j
  have hp : 0 < squaredDistance x := by
    rw [show squaredDistance x = 2*k from E.difference_size g j hne]
    positivity
  have hn : x ≠ 0 := by
    intro he
    simp [he, squaredDistance] at hp
  obtain ⟨z,hz⟩ := E.mean_difference s hk g j
  have ha := sub_nonneg.mpr hu
  let q := persistent s ((1-s)/2*k)
  have he (y : Point n) : q * (x ⬝ᵥ y)^2 ≤ epoch (E.matrix s) (fun w => (x ⬝ᵥ w)^2) y :=
    (E.good hs hu).persist (by positivity) hn (E.difference_eigen s g j) hz y
  have hh (i : ℕ) : q^i * (x ⬝ᵥ x)^2 ≤
      repeats (E.matrix s) i (fun w => (x ⬝ᵥ w)^2) x := by
    induction i with
    | zero => simp [repeats]
    | succ i ih =>
      have hw := repeats_mono he (E.matrix s) i x
      rw [repeats_mul] at hw
      rw [repeats, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans hw
  have hw (w : Point n) : (x ⬝ᵥ w)^2 ≤ squaredDistance x * squaredDistance w :=
    sum_mul_sq_le_sq_mul_sq univ x w
  have ht := (hh l).trans (repeats_mono hw (E.matrix s) l x)
  rw [repeats_mul, ← square_dot] at ht
  change q^l * squaredDistance x ≤ repeats (E.matrix s) l squaredDistance x
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht]

end LongTails.Proofs.Rpcd.Layout

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

open Layout

variable {n m k r : ℕ} [NeZero n]

def residue (s : ℝ) (m k : ℕ) : ℝ :=
  (m * quota ((1-s)/2) (start s m k) k (m*k) - (start s m k)^2) /
    (((1-s)/2)^2 * (m*k:ℝ)^2)

omit [NeZero n] in
lemma lasting_example (E : Layout m k r n) {s : ℝ} (hs : 0 < s) (hu : s < 1)
    (hm : 2 ≤ m) (hk : 2 ≤ k) :
    ∃ x : Point n, x ≠ 0 ∧ ∀ l : ℕ,
      persistent s ((1-s)/2*k)^l * max (persistent s ((1-s)/2*k)) (residue s m k) *
        squaredDistance x ≤ repeats (E.matrix s) (l+1) squaredDistance x := by
  have ha := sub_pos.mpr hu
  have hm' : 0 < m := by omega
  have hk' : 0 < k := by omega
  rcases le_total (persistent s ((1-s)/2*k)) (residue s m k) with hh|hh
  · refine ⟨E.initial, ?_, fun l => ?_⟩
    · intro he
      have hw := E.initial_size
      rw [he] at hw
      have hn : (0:ℝ) < m*k := by positivity
      have hz : squaredDistance (0 : Point n) = 0 := by simp [squaredDistance]
      linarith
    rw [max_eq_right hh, E.initial_size, residue]
    have he := E.lasting hs hu.le hk' l
    have hn : (0:ℝ) < ((1-s)/2)^2*(m*k:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hn
    refine le_trans (le_of_eq ?_) he
    field_simp
  · let g : Fin m := ⟨0,hm'⟩
    let j : Fin m := ⟨1,by omega⟩
    have hn : g ≠ j := by simp [g,j]
    refine ⟨E.difference g j, ?_, fun l => ?_⟩
    · intro he
      have hw := E.difference_size g j hn
      rw [he] at hw
      have hz : squaredDistance (0 : Point n) = 0 := by simp [squaredDistance]
      have hp : (0:ℝ) < k := by positivity
      linarith
    rw [max_eq_left hh, ← pow_succ]
    exact E.baseline hs hu.le hk' _ g j hn

lemma fixed_witness {s : ℝ} (hs : 0 < s) (hu : s < 1)
    (hm : 2 ≤ m) (hk : 2 ≤ k) (hn : m*k+r = n) :
    ∃ x : Point n, ∃ A : Hessian n,
      let p : Problem := { n := n, σ := s, x0 := x }
      p.Valid ∧ p.accepts A ∧ ∀ l : ℕ,
        persistent s ((1-s)/2*k)^l * max (persistent s ((1-s)/2*k)) (residue s m k) *
          squaredDistance x ≤ meanSquare p A (l+1) := by
  obtain ⟨E⟩ := layout_exists hn
  obtain ⟨x,hx,he⟩ := lasting_example E hs hu hm hk
  let p : Problem := { n := n, σ := s, x0 := x }
  have hv : p.Valid := ⟨hs,hu.le,hx⟩
  refine ⟨x, E.matrix s, hv, Layout.accepted p E hv (by omega) hk, fun l => ?_⟩
  rw [mean_eq]
  exact he l

lemma persistence_bound {s v : ℝ} (hv : peak ≤ v) (hu : v ≤ peak+(1-s)/2)
    (hs : s < 1) :
    hardRate (1-s) ≤ persistent s v := by
  simpa only [sub_sub_cancel] using hardRate_le (sub_nonneg.mpr hs.le) hv hu

lemma residue_ge {s : ℝ} (hs : 0 < s) (hu : s < 1)
    (hm : 0 < m) (hk : 0 < k) {b : ℝ} (hb : 0 ≤ b) :
    m*((1-s)/2)/2 * ((1-(1-s)/2)^k)^2 * (1-((1-(1-s)/2)^(m*k))^2) - 1 ≤
      max b (residue s m k) := by
  let c := (1-s)/2
  have hc : 0 < c := by unfold c; linarith
  let D := m*c/2 * ((1-c)^k)^2 * (1-((1-c)^(m*k))^2) - 1
  change D ≤ _
  rcases le_total D 0 with hn|hn
  · exact hn.trans (hb.trans (le_max_left _ _))
  apply le_trans _ (le_max_right b _)
  unfold residue
  apply (le_div_iff₀ (by change 0 < c^2*(m*k:ℝ)^2; positivity)).mpr
  have he : c*(m*k:ℝ) ≤ start s m k := by
    change _ ≤ s + c*k + c*(m*k:ℝ)
    exact le_add_of_nonneg_left (by positivity)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) hn
  rw [mul_pow] at hh
  refine hh.trans_eq ?_
  unfold D quota c
  ring

lemma matched_witness {s : ℝ} (hs : 9/10 ≤ s) (hu : s < 1) (hn : 17 ≤ n*(1-s)) :
    ∃ (m k : ℕ) (x : Point n) (A : Hessian n),
      let p : Problem := { n := n, σ := s, x0 := x }
      m*k ≤ n ∧ n < (m+1)*k ∧ peak ≤ (1-s)/2*k ∧ (1-s)/2*k ≤ peak+(1-s)/2 ∧
      p.Valid ∧ p.accepts A ∧ ∀ l : ℕ,
        hardRate (1-s)^l *
          max (hardRate (1-s))
            (m*((1-s)/2)/2 * ((1-(1-s)/2)^k)^2 * (1-((1-(1-s)/2)^(m*k))^2) - 1) *
          squaredDistance x ≤ meanSquare p A (l+1) := by
  obtain ⟨m,k,r,he,hm,hk,hr,hl,hh⟩ := widths (sub_pos.mpr hu) (by linarith) hn
  have hp : 0 < s := by linarith
  obtain ⟨x,A,hv,ha,hw⟩ := fixed_witness hp hu hm hk he
  refine ⟨m,k,x,A,by omega,by rw [Nat.succ_mul]; omega,hl,hh,hv,ha,fun l => ?_⟩
  have ht := persistence_bound hl hh hu
  have hi : 0 ≤ hardRate (1-s) := sq_nonneg _
  apply le_trans _ (hw l)
  apply mul_le_mul_of_nonneg_right _ (sq_pos x)
  exact mul_le_mul (pow_le_pow_left₀ hi ht l)
    (max_le (ht.trans (le_max_left _ _))
      (residue_ge hp hu (by omega) (by omega) (hi.trans ht))) (le_max_of_le_left hi)
        (pow_nonneg (hi.trans ht) _)

end LongTails.Proofs.Rpcd

end
