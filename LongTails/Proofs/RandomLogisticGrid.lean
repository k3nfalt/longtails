import LongTails.Algorithms.RandomStartLogistic
import LongTails.Proofs.Execution

open LongTails.Setups.RandomStartLogistic LongTails.Algorithms.RandomStartLogistic
open MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RandomLogistic

noncomputable section

variable {p : Params} {T : ℕ}

lemma sep (I : Instance p) (gp : 0 < p.γ) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, p.γ/2 ≤ ⟪u, I.val i⟫ := by
  let e : Point p := EuclideanSpace.single 0 1
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e, by simp [e]⟩⟩
  have h : p.γ/2 < margin I.val := by rw [I.property.1]; linarith
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup h
  exact ⟨u.val, u.property, fun i => hu.le.trans (ciInf_le (Finite.bddBelow_range _) i)⟩

lemma row_bound (I : Instance p) (i : Fin p.n) : ‖I.val i‖ ≤ p.R :=
  (le_ciSup (Finite.bddAbove_range _) i).trans_eq I.property.2

lemma coordinate (I : Instance p) (gp : 0 < p.γ) (i : Fin p.n) :
    ∃ j, p.γ/(2*p.d) ≤ |I.val i j| := by
  obtain ⟨u, hu, h⟩ := sep I gp
  have dom := (h i).trans (real_inner_le_norm _ _)
  rw [hu, one_mul] at dom
  by_contra! small
  have eq : ∑ j, EuclideanSpace.single j (I.val i j) = I.val i := by
    ext j
    simp
  have ht := norm_sum_le (Finset.univ : Finset (Fin p.d))
    (fun j => EuclideanSpace.single j (I.val i j))
  rw [eq] at ht
  have ds : (0:ℝ) < p.d := by exact_mod_cast p.d.pos
  apply lt_irrefl (p.γ/2)
  calc
    _ ≤ _ := dom.trans ht
    _ < ∑ _j : Fin p.d, p.γ/(2*p.d) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => by simpa using small j
    _ = _ := by simp; field_simp

lemma space_pos (rp : 0 < p.R) (T : ℕ) : 0 < spacing p T := by
  have := p.d.pos
  have := NeZero.pos (width p T)
  unfold spacing
  positivity

lemma gap_pos (gp : 0 < p.γ) (rp : 0 < p.R) (T : ℕ) : 0 < gap p T := by
  have := space_pos rp T
  have := p.d.pos
  unfold gap
  positivity

lemma start_norm (s : Grid p T) (rp : 0 < p.R) : ‖start p T s‖ ≤ p.R := by
  have hs := space_pos rp T
  have ds : (0:ℝ) < p.d := by exact_mod_cast p.d.pos
  have ns : (0:ℝ) < width p T := by exact_mod_cast NeZero.pos _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin p.d, spacing p T * width p T := by
      apply Finset.sum_le_sum
      intro j _
      simp [abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (s j).isLt.le) hs.le
    _ = _ := by simp [spacing]; field_simp

def slab (p : Params) (T : ℕ) (a v : Point p) : Set (Grid p T) :=
  {s | |⟪start p T s + v, a⟫| < 2 * gap p T}

lemma slab_size (a v : Point p) (gp : 0 < p.γ) (rp : 0 < p.R) (j : Fin p.d)
    (hj : p.γ/(2*p.d) ≤ |a j|) (T : ℕ) :
    let E := slab p T a v
    ∀ [Fintype E], Fintype.card E * width p T ≤ Fintype.card (Grid p T) := by
  classical
  intro E _
  let F := {k : Fin p.d // k ≠ j} → Fin (width p T)
  let proj : E → F := fun s k => s.val k.val
  have inj : Function.Injective proj := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ he
    have off (k : Fin p.d) (hk : k ≠ j) : s k = t k := congrFun he ⟨k,hk⟩
    apply Subtype.ext
    funext k
    by_cases hk : k = j
    · subst k
      change s j = t j
      by_contra ne
      have hd : 1 ≤ |((s j).val : ℝ) - (t j).val| := by
        rcases lt_or_gt_of_ne (show (s j).val ≠ (t j).val from fun h => ne (Fin.ext h)) with h|h
        · have : ((s j).val : ℝ) + 1 ≤ (t j).val := by exact_mod_cast h
          exact le_trans (by linarith) (neg_le_abs _)
        · have : ((t j).val : ℝ) + 1 ≤ (s j).val := by exact_mod_cast h
          exact le_trans (by linarith) (le_abs_self _)
      have diff : ⟪start p T s + v, a⟫ - ⟪start p T t + v, a⟫ =
          spacing p T * ((s j).val - (t j).val : ℝ) * a j := by
        simp only [inner_add_left, add_sub_add_right_eq_sub, start, sum_inner,
          EuclideanSpace.inner_single_left, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro i _ hi; rw [off i hi, sub_self]
        · simp
      have hsp := space_pos rp T
      have ds : (0:ℝ) < p.d := by exact_mod_cast p.d.pos
      have lo : 4 * gap p T ≤ |⟪start p T s + v, a⟫ - ⟪start p T t + v, a⟫| := by
        rw [diff, abs_mul, abs_mul, abs_of_pos hsp]
        calc
          _ = spacing p T * 1 * (p.γ/(2*p.d)) := by unfold gap; ring
          _ ≤ _ := by gcongr
      have hi := abs_sub (⟪start p T s + v, a⟫) (⟪start p T t + v, a⟫)
      change |⟪start p T s + v, a⟫| < 2 * gap p T at hs
      change |⟪start p T t + v, a⟫| < 2 * gap p T at ht
      linarith
    exact off k hk
  have hc := Fintype.card_congr (Equiv.funSplitAt j (Fin (width p T)))
  rw [Fintype.card_prod, Fintype.card_fin] at hc
  rw [hc, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Fintype.card_le_of_injective proj inj)

abbrev Counts (p : Params) (T : ℕ) := Fin p.n → Fin (T+1)

def shift (x : Rows p) (c : Counts p T) : Point p :=
  ∑ i, ((c i).val : ℝ) • x i

def Safe (x : Rows p) (T : ℕ) (w : Point p) : Prop :=
  ∀ (i : Fin p.n) (c : Counts p T), 2 * gap p T ≤ |⟪w + shift x c, x i⟫|

lemma grid_bound (I : Instance p) (gp : 0 < p.γ) (rp : 0 < p.R)
    (dp : 0 < p.δ) (T : ℕ) :
    (PMF.uniformOfFintype (Grid p T)).toMeasure
      {s | ¬ Safe I.val T (start p T s)} < ENNReal.ofReal p.δ := by
  classical
  let B := Fin p.n × Counts p T
  let D (z : B) := slab p T (I.val z.1) (shift I.val z.2)
  let μ := (PMF.uniformOfFintype (Grid p T)).toMeasure
  have wp : (0:ℝ) < width p T := by exact_mod_cast NeZero.pos _
  have ub (z : B) : μ (D z) ≤ ENNReal.ofReal (1 / width p T) := by
    obtain ⟨j,hj⟩ := coordinate I gp z.1
    have he := slab_size (I.val z.1) (shift I.val z.2) gp rp j hj T
    have hc : Fintype.card (D z) * width p T ≤ Fintype.card (Grid p T) := he
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    unfold μ
    rw [PMF.toMeasure_uniformOfFintype_apply _ (Set.toFinite _).measurableSet,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) wp, one_mul]
    exact_mod_cast hc
  have sub : {s | ¬ Safe I.val T (start p T s)} ⊆ ⋃ z, D z := by
    intro s hs
    simp only [Set.mem_ofPred_eq, Safe, not_forall, not_le] at hs
    obtain ⟨i, c, h⟩ := hs
    exact Set.mem_iUnion.mpr ⟨(i,c), h⟩
  refine (measure_mono sub).trans_lt ((measure_iUnion_le D).trans_lt ?_)
  rw [tsum_fintype]
  apply (Finset.sum_le_sum fun z _ => ub z).trans_lt
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff dp).mpr
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B, Counts,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one, ← div_eq_mul_one_div, div_lt_iff₀ wp, mul_comm p.δ, ← div_lt_iff₀ dp]
  exact (Nat.le_ceil _).trans_lt (by unfold width; push_cast; linarith)

end

end LongTails.Proofs.RandomLogistic
