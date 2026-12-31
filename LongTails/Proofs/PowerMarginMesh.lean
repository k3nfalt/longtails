import LongTails.Proofs.PowerMarginTiles

open Real Finset OracleTemplate.MatrixGeneralizedZO
open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.PowerMarginMesh

open PowerMarginHash PowerMarginTiles

abbrev Sketch (m d : ℕ) := Fin m → Fin d → Bool
abbrev Box (n : ℕ) := ↥(Finset.Icc (-(n:ℤ)) n)
abbrev Grid (m n : ℕ) := Fin m → Box n
abbrev Label (m d n : ℕ) := Sketch m d × Grid m n

variable {m d n : ℕ} {h : ℝ}

noncomputable def window (h : ℝ) (R : Sketch m d) (z : Space d) (c : Grid m n) :=
  ∏ i, wave (⟪z,signVec (R i)⟫ / h - (c i).val)

noncomputable def weight (h : ℝ) (z : Space d) (u : Label m d n) :=
  window h u.1 z u.2 / √(Fintype.card (Sketch m d))

lemma mass {z : Space d} (hh : 0 < h) (hn : √d < (n:ℝ)*h) (hz : ‖z‖ ≤ 1)
    (R : Sketch m d) : ∑ c : Grid m n, window h R z c ^ 2 = 1 := by
  simp only [window,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i (j : Box n) => wave (⟪z,signVec (R i)⟫ / h - j.val)^2)]
  apply prod_eq_one
  intro i _
  let t := ⟪z,signVec (R i)⟫/h
  have ht : |t| < (n:ℝ) := by
    unfold t
    rw [abs_div,abs_of_pos hh,div_lt_iff₀ hh]
    apply lt_of_le_of_lt (abs_real_inner_le_norm _ _)
    have he : ‖signVec (R i)‖ = √d := by
      rw [← norm_vec_sq (R i),sqrt_sq (norm_nonneg _)]
    exact lt_of_le_of_lt (by rw [he]; exact mul_le_of_le_one_left (by positivity) hz) hn
  exact (Finset.sum_attach (Finset.Icc (-(n:ℤ)) n)
    (fun j => wave (t-j)^2)).trans (partition ht)

lemma total {z : Space d} (hh : 0 < h) (hn : √d < (n:ℝ)*h) (hz : ‖z‖ ≤ 1) (m : ℕ) :
    ∑ u : Label m d n, weight h z u ^ 2 = 1 := by
  have hc : (0:ℝ) < Fintype.card (Sketch m d) := by exact_mod_cast Fintype.card_pos
  simp only [weight,div_pow,sq_sqrt hc.le,Fintype.sum_prod_type,← sum_div,mass hh hn hz,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact div_self hc.ne'

lemma meet {x y : Space d} {R : Sketch m d} {c : Grid m n} (hh : 0 < h)
    (hx : window h R x c ≠ 0) (hy : window h R y c ≠ 0) (i : Fin m) :
    |⟪x,signVec (R i)⟫ - ⟪y,signVec (R i)⟫| ≤ 2*h := by
  have ht {z : Space d} (hz : window h R z c ≠ 0) :
      |⟪z,signVec (R i)⟫ / h - (c i).val| < 1 := by
    apply lt_of_not_ge
    intro he
    exact hz (prod_eq_zero (mem_univ i) (off he))
  have ha := (abs_sub_le (⟪x,signVec (R i)⟫/h) (c i).val (⟪y,signVec (R i)⟫/h))
  rw [abs_sub_comm ((c i).val:ℝ),← sub_div,abs_div,abs_of_pos hh] at ha
  apply (div_le_iff₀ hh).mp
  linarith [ht hx,ht hy]

lemma weight_sketch {z : Space d} (hh : 0 < h) (hn : √d < (n:ℝ)*h) (hz : ‖z‖ ≤ 1)
    (b : Sketch m d → ℝ) :
    ∑ u : Label m d n, weight h z u ^ 2 * b u.1 = 𝔼 R, b R := by
  have hc : (0:ℝ) < Fintype.card (Sketch m d) := by exact_mod_cast Fintype.card_pos
  simp only [weight,div_pow,sq_sqrt hc.le,Fintype.sum_prod_type,← sum_mul,← sum_div,
    mass hh hn hz,Fintype.expect_eq_sum_div_card]
  simp [div_eq_mul_inv,mul_comm,Finset.mul_sum]

end LongTails.Proofs.PowerMarginMesh
