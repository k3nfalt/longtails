import LongTails.Setups.TunedSeparatorGD
import Mathlib.Tactic

open LongTails.Setups.TunedSeparatorGD
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TunedSeparatorGeometry

lemma radius_of_witness {p : Params} (D : Data p) {R : ℝ} (h : ∀ i, ‖D i‖ ≤ R)
    (i : Fin p.n) (hi : R ≤ ‖D i‖) : radius D = R := by
  apply le_antisymm (ciSup_le h)
  exact hi.trans (le_ciSup (Finite.bddAbove_range (fun j => ‖D j‖)) i)

lemma margin_of_barycenter {p : Params} (D : Data p) (u : Point p) {ι : Type*} [Fintype ι]
    (ind : ι → Fin p.n) (q : ι → ℝ)
    {g : ℝ} (hg : 0 ≤ g) (hu : ‖u‖ = 1) (hsep : ∀ i, g ≤ ⟪u, D i⟫)
    (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    (hbary : ∑ i, q i • D (ind i) = g • u) : margin D = g := by
  let low := fun w : {w : Point p // ‖w‖ = 1} => ⨅ i, ⟪w.val, D i⟫
  have bound (w : {w : Point p // ‖w‖ = 1}) : low w ≤ g := by
    have hs (i : Fin p.n) : low w ≤ ⟪w.val, D i⟫ :=
      ciInf_le (Finite.bddBelow_range (fun j => ⟪w.val, D j⟫)) i
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hs (ind i)) (hq i)
    rw [← Finset.sum_mul, hsum, one_mul] at hh
    have he : (∑ i, q i * ⟪w.val, D (ind i)⟫) = g * ⟪w.val, u⟫ := by
      have h := congrArg (fun v => ⟪w.val, v⟫) hbary
      simpa only [inner_sum, real_inner_smul_right] using h
    rw [he] at hh
    have hle := real_inner_le_norm w.val u
    rw [w.property, hu, one_mul] at hle
    nlinarith [mul_le_mul_of_nonneg_left hle hg]
  have hbd : BddAbove (Set.range low) := ⟨g, by rintro _ ⟨w, rfl⟩; exact bound w⟩
  have : Nonempty {w : Point p // ‖w‖ = 1} := ⟨⟨u,hu⟩⟩
  exact le_antisymm (ciSup_le bound) ((le_ciInf hsep).trans (le_ciSup hbd ⟨u, hu⟩))


noncomputable def embed {p : Params} (e : Fin 3 ↪ Fin p.d) (x y z : ℝ) : Point p :=
  EuclideanSpace.single (e 0) x + EuclideanSpace.single (e 1) y + EuclideanSpace.single (e 2) z

lemma embed_inner {p : Params} (e : Fin 3 ↪ Fin p.d) (x y z u v w : ℝ) :
    ⟪embed e x y z, embed e u v w⟫ = x*u+y*v+z*w := by
  have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
  have h12 : e 1 ≠ e 2 := e.injective.ne (by decide)
  simp [embed, inner_add_left, EuclideanSpace.inner_single_left,
    h01, h02, h12, h01.symm, h02.symm, h12.symm]

lemma embed_smul {p : Params} (e : Fin 3 ↪ Fin p.d) (t x y z : ℝ) :
    t • embed e x y z = embed e (t*x) (t*y) (t*z) := by
  ext i
  simp [embed, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, mul_ite]

lemma embed_add {p : Params} (e : Fin 3 ↪ Fin p.d) (x y z u v w : ℝ) :
    embed e x y z + embed e u v w = embed e (x+u) (y+v) (z+w) := by
  simp only [embed, PiLp.single_add]; abel

abbrev Groups (m r : ℕ) := Fin m ⊕ (Fin m ⊕ Fin r)

def row {p : Params} {m r : ℕ} (x y z : Point p) : Groups m r → Point p :=
  Sum.elim (fun _ => x) (Sum.elim (fun _ => y) (fun _ => z))

noncomputable def data {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (x y z : Point p) : Data p :=
  fun i => row x y z (index.symm i)

lemma data_at {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (x y z : Point p) (i : Groups m r) :
    (data index x y z) (index i) = row x y z i := by simp [data]

lemma sum_rows {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (x y z : Point p) {M : Type*} [AddCommMonoid M] (f : Point p → M) :
    ∑ i, f ((data index x y z) i) = m • f x + m • f y + r • f z := by
  rw [← index.sum_comp (fun i => f ((data index x y z) i))]
  simp [Groups, Fintype.sum_sum_type, data_at, row, add_assoc]

noncomputable def slope (g : ℝ) : ℝ := Real.sqrt (1 - 4*g^2)/2

noncomputable def first {p : Params} (e : Fin 3 ↪ Fin p.d) (R g : ℝ) : Point p :=
  embed e (2*R*g) (2*R*slope g) 0

noncomputable def second {p : Params} (e : Fin 3 ↪ Fin p.d) (R g : ℝ) : Point p :=
  embed e (2*R*g) (-R*slope g) 0

noncomputable def rare {p : Params} (e : Fin 3 ↪ Fin p.d) (R g : ℝ) : Point p :=
  embed e (-(R*g)) 0 (Real.sqrt 3*R*g)

noncomputable def normal {p : Params} (e : Fin 3 ↪ Fin p.d) : Point p :=
  embed e (1/2) 0 (Real.sqrt 3/2)

lemma slope_sq {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1/8) : 4 * slope g ^ 2 = 1 - 4*g^2 := by
  have hh : 0 ≤ 1-4*g^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hg') (show 0 ≤ 1/8+g by linarith)]
  dsimp [slope]
  nlinarith [Real.sq_sqrt hh]


lemma rare_radius {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (hm : 0 < m) (e : Fin 3 ↪ Fin p.d) {R g : ℝ} (hR : 0 < R) (hg : 0 ≤ g) (hg' : g ≤ 1/8) :
    radius (data index (first e R g) (second e R g) (rare e R g)) = R := by
  have ha := slope_sq hg hg'
  have h₁ : ‖first e R g‖ = R := by
    have h := real_inner_self_eq_norm_sq (first e R g)
    rw [first, embed_inner] at h
    have he := congrArg (fun z => R^2*z) ha
    have hp := norm_nonneg (first e R g)
    change 0 ≤ ‖embed e (2*R*g) (2*R*slope g) 0‖ at hp
    change ‖embed e _ _ _‖ = R
    nlinarith
  have h₂ : ‖second e R g‖ ≤ R := by
    have h := real_inner_self_eq_norm_sq (second e R g)
    rw [second, embed_inner] at h
    have he := congrArg (fun z => R^2*z) ha
    change ‖embed e _ _ _‖ ≤ R
    nlinarith [sq_nonneg (R*slope g)]
  have h₃ : ‖rare e R g‖ ≤ R := by
    have h := real_inner_self_eq_norm_sq (rare e R g)
    rw [rare, embed_inner] at h
    have he : (Real.sqrt 3 * R * g)^2 = 3*(R*g)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring
    have hle : 2*(R*g) ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hg' hR.le]
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(R*g)) hle 2
    change ‖embed e _ _ _‖ ≤ R
    nlinarith
  let D := data index (first e R g) (second e R g) (rare e R g)
  refine radius_of_witness D ?_ (index (.inl ⟨0,hm⟩)) ?_
  · intro j
    obtain ⟨k, rfl⟩ := index.surjective j
    rcases k with k | k | k
    · simpa [D, data, row] using h₁.le
    · simpa [D, data, row] using h₂
    · simpa [D, data, row] using h₃
  · simpa [D, data, row] using h₁.ge

lemma rare_margin {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (hm : 0 < m) (hr : 0 < r) (e : Fin 3 ↪ Fin p.d) {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) :
    margin (data index (first e R g) (second e R g) (rare e R g)) = R*g := by
  let i : Fin 3 → Fin p.n := ![index (.inl ⟨0,hm⟩), index (.inr (.inl ⟨0,hm⟩)), index (.inr (.inr ⟨0,hr⟩))]
  let q : Fin 3 → ℝ := ![1/6, 1/3, 1/2]
  let D := data index (first e R g) (second e R g) (rare e R g)
  have h₁ : ‖normal e‖ = 1 := by
    have h := real_inner_self_eq_norm_sq (normal e)
    rw [normal, embed_inner] at h
    have hp := norm_nonneg (normal e)
    unfold normal at hp ⊢
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  apply margin_of_barycenter D (normal e) i q (mul_nonneg hR hg) h₁
  · intro j
    obtain ⟨k, rfl⟩ := index.surjective j
    rw [show D (index k) = _ from data_at index _ _ _ k]
    rcases k with k | k | k <;> dsimp [row, first, second, rare, normal] <;>
      rw [embed_inner] <;> nlinarith [congrArg (fun z : ℝ => z*R*g) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  · intro j; fin_cases j <;> norm_num [q]
  · norm_num [q, Fin.sum_univ_three]
  · simp [D, i, q, Fin.sum_univ_three, data_at, row, first, second, rare, normal,
      embed_smul, embed_add]
    congr 1 <;> ring

end LongTails.Proofs.TunedSeparatorGeometry
