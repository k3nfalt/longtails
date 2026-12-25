import LongTails.Algorithms.RelativeGradientBits
import LongTails.Proofs.BitBudgetQuantizedGd

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeBitsDescent

open LongTails.Setups.RelativeGradientBits LongTails.Algorithms.RelativeGradientBits

variable (p : Params) (f : Point p → ℝ) (g : Point p → Point p)

noncomputable def move (x : Point p) : Point p :=
  if ‖gradient f x‖ ≤ p.ε then x else x - p.L⁻¹ • g x

lemma descent (hL : 0 < p.L) (hf : Differentiable ℝ f)
    (hl : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖)
    (hg : ∀ x, ‖g x - gradient f x‖ ^ 2 ≤ (1 - p.ρ) * ‖gradient f x‖ ^ 2)
    (x : Point p) :
    2 * p.L * (f (x - p.L⁻¹ • g x) - f x) ≤ -p.ρ * ‖gradient f x‖ ^ 2 := by
  have h := OracleTemplate.Gradient.smooth_upper_bound (f := f) (oracle := gradient f)
    (L := p.L) (fun y => (hf y).hasGradientAt) hl x (x - p.L⁻¹ • g x)
  rw [show x - p.L⁻¹ • g x - x = -(p.L⁻¹ • g x) by abel,
    inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL)] at h
  have he := hg x
  rw [norm_sub_sq_real, real_inner_comm] at he
  field_simp at h
  rw [one_div] at h
  linarith

lemma terminal (hp : spec.valid p) (hf : Differentiable ℝ f)
    (hl : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖)
    (hgap : ∀ x, f p.x0 - f x ≤ p.Δ)
    (hg : ∀ x, ‖g x - gradient f x‖ ^ 2 ≤ (1 - p.ρ) * ‖gradient f x‖ ^ 2)
    (N : ℕ) (hN : 3 * p.L * p.Δ / (p.ρ * p.ε ^ 2) ≤ N) :
    ‖gradient f ((move p f g)^[N] p.x0)‖ ≤ p.ε := by
  obtain ⟨⟨_, _, hL, hΔ, hε⟩, hρ, _⟩ := hp
  let x := fun i : ℕ => (move p f g)^[i] p.x0
  have inv (i : ℕ) : ‖gradient f (x i)‖ ≤ p.ε ∨
      i * (p.ρ * p.ε ^ 2) ≤ 2 * p.L * (f p.x0 - f (x i)) := by
    induction i with
    | zero => right; simp [x]
    | succ i ih =>
      have e : x (i + 1) = move p f g (x i) := Function.iterate_succ_apply' _ _ _
      rw [e, move]
      split
      · exact Or.inl ‹_›
      · rename_i hb
        have h := descent p f g hL hf hl hg (x i)
        have hs := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hε.le (le_of_not_ge hb) 2) hρ.le
        right
        push_cast
        linarith [ih.resolve_left hb]
  rcases inv N with h | h
  · exact h
  rw [div_le_iff₀ (by positivity)] at hN
  exfalso
  nlinarith [mul_le_mul_of_nonneg_left (hgap (x N)) hL.le, mul_pos hL hΔ]

open LongTails.Algorithms.QuantizedGd
open BitBudgetQuantizedGd

variable (H : Point p → ℝ)

lemma checked_run (hB : 0 < p.B) (N : ℕ) :
    (fun s => (checked p).update s (answer p f H g ((checked p).query s).2))^[N] p.x0 =
      (move p f g)^[N] p.x0 := by
  have ht : 1 < 2 ^ p.B := one_lt_pow₀ (by decide) hB.ne'
  have hn : 2 ^ p.B - 1 ≠ 0 := by omega
  have e : (fun s => (checked p).update s (answer p f H g ((checked p).query s).2)) =
      move p f g := by
    funext x
    change Point p at x
    change (if (test p (f x, gradient f x)).val = 0 then x else x - p.L⁻¹ • g x) = _
    by_cases h : ‖gradient f x‖ ≤ p.ε <;> simp [test, move, h, hn]
  rw [e]; rfl

lemma coded_run (hp : spec.valid p) (K : ℕ) :
    (coded p).output ((fun s => (coded p).update s
      (answer p f H g ((coded p).query s).2))^[blocks p.toParams * K] ((coded p).initial ())) =
        (next p.toParams f)^[K] p.x0 := by
  obtain ⟨⟨hd, hB, _, _, _⟩, _, _⟩ := hp
  have hBr : 0 < (p.B : ℝ) := by exact_mod_cast hB
  have hdr : 0 < (p.d : ℝ) := by exact_mod_cast hd
  have hb : 0 < blocks p.toParams := Nat.ceil_pos.mpr (by positivity)
  have hm : 5 * p.d ≤ p.B * blocks p.toParams := by
    have h1 : 5 * (p.d : ℝ) / p.B ≤ blocks p.toParams := Nat.le_ceil _
    rw [div_le_iff₀ hBr] at h1
    exact_mod_cast (show 5 * (p.d : ℝ) ≤ p.B * (blocks p.toParams : ℝ) by linarith)
  obtain ⟨acc, h⟩ := outer_run p.toParams f hd hm hb K
  change (quantizedGd p.toParams).output ((step p.toParams f)^[blocks p.toParams * K]
    ((p.x0, 0, fun _ => blank p.toParams) : St p.toParams)) = _
  rw [h]
  rfl

lemma guarantee (hp : spec.valid p) (O : Oracle (Query p) (Reply p))
    (hO : spec.admissible p f O) :
    let N := min ⌈3 * p.L * p.Δ / (p.ρ * p.ε ^ 2)⌉₊
      (⌈5 * (p.d : ℝ) / p.B⌉₊ * ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊)
    spec.successful p f (fun z : (solver p).Seed × ((i : ℕ) → O.Seed i) =>
      execute O (solver p) (fun _ => N) z.1 z.2)
      ⟨((solver p).law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨hf, hl, hgap, H, g, -, -, -, -, -, hg, hans⟩ := hO

  let ok (A : Algorithm (Query p) (Reply p) (Point p)) (k : ℕ) :=
    ∃ y : Point p, ‖gradient f y‖ ≤ p.ε ∧
      ∀ z : A.Seed, A.output ((fun s => A.update s (answer p f H g (A.query s).2))^[k]
        (A.initial z)) = y
  intro N
  have good : ok (solver p) N := by
    obtain ⟨⟨hd, hB, hL, hΔ, hε⟩, _, _⟩ := id hp
    unfold solver N
    split
    · rename_i h
      rw [min_eq_left h]
      exact ⟨_, terminal p f g hp hf hl hgap hg _ (Nat.le_ceil _), fun _ => checked_run p f g H hB _⟩
    · rename_i h
      rw [min_eq_right (le_of_not_ge h)]
      exact ⟨_, final_small p.toParams f hd hL hΔ hε hf hl hgap _ (Nat.le_ceil _),
        fun _ => coded_run p f g H hp _⟩
  obtain ⟨y, hy, he⟩ := good
  have hr (z : (solver p).Seed × ((i : ℕ) → O.Seed i)) :
      execute O (solver p) (fun _ => N) z.1 z.2 = y := by
    rw [execute_eq_of_answer_eq O (answer p f H g) (fun k q s => hans k s q), execute_iterate]
    exact he _
  have done {Ω : Type} [MeasurableSpace Ω] (out : Ω → Point p) (P : ProbabilityMeasure Ω)
      (e : ∀ z, out z = y) : spec.successful p f out P := by
    rw [show out = fun _ => y from funext e]
    refine ⟨measurable_const, integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    exact hy
  exact done _ _ hr

end LongTails.Proofs.RelativeBitsDescent
