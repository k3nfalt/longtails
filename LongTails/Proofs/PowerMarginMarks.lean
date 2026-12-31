import LongTails.Proofs.PowerMarginHistory

namespace LongTails.Proofs.PowerMarginMarks

open PowerMarginHistory DuelingBinaryTesting EuclideanGridNet PowerMarginPrediction
variable {S : Type*} {n : ℕ}
variable (step : S → Bool → S) (p : S → ℝ) (q : S → Bool → Point n × Point n)
    (W : Point n →L[ℝ] Point n) (r μ : ℝ) (k : ℕ) (test : S → Bool)

noncomputable def paths : ℕ → S → (S → List (Point n × Point n) → ℝ) → ℝ
  | 0, a, g => g a []
  | l+1, a, g => mix (p a)
      (paths l (step a true) (fun b h => g b (q a true :: q a false :: h)))
      (paths l (step a false) (fun b h => g b (q a true :: q a false :: h)))

variable {p} (hp : ∀ s, p s ∈ Set.Icc (0:ℝ) 1)
include hp in
lemma linear (l : ℕ) (a : S) {u v : ℝ}
    {f g j : S → List (Point n × Point n) → ℝ}
    (h : ∀ b t, u*f b t ≤ g b t + v*j b t) :
    u * paths step p q l a f ≤ paths step p q l a g + v * paths step p q l a j := by
  induction l generalizing a f g j with
  | zero => exact h a []
  | succ l ih =>
    have hh (y) := ih (step a y) (f := fun b t => f b (q a true :: q a false :: t))
      (g := fun b t => g b (q a true :: q a false :: t))
      (j := fun b t => j b (q a true :: q a false :: t)) (fun b t => h b _)
    simp only [paths, mix]
    linarith only [mul_le_mul_of_nonneg_left (hh true) (hp a).1,
      mul_le_mul_of_nonneg_left (hh false) (sub_nonneg.mpr (hp a).2)]

include hp in
lemma nonneg (l : ℕ) (a : S) {g : S → List (Point n × Point n) → ℝ}
    (h : ∀ b t, 0 ≤ g b t) : 0 ≤ paths step p q l a g := by
  simpa using linear step q hp l a (f := g) (g := g) (j := g) (u := 0) (v := 0) (by simpa)

def append (a : S × List (Point n × Point n)) (b : Bool) :=
  (step a.1 b, q a.1 false :: q a.1 true :: a.2)

variable (p) in
noncomputable def score (l : ℕ) (s : S) (z : List (Point n × Point n)) :=
  paths step p q l s (fun a t => if test a then max 0 (1-mass W r μ k t z) else 0)

variable (p) in
noncomputable def tail (s : S) (l : ℕ) (y : Bool) (z : List (Point n × Point n)) :=
  paths step p q l (step s y) (fun a t =>
    if test a then max 0 (1-mass W r μ k (q s true :: q s false :: t) z) else 0)

include hp in
lemma tail_nonneg (s : S) (l : ℕ) (y : Bool) (z : List (Point n × Point n)) :
    0 ≤ tail step p q W r μ k test s l y z := by
  apply nonneg step q hp
  intro a t
  split
  · exact le_max_left _ _
  · exact le_rfl

include hp in
lemma tilt (hμ : 0 ≤ μ) (s : S) (l : ℕ) (y : Bool) (z z' : List (Point n × Point n))
    {e : ℝ} (he : 0 ≤ e) (hz : z' = z ∨ e ≤ μ ∧ ∃ j, z' = q s j :: z) :
    (1+e) * tail step p q W r μ k test s l y z ≤
      score step p q W r μ k test l (step s y) z +
      e * score step p q W r μ k test l (step s y) z' := by
  apply linear step q hp
  intro a t
  split
  next =>
    have ha := mass_nonneg W r hμ k t z
    have hb := mass_nonneg W r hμ k t (q s false :: z)
    have hc := mass_nonneg W r hμ k (q s false :: t) (q s true :: z)
    have hd : mass W r μ k t z + e * mass W r μ k t z' ≤
        (1+e) * mass W r μ k (q s true :: q s false :: t) z := by
      rcases hz with rfl | ⟨h,j,rfl⟩
      · rw [add_mul, one_mul, mass, mass]
        have h₁ := mul_nonneg hμ hb
        have h₂ := mul_nonneg hμ hc
        nlinarith only [h₁,h₂,mul_nonneg he h₁,mul_nonneg he h₂]
      · have hd := mass_nonneg W r hμ k t (q s j :: z)
        have hu := mul_nonneg he (mass_nonneg W r hμ k (q s true :: q s false :: t) z)
        rw [add_mul,one_mul]
        apply le_add_of_le_of_nonneg _ hu
        rw [mass,mass]
        cases j
        · linarith only [mul_nonneg hμ hc,mul_le_mul_of_nonneg_right h hd]
        · rw [mass]
          have hh := mass_nonneg W r hμ k t (q s false :: q s true :: z)
          linarith only [mul_nonneg hμ hb,mul_nonneg hμ (mul_nonneg hμ hh),mul_le_mul_of_nonneg_right h hd]
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 1+e),mul_zero]
    refine max_le (by positivity) ?_
    linarith only [hd,le_max_right 0 (1-mass W r μ k t z),
      mul_le_mul_of_nonneg_left (le_max_right 0 (1-mass W r μ k t z')) he]
  · simp

include hp in
lemma score_zero (hμ : 0 ≤ μ) (l : ℕ) (s : S) (z : List (Point n × Point n)) (hz : z.length = k)
    (hs : PowerMarginWindows.separated r z) (hh : ∀ a ∈ z, hits W r a) :
    score step p q W r μ k test l s z = 0 := by
  have h (a : S) (t : List (Point n × Point n)) :
      (if test a then max 0 (1-mass W r μ k t z) else 0) = 0 := by
    rw [max_eq_left (sub_nonpos.mpr (mass_large W r hμ k t z hz hs hh))]
    simp
  unfold score
  apply le_antisymm
  · simpa only [one_mul,neg_one_mul,add_neg_cancel] using linear step q hp l s
      (f := fun a t => if test a then max 0 (1-mass W r μ k t z) else 0)
      (g := fun _ _ => 0) (j := fun _ _ => 0) (u := 1) (v := -1)
      (fun a t => by rw [h]; simp)
  · exact nonneg step q hp l s (by intro a t; rw [h])

lemma scale {a b c e : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a)
    (h : (1+e)*a ≤ b+e*c) : (1+e)*a^2 ≤ b^2 + e*c^2 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+e)
  nlinarith only [pow_le_pow_left₀ (by positivity) h 2,mul_nonneg he (sq_nonneg (b-c))]

include hp in
lemma score_bound (hμ : 0 ≤ μ) (l : ℕ) (s : S)
    (z z' : List (Point n × Point n)) {g : ℝ} (hg : g ∈ Set.Icc (1/4:ℝ) (3/4))
    (hz : z' = z ∨ 8*(p s-g)^2 ≤ μ ∧ ∃ j, z' = q s j :: z) :
    let Z := fun u => mix g ((score step p q W r μ k test l (step s true) u)^2)
      ((score step p q W r μ k test l (step s false) u)^2)
    (score step p q W r μ k test (l+1) s z)^2 ≤ Z z + 8*(p s-g)^2 * Z z' := by
  intro Z
  let x := fun b => tail step p q W r μ k test s l b z
  have h (b) := scale (by positivity : 0 ≤ 8*(p s-g)^2)
    (tail_nonneg step q W r μ k test hp s l b z)
    (tilt step q W r μ k test hp hμ s l b z z' (by positivity) hz)
  refine le_trans (comparison_cost (p := p s) (x := x true) (y := x false) hg) ?_
  unfold mix Z x
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (h true) (show 0 ≤ g by linarith [hg.1]),
    mul_le_mul_of_nonneg_left (h false) (show 0 ≤ 1-g by linarith [hg.2])]

include hp in
lemma transfer (N : ℕ) (s : S) (bad : S × List (Point n × Point n) → Bool)
    (hb : ∀ a (t : List (Point n × Point n)), t.length ≤ 2*N → 1/4 ≤ mass W r μ k t [] → bad (a,t.reverse)) :
    3/4 * acceptance step p test N s ≤ score step p q W r μ k test N s [] +
      3/4 * acceptance (append step q) (fun z => p z.1) bad N (s,[]) := by
  suffices ∀ l a (u : List (Point n × Point n)), u.length + 2*l ≤ 2*N →
      3/4 * acceptance step p test l a ≤
      paths step p q l a (fun b t => if test b then max 0 (1-mass W r μ k (u ++ t) []) else 0) +
      3/4 * acceptance (append step q) (fun z => p z.1) bad l (a,u.reverse) from
    by simpa only [score,List.nil_append,List.reverse_nil] using this N s [] (by simp)
  intro l
  induction l with
  | zero =>
    intro a u hu
    simp only [acceptance,paths,List.append_nil]
    have hh := hb a u (by omega)
    split_ifs
    all_goals first | linarith only [le_max_left (0:ℝ) (1-mass W r μ k u [])] |
      linarith [show ¬1/4 ≤ mass W r μ k u [] by grind, le_max_right (0:ℝ) (1-mass W r μ k u [])]
  | succ l ih =>
    intro a u hu
    have h (b) := ih (step a b) (u ++ [q a true, q a false]) (by simp; omega)
    simp only [acceptance,paths,mix,append,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.cons_append,List.append_assoc] at h ⊢
    linarith only [mul_le_mul_of_nonneg_left (h true) (hp a).1,
      mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr (hp a).2)]

end LongTails.Proofs.PowerMarginMarks

namespace LongTails.Proofs.PowerMarginMarks

open PowerMarginHistory DuelingBinaryTesting EuclideanGridNet PowerMarginPrediction
variable {S : Type*} {n : ℕ}

lemma disclose (step : S → Bool → S) {p : S → ℝ} (q : S → Bool → Point n × Point n)
    (W : Point n →L[ℝ] Point n) (r : ℝ) {μ : ℝ} (k : ℕ) (test : S → Bool)
    (hp : ∀ s, p s ∈ Set.Icc (0:ℝ) 1)
    (hμ : 0 ≤ μ) (l : ℕ) (s : S)
    (z : List (Point n × Point n)) {g : ℝ} (hg : g ∈ Set.Icc (1/4:ℝ) (3/4))
    (he : 8*(p s-g)^2 ≤ μ) (j : Bool) :
    let Z := fun u => mix g ((score step p q W r (4*μ) k test l (step s true) u)^2)
      ((score step p q W r (4*μ) k test l (step s false) u)^2)
    (1+4*μ)*(score step p q W r (4*μ) k test (l+1) s z)^2 ≤
      (1+min μ 8)*(Z z + 4*μ * Z (q s j :: z)) := by
  intro Z
  let x := fun b => tail step p q W r (4*μ) k test s l b z
  have h (b) := scale (by positivity : 0 ≤ 4*μ)
    (tail_nonneg step q W r (4*μ) k test hp s l b z)
    (tilt step q W r (4*μ) k test hp (by positivity) s l b z (q s j :: z)
      (by positivity) (Or.inr ⟨le_rfl,j,rfl⟩))
  have hb : 8*(p s-g)^2 ≤ 8 := by nlinarith [hg.1,hg.2,(hp s).1,(hp s).2]
  have hg₀ : 0 ≤ g := by linarith [hg.1]
  have hg₁ : 0 ≤ 1-g := by linarith [hg.2]
  have hpos : 0 ≤ mix g (x true ^2) (x false ^2) :=
    add_nonneg (mul_nonneg hg₀ (sq_nonneg _)) (mul_nonneg hg₁ (sq_nonneg _))
  have h₁ := (comparison_cost (p := p s) (x := x true) (y := x false) hg).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right (le_min he hb) 1) hpos)
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+4*μ)) ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Z x mix
  linarith only [mul_le_mul_of_nonneg_left (h true) hg₀,mul_le_mul_of_nonneg_left (h false) hg₁]

end LongTails.Proofs.PowerMarginMarks
