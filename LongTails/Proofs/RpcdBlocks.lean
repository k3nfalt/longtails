import LongTails.Proofs.RpcdExecution
import LongTails.Proofs.RpcdModes

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent

namespace LongTails.Proofs.Rpcd

abbrev Layout (m k r n : ℕ) := ((Fin m × Fin k) ⊕ Fin r) ≃ Fin n

variable {m k r n : ℕ}

lemma layout_exists (h : m*k + r = n) : Nonempty (Layout m k r n) :=
  ⟨Fintype.equivOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod, h])⟩

namespace Layout

variable (E : Layout m k r n)

def cell (g : Fin m) (t : Fin k) : Fin n := E (.inl (g,t))

def blank (j : Fin r) : Fin n := E (.inr j)

def tag (i : Fin n) : Option (Fin m) :=
  Sum.elim (fun p => some p.1) (fun _ => none) (E.symm i)

lemma tag_cell (g : Fin m) (t : Fin k) : E.tag (E.cell g t) = some g := by
  simp [tag, cell]

lemma tag_blank (j : Fin r) : E.tag (E.blank j) = none := by simp [tag, blank]

lemma all (i : Fin n) : (∃ g t, i = E.cell g t) ∨ ∃ j, i = E.blank j := by
  obtain ⟨p,rfl⟩ := E.surjective i
  cases p with
  | inl p => exact Or.inl ⟨p.1,p.2,rfl⟩
  | inr j => exact Or.inr ⟨j,rfl⟩

lemma total (f : Fin n → ℝ) :
    ∑ i, f i = (∑ g, ∑ t, f (E.cell g t)) + ∑ j, f (E.blank j) := by
  rw [← E.sum_comp f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

def mass (x : Point n) (g : Fin m) : ℝ := ∑ t, x (E.cell g t)

def load (x : Point n) : ℝ := ∑ g, E.mass x g

def common (i j : Fin n) : ℝ :=
  if E.tag i = none ∨ E.tag j = none then (if i = j then 2 else 0)
  else 1 + (if E.tag i = E.tag j then 1 else 0)

def matrix (s : ℝ) : Hessian n :=
  s • (1 : Hessian n) + ((1-s)/2) • Matrix.of E.common

lemma matrix_symm (s : ℝ) : (E.matrix s).IsHermitian := by
  ext i j
  simp [matrix, common, Matrix.one_apply, eq_comm, or_comm]

lemma grad (s : ℝ) (x : Point n) (g : Fin m) (t : Fin k) :
    (E.matrix s).mulVec x (E.cell g t) =
      s*x (E.cell g t) + (1-s)/2 * (E.load x + E.mass x g) := by
  have he : (Matrix.of E.common).mulVec x (E.cell g t) = E.load x + E.mass x g := by
    change (∑ j, E.common (E.cell g t) j * x j) = _
    rw [E.total]
    simp [common, cell, blank, tag, add_mul, sum_add_distrib,
      load, mass, ite_mul]
  simp only [matrix, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, he]

lemma inactive (s : ℝ) (x : Point n) (j : Fin r) :
    (E.matrix s).mulVec x (E.blank j) = x (E.blank j) := by
  have he : (Matrix.of E.common).mulVec x (E.blank j) = 2*x (E.blank j) := by
    change (∑ i, E.common (E.blank j) i * x i) = _
    simp [common, tag_blank, ite_mul]
  simp only [matrix, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, he]
  ring

lemma form (s : ℝ) (x : Point n) :
    quad (gram (E.matrix s) s) x =
      (1-s)/2*((E.load x)^2 + ∑ g, (E.mass x g)^2) + (1-s) * ∑ j, (x (E.blank j))^2 := by
  rw [quad, dotProduct, E.total]
  simp only [gram_apply, E.grad, E.inactive, add_sub_cancel_left]
  congr 1
  · have hh (g : Fin m) :
        (∑ t, x (E.cell g t) * ((1-s)/2 * (E.load x + E.mass x g))) =
          (1-s)/2 * (E.mass x g * E.load x + (E.mass x g)^2) := by
      rw [← sum_mul]
      change E.mass x g * _ = _
      ring
    simp_rw [hh]
    rw [← mul_sum, sum_add_distrib, ← sum_mul]
    change _ * (E.load x * E.load x + _) = _
    rw [sq]
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma good {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) : Model (E.matrix s) s := by
  refine ⟨hs,hu,?_,?_⟩
  · intro i
    rcases E.all i with ⟨g,t,rfl⟩|⟨j,rfl⟩ <;>
      simp [matrix, common, tag_cell, tag_blank]
    ring
  · have hh : (gram (E.matrix s) s).IsHermitian :=
      (E.matrix_symm s).sub (isHermitian_one.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint s))
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
    intro x
    rw [star_trivial]
    change 0 ≤ quad (gram (E.matrix s) s) x
    rw [E.form]
    have ha := sub_nonneg.mpr hu
    positivity

lemma same_column (g : Fin m) (t u : Fin k) (i : Fin n) :
    E.common i (E.cell g t) = E.common i (E.cell g u) := by
  rcases E.all i with ⟨j,l,rfl⟩|⟨j,rfl⟩
  · simp [common, tag_cell]
  · simp [common, cell, blank, tag]

lemma null_pair (s : ℝ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ x : Point n, x ≠ 0 ∧ (E.matrix s).mulVec x = s • x := by
  let g : Fin m := ⟨0, by omega⟩
  let t : Fin k := ⟨0, by omega⟩
  let u : Fin k := ⟨1, by omega⟩
  have hn : E.cell g t ≠ E.cell g u := by simp [cell, t, u]
  let x := pulse (E.cell g t) 1 - pulse (E.cell g u) 1
  refine ⟨x, ?_, ?_⟩
  · intro hx
    have hh := congrFun hx (E.cell g t)
    simp [x, pulse, Pi.single_eq_of_ne hn] at hh
  · have hh : (Matrix.of E.common).mulVec x = 0 := by
      ext i
      simp only [x, pulse, dotProduct_sub, Matrix.mulVec, dotProduct_single,
        Matrix.of_apply, E.same_column g t u i, sub_self, Pi.zero_apply]
    simp only [matrix, add_mulVec, smul_mulVec, one_mulVec, hh, smul_zero, add_zero]

lemma accepted (p : Problem) (F : Layout m k r p.n) (hp : p.Valid) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    p.accepts (F.matrix p.σ) :=
  ⟨(F.good hp.1 hp.2.1).diag, (F.good hp.1 hp.2.1).psd, F.null_pair _ hm hk⟩

def initial (i : Fin n) : ℝ := if E.tag i = none then 0 else 1

lemma initial_cell (g : Fin m) (t : Fin k) : E.initial (E.cell g t) = 1 := by
  simp [initial, tag_cell]

lemma initial_mass (g : Fin m) : E.mass E.initial g = k := by simp [mass, initial_cell]

lemma initial_load : E.load E.initial = m*k := by simp [load, initial_mass]

lemma initial_size : squaredDistance E.initial = m*k := by
  rw [squaredDistance, E.total]
  simp [initial, tag_cell, tag_blank]

def difference (g j : Fin m) (i : Fin n) : ℝ :=
  (if E.tag i = some g then 1 else 0) - (if E.tag i = some j then 1 else 0)

lemma difference_cell (g j l : Fin m) (t : Fin k) :
    E.difference g j (E.cell l t) = (if l = g then 1 else 0) - (if l = j then 1 else 0) := by
  simp [difference, tag_cell]

lemma difference_mass (g j l : Fin m) :
    E.mass (E.difference g j) l =
      k * ((if l = g then 1 else 0) - (if l = j then 1 else 0)) := by
  simp [mass, difference_cell, mul_sub, mul_ite]

lemma difference_load (g j : Fin m) : E.load (E.difference g j) = 0 := by
  simp [load, difference_mass, ← mul_sum, sum_sub_distrib]

lemma difference_dot (g j : Fin m) (y : Point n) :
    E.difference g j ⬝ᵥ y = E.mass y g - E.mass y j := by
  rw [dotProduct, E.total]
  simp [difference, tag_cell, tag_blank, sub_mul, sum_sub_distrib, ite_mul, mass]

lemma difference_size (g j : Fin m) (hgj : g ≠ j) :
    squaredDistance (E.difference g j) = 2*k := by
  rw [square_dot, E.difference_dot, E.difference_mass, E.difference_mass]
  simp [hgj, Ne.symm hgj]
  ring

lemma difference_eigen (s : ℝ) (g j : Fin m) :
    (E.matrix s).mulVec (E.difference g j) =
      (s+(1-s)/2*k) • E.difference g j := by
  ext i
  rcases E.all i with ⟨l,t,rfl⟩|⟨b,rfl⟩
  · rw [Pi.smul_apply, smul_eq_mul, E.grad, E.difference_mass, E.difference_load, E.difference_cell]
    ring
  · rw [Pi.smul_apply, E.inactive]
    simp [difference, tag_blank]

end Layout

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd.Layout

variable {m k r n : ℕ} (E : Layout m k r n)

def perm (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) :=
  E.symm.trans ((Equiv.sumCongr (Equiv.prodCongr u v) (Equiv.refl _)).trans E)

lemma perm_cell (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin k)) (g : Fin m) (t : Fin k) :
    E.perm u v (E.cell g t) = E.cell (u g) (v t) := by
  simp [perm, cell]

lemma perm_blank (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin k)) (i : Fin r) :
    E.perm u v (E.blank i) = E.blank i := by
  simp [perm, blank]

lemma perm_matrix (s : ℝ) (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin k))
    (i j : Fin n) : E.matrix s (E.perm u v i) (E.perm u v j) = E.matrix s i j := by
  have ht (w : Fin n) : E.tag (E.perm u v w) = (E.tag w).map u := by
    rcases E.all w with ⟨g,t,rfl⟩|⟨b,rfl⟩
    · simp [perm_cell, tag_cell]
    · simp [perm_blank, tag_blank]
  have hw : (E.tag i).map u = (E.tag j).map u ↔ E.tag i = E.tag j := by
    cases E.tag i <;> cases E.tag j <;> simp
  simp [matrix, Matrix.one_apply, common, ht, hw]

lemma mean_difference (s : ℝ) (hk : 0 < k) (g j : Fin m) :
    ∃ z : ℝ, center (E.matrix s) (E.difference g j) univ = z • E.difference g j := by
  let y := center (E.matrix s) (E.difference g j) univ
  let u := Equiv.swap g j
  let v := Equiv.refl (Fin k)
  have he : E.difference g j ∘ E.perm u v = -E.difference g j := by
    ext i
    rcases E.all i with ⟨l,t,rfl⟩|⟨b,rfl⟩
    · rw [Function.comp_apply, E.perm_cell, Pi.neg_apply, difference_cell, difference_cell]
      have h₁ : u l = g ↔ l = j := by
        simpa [u] using (u.eq_symm_apply (x := g) (y := l)).symm
      have h₂ : u l = j ↔ l = g := by
        simpa [u] using (u.eq_symm_apply (x := j) (y := l)).symm
      simp only [h₁,h₂]
      ring
    · simp [difference, perm_blank, tag_blank]
  have ha (i : Fin n) : y (E.perm u v i) = -y i := by
    have hh := center_rename _ (E.perm_matrix s u v) (E.difference g j)
    rw [he, center_neg] at hh
    exact (congrFun hh i).symm
  have hb (l : Fin m) (t w : Fin k) : y (E.cell l t) = y (E.cell l w) := by
    let e := Equiv.swap t w
    have hd : E.difference g j ∘ E.perm (Equiv.refl _) e = E.difference g j := by
      ext i
      rcases E.all i with ⟨l',t',rfl⟩|⟨b,rfl⟩
      · simp [perm_cell, difference_cell]
      · simp [perm_blank]
    have hh := center_rename _ (E.perm_matrix s (Equiv.refl _) e) (E.difference g j)
    rw [hd] at hh
    simpa [Function.comp_apply, E.perm_cell, e, y] using congrFun hh (E.cell l t)
  by_cases hg : g = j
  · subst j
    refine ⟨0, ?_⟩
    ext i
    have hh : y i = -y i := by
      rcases E.all i with ⟨l,t,rfl⟩|⟨b,rfl⟩
      · simpa [perm_cell, u, v] using ha (E.cell l t)
      · simpa [perm_blank] using ha (E.blank b)
    change y i = _
    rw [zero_smul, Pi.zero_apply]
    linarith
  let t₀ : Fin k := ⟨0,hk⟩
  refine ⟨y (E.cell g t₀), ?_⟩
  ext i
  change y i = _
  rw [Pi.smul_apply, smul_eq_mul]
  have hh := ha i
  rcases E.all i with ⟨l,t,rfl⟩|⟨b,rfl⟩
  · rw [E.difference_cell]
    rw [perm_cell] at hh
    by_cases h₁ : l = g
    · subst l
      simpa [hg] using hb g t t₀
    by_cases h₂ : l = j
    · subst l
      simp [u, v] at hh
      simp [h₁]
      linarith [hb g t t₀]
    · simp [u, v, Equiv.swap_apply_of_ne_of_ne h₁ h₂] at hh
      simp [h₁,h₂]
      linarith
  · rw [E.perm_blank] at hh
    simp [difference, tag_blank]
    linarith

def dispersion (x : Point n) := ∑ g, ∑ j, (E.mass x g - E.mass x j)^2

lemma squares (f : Fin m → ℝ) :
    (∑ g, ∑ j, (f g - f j)^2) = 2*m*(∑ g, (f g)^2) - 2*(∑ g, f g)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, ← mul_sum, ← sum_mul]
  ring

lemma dispersion_bound (x : Point n) : E.dispersion x ≤ 2*m*k*squaredDistance x := by
  have he (g) : E.mass x g ^ 2 ≤ k * ∑ t, x (E.cell g t)^2 := by
    simpa [mass] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1:ℝ))
      (fun t => x (E.cell g t))
  have hh := sum_le_sum (s := univ) (fun g _ => he g)
  rw [← mul_sum] at hh
  rw [dispersion, squares, squaredDistance, E.total]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m),
    sq_nonneg (∑ g, E.mass x g),
    show (0:ℝ) ≤ m*k*∑ j, x (E.blank j)^2 by positivity]

lemma dispersion_persists {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hk : 0 < k)
    (x : Point n) :
    persistent s ((1-s)/2*k) * E.dispersion x ≤ epoch (E.matrix s) E.dispersion x := by
  have hp (g j : Fin m) : persistent s ((1-s)/2*k) * (E.mass x g - E.mass x j)^2 ≤
      epoch (E.matrix s) (fun w => (E.mass w g - E.mass w j)^2) x := by
    by_cases h : g = j
    · simp [h, epoch, av]
    have hn : E.difference g j ≠ 0 := by
      intro he
      have hh := E.difference_size g j h
      rw [he] at hh
      have hm : (0:ℝ) < k := by exact_mod_cast hk
      simp [squaredDistance] at hh
      linarith
    obtain ⟨z,hz⟩ := E.mean_difference s hk g j
    have ha := sub_nonneg.mpr hu
    simpa only [difference_dot] using (E.good hs hu).persist
      (v := (1-s)/2*k) (by positivity) hn (E.difference_eigen s g j) hz x
  simp only [dispersion, mul_sum, epoch, av, expect_sum_comm]
  exact sum_le_sum fun g _ => sum_le_sum fun j _ => hp g j

lemma dispersion_repeats {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hk : 0 < k)
    (x : Point n) (l : ℕ) :
    persistent s ((1-s)/2*k) ^ l * E.dispersion x ≤ repeats (E.matrix s) l E.dispersion x := by
  induction l with
  | zero => simp [repeats]
  | succ l ih =>
    have hh := repeats_mono (E.dispersion_persists hs hu hk) (E.matrix s) l x
    rw [repeats_mul] at hh
    rw [repeats, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans hh

end LongTails.Proofs.Rpcd.Layout

end
