import LongTails.Proofs.MeanLogisticExecution
import LongTails.Proofs.SeparableLogisticRareDynamics

open LongTails.Setups.SeparableLogisticLossGDExpectation
open LongTails.Proofs.SeparableLogisticRareDynamics (softplus)
open scoped RealInnerProductSpace
open Real

namespace LongTails.Proofs.MeanLogistic

noncomputable section

structure Frame (p : Params) where
  e : Fin 4 ↪ Fin p.d
  s : Fin 4 → ℝ
  unit : ∀ i, s i ^ 2 = 1

variable {p : Params}

namespace Frame

variable (f : Frame p)

def coord (w : Point p) (j : Fin 4) : ℝ := f.s j * w (f.e j)

def vec (a b c d : ℝ) : Point p :=
  ∑ j : Fin 4, EuclideanSpace.single (f.e j) (f.s j * ![a,b,c,d] j)

lemma eval (a b c d : ℝ) (j : Fin 4) :
    f.coord (f.vec a b c d) j = ![a,b,c,d] j := by
  simp [coord, vec, Pi.single_apply, f.e.injective.eq_iff, ← mul_assoc, ← sq, f.unit]

lemma score (w : Point p) (a b c d : ℝ) :
    ⟪w, f.vec a b c d⟫ =
    f.coord w 0 * a + f.coord w 1 * b + f.coord w 2 * c + f.coord w 3 * d := by
  simp [vec, coord, inner_add_right, EuclideanSpace.inner_single_right, Fin.sum_univ_four]
  ring

lemma dot (a b c d u v w z : ℝ) :
    ⟪f.vec a b c d, f.vec u v w z⟫ = a*u + b*v + c*w + d*z := by
  simp [score, eval]

lemma norm (a b c d : ℝ) :
    ‖f.vec a b c d‖^2 = a^2 + b^2 + c^2 + d^2 := by
  rw [← real_inner_self_eq_norm_sq, dot]
  ring

lemma update (w v : Point p) (s : ℝ) (j : Fin 4) :
    f.coord (w + s • v) j = f.coord w j + s * f.coord v j := by
  simp [coord]
  ring

lemma step_coord (x : Rows p) (η : ℝ) (w : Point p) (j : Fin 4) :
    f.coord (step x η w) j = f.coord w j +
      η * ((∑ i, sigmoid (-⟪w,x i⟫) * f.coord (x i) j) / p.n) := by
  simp only [step, gradient, smul_neg, sub_neg_eq_add, smul_smul]
  rw [update]
  simp [coord, Finset.mul_sum, div_eq_mul_inv, mul_comm, mul_assoc]

end Frame

structure Groups (p : Params) where
  k : ℕ
  r : ℕ
  l : ℕ
  kp : 0 < k
  rp : 0 < r
  lp : 0 < l
  total : k + k + r + l = p.n

namespace Groups

variable (G : Groups p)

def m := (G.k:ℝ) / p.n
def α := (G.r:ℝ) / p.n
def β := (G.l:ℝ) / p.n

abbrev Index := Fin G.k ⊕ (Fin G.k ⊕ (Fin G.r ⊕ Fin G.l))

def idx : G.Index ≃ Fin p.n :=
  Fintype.equivOfCardEq (by simp [Index, ← G.total, add_assoc])

def rows (a b c d : Point p) : Rows p :=
  fun i => Sum.elim (fun _ => a) (Sum.elim (fun _ => b)
    (Sum.elim (fun _ => c) (fun _ => d))) (G.idx.symm i)

lemma average (a b c d : Point p) (F : Point p → ℝ) :
    (∑ i, F (G.rows a b c d i)) / p.n =
    G.m * F a + G.m * F b + G.α * F c + G.β * F d := by
  rw [← G.idx.sum_comp (fun i => F (G.rows a b c d i))]
  simp [Index, Fintype.sum_sum_type, rows, m, α, β]
  ring

lemma radius (a b c d : Point p) (ha : ‖a‖ ≤ p.R) (hb : ‖b‖ ≤ p.R)
    (hc : ‖c‖ ≤ p.R) (hd : ‖d‖ ≤ p.R) (hit : ‖a‖ = p.R ∨ ‖d‖ = p.R) :
    (⨆ i, ‖G.rows a b c d i‖) = p.R := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    obtain ⟨j, rfl⟩ := G.idx.surjective i
    rcases j with j|j|j|j <;> simp [rows, ha, hb, hc, hd]
  · rcases hit with hit|hit
    · apply le_trans _ (le_ciSup (Finite.bddAbove_range _) (G.idx (.inl ⟨0,G.kp⟩)))
      simp [rows, hit]
    · apply le_trans _ (le_ciSup (Finite.bddAbove_range _)
        (G.idx (.inr (.inr (.inr ⟨0,G.lp⟩)))))
      simp [rows, hit]

lemma margin_eq (a b c d u : Point p) (_gp : 0 < p.γ)
    (hu : ‖u‖ = 1) (ha : ⟪u,a⟫ = p.γ) (hb : ⟪u,b⟫ = p.γ)
    (hc : ⟪u,c⟫ = p.γ) (hd : ⟪u,d⟫ = p.γ)
    (bound : ∀ v : Point p, ‖v‖ = 1 → p.γ < ⟪v,a⟫ → p.γ < ⟪v,b⟫ → p.γ < ⟪v,c⟫ → False) :
    margin (G.rows a b c d) = p.γ := by
  let h (v : {v : Point p // ‖v‖ = 1}) := ⨅ i, ⟪v.val, G.rows a b c d i⟫
  have hi (v) : h v ≤ p.γ := by
    by_contra! bad
    have all (j : G.Index) := bad.trans_le (ciInf_le
      (Finite.bddBelow_range (fun i => ⟪v.val,G.rows a b c d i⟫)) (G.idx j))
    apply bound v.val v.property
    · simpa [rows] using all (.inl ⟨0,G.kp⟩)
    · simpa [rows] using all (.inr (.inl ⟨0,G.kp⟩))
    · simpa [rows] using all (.inr (.inr (.inl ⟨0,G.rp⟩)))
  let v : {v : Point p // ‖v‖ = 1} := ⟨u, hu⟩
  have : Nonempty {v : Point p // ‖v‖ = 1} := ⟨v⟩
  have bd : BddAbove (Set.range h) := ⟨p.γ, by rintro _ ⟨w,rfl⟩; exact hi w⟩
  refine le_antisymm (ciSup_le hi) (le_trans ?_ (le_ciSup bd v))
  apply le_ciInf
  intro i
  obtain ⟨j,rfl⟩ := G.idx.surjective i
  rcases j with j|j|j|j <;> simp [v, rows, ha, hb, hc, hd]

end Groups

end

end LongTails.Proofs.MeanLogistic
