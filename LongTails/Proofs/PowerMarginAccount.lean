import LongTails.Proofs.PowerMarginReport

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReport

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking
  PowerMarginDual PowerMarginSpin PowerMarginBand PowerMarginTriangle

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V}

namespace Shift

variable (A : Shift S) (P : Screen n V)

noncomputable def accum (k : ℕ) := upto k (A.gain P)

lemma nice (k : ℕ) : Nice (A.accum P k) := by
  unfold accum upto
  apply Nice.sum
  intro i _
  split
  · exact A.good _ _
  exact fun _ => MemLp.zero

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma past_prefix (k : ℕ) : Past k (A.accum P k) := by
  intro t u he
  simp only [accum,upto,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  split
  · rename_i hi; exact A.online P i t u (he.mono hi)
  rfl

lemma packed (k : ℕ) : pack F (A.accum P k) = upto k (fun i => pack F (A.gain P i)) := by
  let b := fun i : Fin n => if i.val < k then A.gain P i else 0
  have hb (i : Fin n) (_ : i ∈ univ) : Nice (b i) := by
    unfold b; split
    · exact A.good _ _
    exact fun _ => MemLp.zero
  unfold accum upto
  rw [sum_pack F _ hb]
  refine sum_congr rfl fun i _ => ?_
  unfold b
  split
  · rfl
  have hz : Nice (0 : Tape n → E → V) := fun _ => MemLp.zero
  simpa using square F hz

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
lemma null_sum (k : ℕ) (t : Tape n) (v : V) : A.carried k t (S.J v) = 0 := by
  rw [carried,upto,LinearMap.sum_apply]
  apply sum_eq_zero
  intro i _
  split
  · exact A.null _ _ _
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma account (t : Tape n) (x : E) {k : ℕ} (hk : k ≤ n) (j : ℕ) (hj : k ≤ j) :
    proj (P.P t) j (A.accum P k t x) =
      proj (P.P t) j (S.row k t x + A.carried k t (rest F k t x)) := by
  induction k with
  | zero => simp [accum,carried,upto,Shelf.row]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have he (u : ℕ) : rest F u t x = x - F.signal u t x := rfl
    have hq : rest F (i.val+1) t x = rest F i t x - F.mark i t x • F.v i t := by
      rw [he,he,F.cost]; abel
    have ha : A.accum P (k+1) t x = A.accum P k t x + A.gain P i t x := by
      rw [accum,accum,PowerMarginReport.next i]; rfl
    have hb : A.carried (k+1) t = A.carried k t + A.M i t :=
      PowerMarginReport.next i _
    rw [ha,hb,map_add,ih (by omega) (by omega),S.row_next i,LinearMap.add_apply]
    change _ + proj (P.P t) j (F.mark i t x • A.gap P i t +
      A.M i t (rest F (i.val+1) t x)) = _
    rw [gap,map_add _ (_ • _),map_smul,nested (P.mono t) hj]
    simp only [show rest F (k+1) t x = _ from hq,map_sub,map_smul,map_add,smul_sub,
      show i.val = k from rfl]
    abel

end Shift
end LongTails.Proofs.PowerMarginReport
open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReport

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking
  PowerMarginDual PowerMarginSpin PowerMarginBand PowerMarginTriangle

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V}

namespace Shift

variable (A : Shift S) (P : Screen n V)

noncomputable def center (k : ℕ) (t : Tape n) :=
  LinearMap.adjoint S.J.toLinearMap - A.carried k t

omit [MeasurableSpace E] [BorelSpace E] in
lemma center_id (k : ℕ) (t : Tape n) (v : V) : A.center k t (S.J v) = v := by
  rw [center,LinearMap.sub_apply,A.null_sum,sub_zero]
  apply ext_inner_left ℝ
  intro u
  exact (PowerMarginDual.coord S u (S.J v)).trans (S.J.inner_map_map _ _)

omit [MeasurableSpace E] [BorelSpace E] in
lemma centered (k : ℕ) (t : Tape n) (x : E) :
    A.center k t (rest F k t x) =
      latent S x - (S.row k t x + A.carried k t (rest F k t x)) := by
  have he : LinearMap.adjoint S.J.toLinearMap (F.signal k t x) = S.row k t x := by
    apply ext_inner_right ℝ
    intro u
    rw [LinearMap.adjoint_inner_left,S.compress]
    rfl
  rw [center,LinearMap.sub_apply,rest,map_sub,he,latent,sub_add_eq_sub_sub]

omit [MeasurableSpace E] [BorelSpace E] in
lemma exchange {k : ℕ} (hk : k ≤ n) (t : Tape n) (x : E) {v : V} (hv : v ∈ P.P t k) :
    ⟪latent S x,v⟫ - ⟪A.accum P k t x,v⟫ = ⟪A.center k t (rest F k t x),v⟫ := by
  rw [centered,inner_sub_left]
  have hh : proj (P.P t) k v = v := Submodule.starProjection_eq_self_iff.mpr hv
  rw [← hh,← PowerMarginDrops.symm _ _ (A.accum P k t x),A.account P t x hk k le_rfl,
    PowerMarginDrops.symm]

variable {m : ℕ} {C L : ℝ}

lemma estimate (hc : 0 ≤ C) (hm : (1/2:ℝ)^m * 4 ≤ F.m.γ)
    (hr : ∀ i t, ∃ r, 0 < r ∧ r ≤ 4 ∧ ‖A.gap P i t‖^2 ≤ C*r ∧
      (r ≤ F.m.γ ∨ ∃ u, (F.post i i.isLt.le t).Calm u ∧ r ≤ ⟪F.v i t,u⟫))
    (hl : Checked (fun i => pack F (A.bump i)) L) :
    Checked (fun i => pack F (A.gain P i))
      (√(n*(72*C*(F.m.δ^2*(5+32*m)))) + L) := by
  have hh (i : Fin n) : ‖pack F (shock F i (A.gap P i))‖^2 ≤
      72*C*(F.m.δ^2*(5+32*m)) := by
    apply variance F i (A.gap_past P i)
    intro t
    obtain ⟨r,h₁,h₂,h₃,h₄⟩ := hr i t
    exact charge F i t h₁ h₂ hc h₃ hm h₄
  unfold gain
  simp_rw [fun i => plus F (shock_nice F i (A.gap P i))
    (show Nice (A.bump i) from PowerMarginAmplify.nice _ (rest_nice F _))]
  exact (martingale F (A.gap_past P) _ hh).add hl

end Shift
end LongTails.Proofs.PowerMarginReport
