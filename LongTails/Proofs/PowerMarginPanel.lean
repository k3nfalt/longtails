import LongTails.Proofs.PowerMarginBeacon

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginLamp.Lamp

open PowerMarginTriangle PowerMarginWalk PowerMarginShine PowerMarginRail PowerMarginQuartic PowerMarginBlocks PowerMarginWeave PowerMarginSpin PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E}
  (L : Lamp n E V) (F : Forest n E)

def Tight (a R : ℝ) := ∀ t x, ∑ i, a^2 * ⟪L.v i t,x⟫^2 ≤ R*‖x‖^2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
lemma framed {a R : ℝ} (ht : L.Tight a R) (h : ∀ i t x, |L.b i t x| ≤ a) :
    L.Frame R := by
  intro x t y
  exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr ((h i t x).trans (le_abs_self _))) (sq_nonneg _)) (ht t y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
lemma synthesis {a R : ℝ} (ha : 0 < a) (ht : L.Tight a R) (hr : 0 ≤ R) (t : Tape n)
    {c z : Fin n → ℝ} (hz : ∀ i, c i ^2 ≤ a^2*z i) :
    ‖∑ i, c i • L.v i t‖^2 ≤ R * ∑ i, z i := by
  let y := ∑ i, c i • L.v i t
  have hc := sum_le_sum (s:=univ) fun i _ => hz i
  rw [← mul_sum] at hc
  have he : ‖y‖^2 = ∑ i, c i * ⟪L.v i t,y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold y
    simp only [sum_inner,real_inner_smul_left]
  have hh := sum_mul_sq_le_sq_mul_sq univ c (fun i => ⟪L.v i t,y⟫)
  rw [← he] at hh
  have hx := hh.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _))
  have hp : 0 ≤ ∑ i, z i := nonneg_of_mul_nonneg_right
    ((sum_nonneg (fun i _ => sq_nonneg _)).trans hc) (sq_pos_of_pos ha)
  rw [mul_right_comm] at hx
  have hh := ht t y
  rw [← mul_sum] at hh
  have h' := hx.trans (mul_le_mul_of_nonneg_right hh hp)
  rcases (sq_nonneg ‖y‖).eq_or_lt with h|h
  · exact (h.ge.trans (mul_nonneg hr hp))
  exact le_of_mul_le_mul_right (by rw [← sq]; exact h'.trans_eq (by ring)) h

noncomputable def offset (i : Fin n) (t : Tape n) (x : E) :=
  ((F.trial x).p i t true - 1/2) * L.b i t x

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
lemma halves (i : Fin n) (t : Tape n) (x : E) :
    polarity (t i)*L.b i t x/2 = L.amp F i t x + L.offset F i t x := by
  unfold amp offset State.rise polarity
  split <;> ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma affine : L.wave = L.center F + L.bias F := by
  funext i t x
  simp only [Pi.add_apply,wave,center,bias,L.halves F,offset,add_smul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma wave_stable (i : Fin n) (t : Tape n) : Stable (L.wave i t) := by
  let D := (beam (L.v i t)).toContinuousLinearMap
  refine ⟨((continuous_const.mul (L.hc i t)).div_const 2).smul continuous_const,‖D‖,?_⟩
  intro x
  rw [wave,norm_smul,Real.norm_eq_abs,abs_div,abs_mul,polar,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    linarith [L.hb' i t x])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma bias_stable (i : Fin n) (t : Tape n) : Stable (L.bias F i t) := by
  have he : L.bias F i t = L.wave i t - L.center F i t := by
    rw [L.affine F,Pi.add_apply,Pi.add_apply,add_sub_cancel_left]
  obtain ⟨h,c,hc⟩ := L.wave_stable i t
  obtain ⟨h',d,hd⟩ := L.center_stable F i t
  rw [he]
  exact ⟨h.sub h',c+d,fun x => (norm_sub_le _ _).trans (add_le_add (hc x) (hd x))⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma axis {a R : ℝ} (ha : 0 < a) (ht : L.Tight a R) (hr : 0 ≤ R) (t : Tape n) (x : E)
    {u : ℕ → ℝ} (hu : Test u) (y : V) :
    ‖mix u (L.bias F) t x y‖^2 ≤ R *
      ∑ i, (L.offset F i t x)^2 / a^2 * ⟪L.v i t,y⟫^2 := by
  let c := fun i : Fin n => u i * (L.offset F i t x) * ⟪L.v i t,y⟫
  have he : mix u (L.bias F) t x y = ∑ i, c i • L.v i t := by
    simp only [mix,bias,Finset.sum_apply,Pi.smul_apply,_root_.sum_apply,_root_.smul_apply]
    exact sum_congr rfl fun i _ => by
      change u i • (L.offset F i t x • beam (L.v i t) y) = _
      rw [run,smul_smul,smul_smul]
  rw [he]
  refine L.synthesis ha ht hr t ?_
  intro i
  unfold c
  rw [mul_pow,mul_pow,mul_assoc,← mul_assoc (a^2),mul_div_cancel₀ _ (sq_pos_of_pos ha).ne']
  exact mul_le_of_le_one_left (by positivity)
    (by nlinarith [abs_nonneg (u i),hu i,sq_abs (u i)])

end LongTails.Proofs.PowerMarginLamp.Lamp
