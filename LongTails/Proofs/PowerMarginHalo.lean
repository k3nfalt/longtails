import LongTails.Proofs.PowerMarginPanel
import LongTails.Proofs.PowerMarginSide

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginLamp.Lamp

open PowerMarginTriangle PowerMarginWalk PowerMarginShine PowerMarginRail PowerMarginQuartic PowerMarginBlocks PowerMarginWeave PowerMarginSpin PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E}
  {S : Shelf F V} {Z : Auxiliary S} {L : Lamp n E V}
  {a d R : ℝ}

def Gentle (L : Lamp n E V) (Z : Auxiliary S) (d : ℝ) :=
  0 ≤ d ∧ ∀ i t, ∃ v : V, ‖v‖ ≤ 1 ∧ ∀ x,
    L.offset F i t x ^ 2 ≤ d*(1+⟪v,Z.noise x⟫^2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V]
  [InnerProductSpace ℝ V] in
lemma offset_cont (L : Lamp n E V) (F : Forest n E) (i : Fin n) (t : Tape n) :
    Continuous (L.offset F i t) := by
  have he : L.offset F i t = fun x => polarity (t i)*L.b i t x/2 - L.amp F i t x := by
    funext x; rw [L.halves F,add_sub_cancel_left]
  rw [he]
  exact ((continuous_const.mul (L.hc _ _)).div_const _).sub (L.continuous_amp F i t)

lemma mean (h : L.Gentle Z d) (i : Fin n) (t : Tape n)
    {f : E → ℝ} (hf : PowerMarginSide.Constant Z f) (hi : Integrable f (stdGaussian E))
    (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x => (L.offset F i t x)^2 * f x) (stdGaussian E) ∧
    (∫ x, (L.offset F i t x)^2 * f x ∂stdGaussian E) ≤ 2*d * ∫ x, f x ∂stdGaussian E := by
  obtain ⟨v,hv,hb⟩ := h.2 i t
  obtain ⟨hj,hk⟩ := PowerMarginSide.project hv hf hi hn
  have hm := (hi.add hj).const_mul d
  have hx x : L.offset F i t x ^ 2 * f x ≤ d * (f x + f x * ⟪v,Z.noise x⟫^2) :=
    (mul_le_mul_of_nonneg_right (hb x) (hn x)).trans_eq (by ring)
  constructor
  · refine hm.mono' (((L.offset_cont F i t).pow 2).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn _))]
    exact hx x
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (sq_nonneg _) (hn _)) hm (ae_of_all _ hx)) ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hk) h.1).trans_eq (by ring)

lemma filter (ht : L.Tight a R) (ha : 0 < a) (hr : 0 ≤ R)
    (h : L.Gentle Z d) {u : ℕ → ℝ} (hu : Test u) (t : Tape n)
    {q : E → V} (hq : MemLp q 2 (stdGaussian E)) (hs : PowerMarginSide.Constant Z q) :
    (∫ x, F.likelihood n t x * ‖mix u (L.bias F) t x (q x)‖^2 ∂stdGaussian E) ≤
      (R / a^2 * (2*d)) * ∑ i,
        ∫ x, F.likelihood n t x * ⟪L.v i t,q x⟫^2 ∂stdGaussian E := by
  let f (i : Fin n) (x : E) := F.likelihood n t x * ⟪L.v i t,q x⟫^2
  have hi (i : Fin n) : Integrable (f i) (stdGaussian E) := by
    refine weighted F ?_ _ le_rfl t
    simpa only [Real.norm_eq_abs,sq_abs] using
      (show MemLp (fun x => ⟪L.v i t,q x⟫) (↑(2:ℕ)) (stdGaussian E) from hq.const_inner _).integrable_norm_pow' (p:=2)
  have hf i : PowerMarginSide.Constant Z (f i) := by
    intro x v
    unfold f
    rw [hs x v,PowerMarginSide.likely Z _ _ x v]
  have hh i := mean h i t (hf i) (hi i)
    (fun x => mul_nonneg (present F _ le_rfl t _).le (sq_nonneg _))
  have hm := integrable_finsetSum univ (fun i _ => (hh i).1)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (present F n le_rfl t x).le (sq_nonneg _)) (hm.const_mul (R/a^2))
    (ae_of_all _ ?_)) ?_
  · intro x
    refine (mul_le_mul_of_nonneg_left (L.axis F ha ht hr t x hu (q x))
      (present F _ le_rfl t x).le).trans_eq ?_
    simp only [mul_sum,f]
    exact sum_congr rfl fun i _ => by ring
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hh i).1),mul_assoc,mul_sum _ _ (2*d)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hh i).2) (by positivity)

lemma lean (ht : L.Tight a R) (ha : 0 < a) (hr : 0 ≤ R)
    (h : L.Gentle Z d) {u : ℕ → ℝ} (hu : Test u) {q : Tape n → E → V}
    (hq : Nice q) (hs : ∀ t, PowerMarginSide.Constant Z (q t)) :
    ‖pack F (operate (mix u (L.bias F)) q)‖^2 ≤
      (2*d*R^2/a^4) * ‖pack F q‖^2 := by
  have ht' t x : ∑ i, ⟪L.v i t,x⟫^2 ≤ R/a^2 * ‖x‖^2 := by
    have hh := ht t x
    rw [← mul_sum,mul_comm] at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos ha)]
    exact hh
  have hy t (_ : t ∈ univ) : Integrable (fun x =>
      F.likelihood n t x * ‖q t x‖^2) (stdGaussian E) :=
    weighted F ((hq t).integrable_norm_pow' (p:=2)) n le_rfl t
  rw [square F (show Nice (operate (mix u (L.bias F)) q) from fun t =>
    (stable_mix (L.bias_stable F) u t).map (hq t)),square F hq,mul_sum]
  apply sum_le_sum
  intro t _
  refine (filter ht ha hr h hu t (hq t) (hs t)).trans ?_
  have hi (i : Fin n) (_ : i ∈ univ) : Integrable (fun x =>
      F.likelihood n t x * ⟪L.v i t,q t x⟫^2) (stdGaussian E) := by
    refine weighted F ?_ _ le_rfl t
    simpa only [Real.norm_eq_abs,sq_abs] using
      (show MemLp (fun x => ⟪L.v i t,q t x⟫) (↑(2:ℕ)) (stdGaussian E) from (hq t).const_inner _).integrable_norm_pow' (p:=2)
  have hd := h.1
  rw [← integral_finsetSum _ hi,← integral_const_mul,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (by positivity)
    (sum_nonneg fun i _ => mul_nonneg (present F _ le_rfl _ _).le (sq_nonneg _)))
    ((hy t (mem_univ _)).const_mul _) (ae_of_all _ ?_)
  intro x
  dsimp only
  rw [← mul_sum]
  have hx := present F n le_rfl t x
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht' t (q t x)) hx.le)
    (by positivity : 0 ≤ (R/a^2)*(2*d))).trans_eq (by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma hs_point (ht : L.Tight a R) (ha : 0 < a) (hr : 0 ≤ R)
    {u : ℕ → ℝ} (hu : Test u) (t : Tape n) (x : E) :
    ‖columns (mix u (L.bias F) t x)‖^2 ≤
      R/a^2 * ∑ i, (L.offset F i t x)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine (sum_le_sum fun i _ => L.axis F ha ht hr t x hu (basis V i)).trans ?_
  rw [← mul_sum,sum_comm,mul_sum _ _ (R/a^2),mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sum,(basis V).sum_sq_inner_left]
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (L.hv' i t))).trans_eq
    (by ring)

lemma hs (ht : L.Tight a R) (ha : 0 < a) (hr : 0 ≤ R)
    (h : L.Gentle Z d) :
    Checked (fun i => pack F (PowerMarginWeave.gauge (L.bias F) i)) (√(R/a^2 * (n*(2*d)))) := by
  intro u hu
  have hn (i : Fin n) : Nice (PowerMarginWeave.gauge (L.bias F) i) :=
    fun t => (L.bias_stable F i t).cols
  have he : mix u (PowerMarginWeave.gauge (L.bias F)) =
      fun t x => columns (mix u (L.bias F) t x) := by
    funext t x
    apply PiLp.ext
    intro k
    let ev := PiLp.projₗ (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin (finrank ℝ V) => V) k
    change ev _ = _
    simp only [mix,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]
    simp only [ev,PowerMarginWeave.gauge,columns,PiLp.projₗ_apply,WithLp.ofLp_toLp,
      _root_.sum_apply,_root_.smul_apply]
  apply le_sqrt_of_sq_le
  rw [← pack_mix F hn,square F (nice_mix hn u),he]
  have hh : ∑ t, R/a^2 * (n*(2*d)) * weight F n t = R/a^2 * (n*(2*d)) := by
    rw [← mul_sum,mass_one F n le_rfl,mul_one]
  refine le_trans ?_ hh.le
  apply sum_le_sum
  intro t _
  have hx i := mean h i t (PowerMarginSide.likely Z n t)
    (show Integrable (F.likelihood n t) (stdGaussian E) from (F.post n le_rfl t).int)
    (fun x => (present F n le_rfl t x).le)
  have hi := (integrable_finsetSum univ (fun i _ => (hx i).1)).const_mul (R/a^2)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (present F n le_rfl t x).le (sq_nonneg _)) hi (ae_of_all _ ?_)) ?_
  · intro x
    exact (mul_le_mul_of_nonneg_left (hs_point ht ha hr hu t x) (present F n le_rfl t x).le).trans_eq
      (by simp only [mul_sum]; exact sum_congr rfl fun i _ => by ring)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hx i).1)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ => (hx i).2)
    (by positivity : 0 ≤ R/a^2)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold weight
  ring

end LongTails.Proofs.PowerMarginLamp.Lamp
