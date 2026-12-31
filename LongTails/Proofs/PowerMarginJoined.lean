import LongTails.Proofs.PowerMarginHalo

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginLamp.Lamp

open PowerMarginAxle PowerMarginTriangle PowerMarginWalk PowerMarginShine PowerMarginRail PowerMarginQuartic PowerMarginBlocks PowerMarginWeave PowerMarginSpin PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E}
  {S : Shelf F V} {Z : Auxiliary S} {L : Lamp n E V}
  {a d R : ℝ}

omit [BorelSpace E] in
lemma current {s : ℝ} (h : ∀ (i : Fin n) t v, v ∈ S.space t i →
    Flow (Z.shift s v) (L.b i t) (fun _ => 0)) :
    Current Z s L.wave := by
  refine ⟨L.wave_stable,?_,?_⟩
  · intro i t u he
    have hh := he.mono (Nat.le_succ i.val)
    unfold wave
    rw [he i (by omega),L.hb _ _ _ hh,L.hv _ _ _ hh]
  intro i t v hv
  have hf := ((Flow.const (Z.shift s v) (polarity (t i)/2)).mul (h i t v hv)).smul
    (Flow.const _ (beam (L.v i t)).toContinuousLinearMap)
  have he (x : E) : polarity (t i)*L.b i t x/2 = polarity (t i)/2*L.b i t x := by ring
  unfold wave
  simp_rw [he]
  exact hf.eq fun _ => by simp

lemma energy (ht : L.Tight a R) (ha : 0 < a) (hr : 0 ≤ R) (h : L.Gentle Z d)
    {C : ℝ} (hc : ∀ (i : Fin n) t,
      (∫ x, F.likelihood i t x * (L.b i t x)^2 ∂stdGaussian E) ≤ C * weight F i t) :
    Checked (fun i => pack F (PowerMarginWeave.gauge L.wave i))
      (√(n*C) + √(R/a^2 * (n*(2*d)))) := by
  have he (i : Fin n) : PowerMarginWeave.gauge L.wave i =
      L.cord F i + PowerMarginWeave.gauge (L.bias F) i := by
    funext t x
    apply PiLp.ext
    intro j
    rw [L.affine F]
    rfl
  have hh (i : Fin n) : pack F (PowerMarginWeave.gauge L.wave i) =
      pack F (L.cord F i) + pack F (PowerMarginWeave.gauge (L.bias F) i) := by
    rw [he]
    exact plus F (L.decent F i) (fun t => (L.bias_stable F i t).cols)
  simp_rw [hh]
  exact (L.beacon F hc).add (hs ht ha hr h)

variable {l : ℕ} {Q W H K : ℝ}

noncomputable def margin (n : ℕ) (Q R W H K : ℝ) :=
  √((K+64*R)^2*Q^2 + (n:ℝ)^2/W*H + (n:ℝ)^2*W/exp K*(2*(1+n)))

lemma front (hr : 0 ≤ R) (hf : L.Frame R) (hk : 0 ≤ K) (hw : 0 < W)
    {q : Tape n → E → V} (hq : Nice q) (hi : Light F q H) (hQ : ‖pack F q‖ ≤ Q)
    {u : ℕ → ℝ} (hu : Test u) :
    ‖pack F (operate (mix u (L.center F)) q)‖ ≤ margin n Q R W H K := by
  apply le_sqrt_of_sq_le
  exact (L.apply_center F hw hk hr hf hu hq hi).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hQ 2) (sq_nonneg _)) le_rfl) le_rfl)

lemma rear (ht : L.Tight a R) (ha : 0 < a) (hr : 0 ≤ R) (h : L.Gentle Z d)
    (hf : L.Frame R) (hk : 0 ≤ K) (hw : 0 < W) {q : Tape n → E → V}
    (hq : Nice q) (hi : Light F q H) (hQ : ‖pack F q‖ ≤ Q)
    (hp : ∀ t, PowerMarginSide.Constant Z (q t)) {u : ℕ → ℝ} (hu : Test u) :
    ‖pack F (operate (mix u L.wave) q)‖ ≤
      margin n Q R W H K + √(2*d*R^2/a^4) * Q := by
  have he : operate (mix u L.wave) q =
      operate (mix u (L.center F)) q + operate (mix u (L.bias F)) q := by
    funext t x
    rw [L.affine F]
    simp only [operate,mix,Pi.add_apply,smul_add,sum_add_distrib,_root_.add_apply]
  rw [he,plus F (show Nice (operate (mix u (L.center F)) q) from
    fun t => (stable_mix (L.center_stable F) u t).map (hq t))
    (show Nice (operate (mix u (L.bias F)) q) from
    fun t => (stable_mix (L.bias_stable F) u t).map (hq t))]
  refine (norm_add_le _ _).trans (add_le_add (front hr hf hk hw hq hi hQ hu) ?_)
  have hd := h.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ (sqrt_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact lean ht ha hr h hu hq hp

variable {D : Fin n → Tape n → V →ₗ[ℝ] V}

lemma sum_back (hl : n ≤ 2^l) (ht : L.Tight a R) (ha : 0 < a) (hr : 0 ≤ R)
    (h : L.Gentle Z d) (hf : L.Frame R) (hk : 0 ≤ K) (hw : 0 < W)
    (hi : ∀ u, Test u → Light F (mix u (err S D)) H)
    (hQ : Checked (fun i => pack F (err S D i)) Q) :
    Checked (fun j => pack F (back S (stack L.wave D) j))
      ((l+1)*(margin n Q R W H K + √(2*d*R^2/a^4) * Q)) := by
  refine route F hl L.wave_stable (err_good S D) ?_
  intro u v hu hv
  apply rear ht ha hr h hf hk hw (nice_mix (err_good S D) v) (hi _ hv) _ (PowerMarginSide.silent Z D v) hu
  rw [pack_mix F (err_good S D)]
  exact hQ _ hv

lemma sum_out (hl : n ≤ 2^l) (hd : Ready S D) (hr : 0 ≤ R) (hf : L.Frame R)
    (hk : 0 ≤ K) (hw : 0 < W) (hi : ∀ u, Test u → Light F (mix u (out Z (mat D))) H)
    (hQ : Checked (fun i => pack F (out Z (mat D) i)) Q) :
    Checked (fun j => pack F (out Z (stack (L.center F) D) j))
      ((l+1)*margin n Q R W H K) := by
  have hn := (hd.plain Z 0).good
  refine route F hl (L.center_stable F) hn ?_
  intro u v hu hv
  refine front hr hf hk hw (nice_mix hn v) (hi _ hv) ?_ hu
  rw [pack_mix F hn]
  exact hQ _ hv

end LongTails.Proofs.PowerMarginLamp.Lamp
