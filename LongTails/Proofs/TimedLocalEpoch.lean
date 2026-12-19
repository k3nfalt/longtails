import LongTails.Proofs.TimedLocalStep

open MeasureTheory LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex (IID)

namespace LongTails.Proofs.TimedLocal

noncomputable section

variable {p : Params} {f : Point p → ℝ} {g : Point p → p.Ω → Point p} {r : Point p}
  {μ : Measure p.Ω} {q : ℝ} {K : ℕ}

def walk (p : Params) (g : Point p → p.Ω → Point p) (q : ℝ) (K t : ℕ)
    (z v c a : Point p) : ℕ → ℕ → Value p → (ℕ → p.Ω) → Value p
  | 0, _, s, _ => s
  | n+1, i, s, ξ => walk p g q K t z v c a n (i+1)
      (advance p g q K t i z v c a s (ξ 0)) (fun j => ξ (j+1))

lemma run_walk (t : ℕ) (z v c a : Point p) (n i : ℕ) (s : Value p) (ξ : ℕ → p.Ω) :
    runPairs g (plan p.D q K t z v c a n i s) ξ =
      finish t z (walk p g q K t z v c a n i s ξ) := by
  induction n generalizing i s ξ with
  | zero => rfl
  | succ n ih => simp only [plan, runPairs, walk, advance, ih]

lemma measurable_walk (h : Model p f g μ r) (q : ℝ) (K t n i : ℕ)
    {X : Type*} [MeasurableSpace X] {z v c a : X → Point p} {s : X → Value p}
    {ξ : X → ℕ → p.Ω} (hz : Measurable z) (hv : Measurable v) (hc : Measurable c)
    (ha : Measurable a) (hs : Measurable s) (hx : Measurable ξ) :
    Measurable (fun x => walk p g q K t (z x) (v x) (c x) (a x) n i (s x) (ξ x)) := by
  induction n generalizing i s ξ with
  | zero => exact hs
  | succ n ih =>
    simp only [walk]
    apply ih
    · have hg : ∀ y : X → Point p, Measurable y → Measurable (fun x => g (y x) (ξ x 0)) :=
        fun y hy => h.measurable.comp (hy.prodMk ((measurable_pi_apply 0).comp hx))
      have h1 := hg c hc
      have h2 := hg (fun x => point K t i (z x) (s x)) (by unfold point mix mean; fun_prop)
      have hy := OracleTemplate.measurable_clip (E := Point p) p.D
      have hu (b : X → Point p) (hb : Measurable b) :
          Measurable (fun x => move p.D q K t i (v x) (s x) (b x)) := by
        unfold move mean
        dsimp only
        fun_prop
      exact hu _ ((h2.sub h1).add ha)
    · fun_prop

lemma walk_energy [IsProbabilityMeasure μ] (h : Model p f g μ r) (hp : Tuning p K q)
    {P : Measure (ℕ → p.Ω)} [IsProbabilityMeasure P]
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ P) (t : ℕ) (z v c b d : Point p)
    (hc : p.S^2 * ‖mix t z v - c‖^2 ≤ tolerance p ^ 2)
    (n i : ℕ) (hi : i+n = K) (s : Value p) :
    let F := fun ξ => credit p q K t K f r z v
      (walk p g q K t z v c (gradient f c + b + d) n i s ξ)
    Integrable F P ∧ (∫ ξ, F ξ ∂P) ≤ credit p q K t i f r z v s +
      (1-mass K i) * allowance p q t f r z v b d := by
  induction n generalizing i s with
  | zero =>
    simp only [Nat.add_zero] at hi
    subst i
    simp [walk, mass_full hp.steps]
  | succ n ih =>
    intro F
    have hm : Measurable F := by
      have hf := loss_meas h
      have hw := measurable_walk h q K t (n+1) i (z := fun _ => z) (v := fun _ => v)
        (c := fun _ => c) (a := fun _ => gradient f c + b + d) (s := fun _ => s)
        measurable_const measurable_const measurable_const measurable_const
        measurable_const (measurable_id (α := ℕ → p.Ω))
      unfold F credit mix
      fun_prop
    let C := (1-mass K (i+1))*allowance p q t f r z v b d
    have hh := mean_step h hp t (show i < K by omega) z v c b d hc s
    have hb := stream_bound hd hm (fun _ => credit_pos h hp t K le_rfl z v _)
      (hh.1.add (integrable_const C))
      (fun ω => ih (i+1) (by omega) (advance p g q K t i z v c (gradient f c + b + d) s ω))
    refine ⟨hb.1, hb.2.trans ?_⟩
    erw [integral_add hh.1 (integrable_const C), integral_const, probReal_univ, one_smul]
    unfold C
    rw [mass_next]
    linarith only [hh.2]

def outer (p : Params) (q : ℝ) (t : ℕ) (f : Point p → ℝ) (r : Point p) (s : Value p) :=
  anchor q t * (f s.1 - f r) + ‖s.2 - r‖^2

lemma outer_pos (h : Model p f g μ r) (hq : 0 < q) (t : ℕ) (s : Value p) :
    0 ≤ outer p q t f r s := by
  have := gap_pos h s.1
  unfold outer anchor height
  positivity

lemma finish_le (h : Model p f g μ r) (hp : Tuning p K q) (t : ℕ) (z v : Point p) (s : Value p) :
    outer p q (t+1) f r (finish t z s) ≤ credit p q K t K f r z v s / 2 := by
  have hh := combine_norm (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) s.1 s.2 r
  simp only [one_add_one_eq_two, one_smul, one_mul] at hh
  have hd := mul_nonneg (reserve_nn hp.steps le_rfl) (sq_nonneg ‖s.2-v‖)
  unfold outer credit scale anchor height finish
  rw [mass_full hp.steps]
  dsimp only
  push_cast
  linarith only [hh,hd,mul_nonneg hp.pos.le (gap_pos h (mix t z s.2))]

lemma inner_bound [IsProbabilityMeasure μ] (h : Model p f g μ r) (hp : Tuning p K q)
    {P : Measure (ℕ → p.Ω)} [IsProbabilityMeasure P]
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ P) (t : ℕ) (z v c b d : Point p)
    (hc : p.S^2 * ‖mix t z v - c‖^2 ≤ tolerance p ^ 2) :
    let F := fun ξ => outer p q (t+1) f r
      (runPairs g (plan p.D q K t z v c (gradient f c + b + d) K 0 (v,v)) ξ)
    Integrable F P ∧ (∫ ξ, F ξ ∂P) ≤ (‖v-r‖^2 + allowance p q t f r z v b d)/2 := by
  simp -zeta only [run_walk]
  intro F
  have hm : Measurable F := by
    have hf := loss_meas h
    have hw := measurable_walk h q K t K 0 (z := fun _ => z) (v := fun _ => v)
      (c := fun _ => c) (a := fun _ => gradient f c + b + d) (s := fun _ => (v,v))
      measurable_const measurable_const measurable_const measurable_const
      measurable_const (measurable_id (α := ℕ → p.Ω))
    unfold F outer finish mix
    fun_prop
  have hw := walk_energy h hp hd t z v c b d hc K 0 (by simp) (v,v)
  have hl (ξ : ℕ → p.Ω) := finish_le h hp t z v
    (walk p g q K t z v c (gradient f c + b + d) K 0 (v,v) ξ)
  have hi := (hw.1.div_const 2).mono_nonneg hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => outer_pos h hp.pos _ _)
    (Filter.Eventually.of_forall hl)
  refine ⟨hi, (integral_mono hi (hw.1.div_const 2) hl).trans ?_⟩
  erw [integral_div]
  have hh := hw.2
  simp only [credit, mass, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, mul_zero, zero_mul, zero_add, add_zero, sub_zero, one_mul] at hh
  exact div_le_div_of_nonneg_right hh (by norm_num)

end

end LongTails.Proofs.TimedLocal
