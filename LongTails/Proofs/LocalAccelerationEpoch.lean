import LongTails.Proofs.LocalAccelerationStep

open MeasureTheory LongTails.Algorithms.LocalAcceleration
open LongTails.Setups.IntermittentPairedGradients
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex (IID)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.LocalAcceleration

noncomputable section

variable {p : Params} {f : p.E → ℝ} {g : p.E → p.Ω → p.E} {r : p.E}
  {μ : Measure p.Ω} {q : ℝ}

def walk (p : Params) (g : p.E → p.Ω → p.E) (q : ℝ) (t : ℕ)
    (z v a : p.E) : ℕ → ℕ → p.E × p.E × p.E → (ℕ → p.Ω) → p.E × p.E × p.E
  | 0, _, s, _ => s
  | n+1, i, s, ξ => walk p g q t z v a n (i+1)
      (advance p g q t i z v a s (ξ 0)) (fun j => ξ (j+1))

lemma measurable_walk (h : Model p f g μ r) (q : ℝ) (t n i : ℕ)
    {X : Type*} [MeasurableSpace X] {z v a : X → p.E} {s : X → p.E × p.E × p.E}
    {ξ : X → ℕ → p.Ω} (hz : Measurable z) (hv : Measurable v) (ha : Measurable a)
    (hs : Measurable s) (hx : Measurable ξ) :
    Measurable (fun x => walk p g q t (z x) (v x) (a x) n i (s x) (ξ x)) := by
  induction n generalizing i s ξ with
  | zero => exact hs
  | succ n ih =>
    simp only [walk]
    apply ih
    · have hg : ∀ y : X → p.E, Measurable y → Measurable (fun x => g (y x) (ξ x 0)) :=
        fun y hy => h.measurable.comp (hy.prodMk ((measurable_pi_apply 0).comp hx))
      have h1 := hg z hz
      have h2 := hg (fun x => point q p.K t i (z x) (s x))
        (by unfold point mix; fun_prop)
      have he : Measurable (fun x => estimate t (a x) (g (point q p.K t i (z x) (s x)) (ξ x 0))
          (g (z x) (ξ x 0))) := by
        unfold estimate
        split
        · exact h2
        · exact (h2.sub h1).add ha
      have hu (b : X → p.E) (hb : Measurable b) :
          Measurable (fun x => step q p.K t i (z x) (v x) (s x) (b x)) := by
        unfold step mix
        fun_prop
      exact hu _ he
    · fun_prop

lemma walk_energy [IsProbabilityMeasure μ] (h : Model p f g μ r) (hp : Tuning p q)
    {P : Measure (ℕ → p.Ω)} [IsProbabilityMeasure P]
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ P) (t : ℕ) (z v a : p.E)
    (n i : ℕ) (hi : i+n = p.K) (s : p.E × p.E × p.E) :
    let F := fun ξ => energy q p.K t p.K f r (walk p g q t z v a n i s ξ)
    Integrable F P ∧ (∫ ξ, F ξ ∂P) ≤ energy q p.K t i f r s +
      (1-mass p.K i) * allowance p q t f r z v (bias p f t z a) := by
  induction n generalizing i s with
  | zero =>
    simp only [Nat.add_zero] at hi
    subst i
    simp [walk, mass_full hp.steps]
  | succ n ih =>
    intro F
    have hm : Measurable F := by
      have hf : Measurable f := (continuous_iff_continuousAt.mpr
        (fun y => (h.grad y).continuousAt)).measurable
      have hw := measurable_walk h q t (n+1) i (z := fun _ => z) (v := fun _ => v)
        (a := fun _ => a) (s := fun _ => s) measurable_const measurable_const measurable_const
        measurable_const (measurable_id (α := ℕ → p.Ω))
      unfold F energy
      fun_prop
    let D := allowance p q t f r z v (bias p f t z a)
    let C := (1-mass p.K (i+1))*D
    have hh := mean_step h hp t (show i < p.K by omega) z v a s
    have hb := stream_bound hd hm (fun _ => energy_pos h hp.pos _ _ _)
      (hh.1.add (integrable_const C))
      (fun ω => ih (i+1) (by omega) (advance p g q t i z v a s ω))
    refine ⟨hb.1, hb.2.trans ?_⟩
    erw [integral_add hh.1 (integrable_const C), integral_const, probReal_univ, one_smul]
    unfold C D
    rw [mass_next]
    linarith only [hh.2]

def outer (q : ℝ) (t : ℕ) (f : p.E → ℝ) (r : p.E) (s : p.E × p.E) :=
  q * ((t : ℝ)+3)^2 * (f s.1 - f r) + ‖s.2 - r‖^2

lemma outer_pos (h : Model p f g μ r) (hq : 0 < q) (t : ℕ) (s : p.E × p.E) :
    0 ≤ outer (p := p) q t f r s := by
  have := gap_pos h s.1
  unfold outer
  positivity

lemma finish_le (hp : Tuning p q) (t : ℕ) (s : p.E × p.E × p.E) :
    outer (p := p) q (t+1) f r (finish s) ≤ energy q p.K t p.K f r s / 2 := by
  have hh := combine_norm (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) s.2.1 s.2.2 r
  simp only [one_add_one_eq_two, one_smul, one_mul] at hh
  unfold outer energy scale height finish
  rw [mass_full hp.steps]
  dsimp only
  push_cast
  linarith only [hh]

def epoch (p : Params) (g : p.E → p.Ω → p.E) (q : ℝ) (t : ℕ)
    (z v a : p.E) (ξ : ℕ → p.Ω) :=
  finish (walk p g q t z v a p.K 0 (z,v,v) ξ)

lemma epoch_bound [IsProbabilityMeasure μ] (h : Model p f g μ r) (hp : Tuning p q)
    {P : Measure (ℕ → p.Ω)} [IsProbabilityMeasure P]
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ P) (t : ℕ) (z v a : p.E) :
    let F := fun ξ => outer (p := p) q (t+1) f r (epoch p g q t z v a ξ)
    Integrable F P ∧ (∫ ξ, F ξ ∂P) ≤
      (‖v-r‖^2 + allowance p q t f r z v (bias p f t z a))/2 := by
  intro F
  have hm : Measurable F := by
    have hf : Measurable f := (continuous_iff_continuousAt.mpr
      (fun y => (h.grad y).continuousAt)).measurable
    have hw := measurable_walk h q t p.K 0 (z := fun _ => z) (v := fun _ => v)
      (a := fun _ => a) (s := fun _ => (z,v,v)) measurable_const measurable_const measurable_const
      measurable_const (measurable_id (α := ℕ → p.Ω))
    unfold F outer epoch finish
    fun_prop
  have hw := walk_energy h hp hd t z v a p.K 0 (by simp) (z,v,v)
  have hl (ξ : ℕ → p.Ω) := finish_le (f := f) (r := r) hp t
    (walk p g q t z v a p.K 0 (z,v,v) ξ)
  have hi := (hw.1.div_const 2).mono_nonneg hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => outer_pos h hp.pos _ _)
    (Filter.Eventually.of_forall hl)
  refine ⟨hi, (integral_mono hi (hw.1.div_const 2) hl).trans ?_⟩
  erw [integral_div]
  have hh := hw.2
  simp only [energy, mass, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, mul_zero, zero_mul, zero_add, add_zero, sub_zero, one_mul] at hh
  exact div_le_div_of_nonneg_right hh (by norm_num)

end

end LongTails.Proofs.LocalAcceleration
