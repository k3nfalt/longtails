import LongTails.Proofs.LocalAccelerationEpoch

open MeasureTheory LongTails.Algorithms.LocalAcceleration
open LongTails.Setups.IntermittentPairedGradients
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex (IID)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.LocalAcceleration

noncomputable section

variable {p : Params} {f : p.E → ℝ} {g : p.E → p.Ω → p.E} {r : p.E}
  {μ : Measure p.Ω} {q : ℝ}

def credit (p : Params) (q : ℝ) (t : ℕ) (f : p.E → ℝ) (r : p.E) (s : p.E × p.E) :=
  if t = 0 then ‖s.2 - r‖^2 else outer (p := p) q t f r s

def price (p : Params) (q : ℝ) (R : ℕ) :=
  256 * q^2 * (R : ℝ)^2 * p.σ^2 / (p.m * (p.K : ℝ))

def charge (p : Params) (q : ℝ) (t R : ℕ) :=
  price p q R + startCost p q t / 2

lemma credit_pos (h : Model p f g μ r) (hq : 0 < q) (t : ℕ) (s : p.E × p.E) :
    0 ≤ credit p q t f r s := by
  unfold credit
  split
  · exact sq_nonneg _
  · exact outer_pos h hq t s

structure Schedule (p : Params) (q : ℝ) (R : ℕ) : Prop extends Tuning p q where
  rounds : 0 < R
  batch : 256 * q * R * p.V ≤ p.m * (p.K : ℝ)

lemma absorb {R t : ℕ} (hp : Schedule p q R) (ht : t < R)
    (x : ℝ) (hx : 0 ≤ x) :
    anchor q t * x + speed q t ^ 2 / 2 *
      ((4*p.V*x + 2*p.σ^2) / (p.m * (p.K : ℝ))) ≤
        q * ((t : ℝ)+3)^2 * x + price p q R := by
  have hq := hp.pos
  have hv := hp.variation
  have hm := hp.workers
  have hk := hp.steps
  have ht' : (t : ℝ) + 1 ≤ R := by exact_mod_cast ht
  have hs : (height t)^2 ≤ 16 * (R : ℝ)^2 := by
    have hh : height t ≤ 4 * (R : ℝ) := by unfold height; linarith
    nlinarith only [sq_le_sq₀ (show 0 ≤ height t by unfold height; positivity)
      (show 0 ≤ 4 * (R : ℝ) by positivity) |>.mpr hh]
  have hu : 32*q*height t*p.V ≤ p.m * (p.K : ℝ) := by
    apply le_trans _ hp.batch
    unfold height
    linarith only [mul_le_mul_of_nonneg_right
      (show (t : ℝ)+4 ≤ 8 * (R : ℝ) by linarith) (show 0 ≤ q*p.V by positivity)]
  have ha := mul_le_mul_of_nonneg_right hu (show 0 ≤ q*height t*x by unfold height; positivity)
  have hb := mul_le_mul_of_nonneg_right hs (show 0 ≤ 16*q^2*p.σ^2 by positivity)
  have hc := mul_nonneg (show 0 ≤ (t : ℝ)+5 by positivity)
    (show 0 ≤ q*x*p.m*p.K by positivity)
  unfold price speed anchor
  field_simp
  apply le_of_mul_le_mul_left _ hq
  unfold height at ha hb ⊢
  linarith only [ha, hb, hc]

def afterBatch (p : Params) (q : ℝ) (t : ℕ) (f : p.E → ℝ) (r z v a : p.E) :=
  (‖v-r‖^2 + allowance p q t f r z v (bias p f t z a))/2

lemma batch_bound [IsProbabilityMeasure μ] (h : Model p f g μ r)
    {R t : ℕ} (hp : Schedule p q R) (ht : t < R)
    {P : Measure (ℕ → p.Ω)} [IsProbabilityMeasure P]
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ P) (z v : p.E) :
    let F := fun ξ => afterBatch p q t f r z v (snapshot p g z ξ)
    Integrable F P ∧ (∫ ξ, F ξ ∂P) ≤ credit p q t f r (z,v) + charge p q t R := by
  intro F
  let b := fun ξ => bias p f t z (snapshot p g z ξ)
  let C := ‖v-r‖^2 + anchor q t*(f z-f r) + startCost p q t / 2
  obtain ⟨hi, hz, hi', hs⟩ := snapshot_moments h hp.toValid hd t z
  have hi'' := hi'.const_mul (speed q t ^ 2 / 2)
  have hl := hi.const_inner (𝕜 := ℝ) ((-speed q t) • (v-r))
  have he : F = fun ξ => C + (speed q t ^ 2 / 2) * ‖b ξ‖^2 +
      ⟪(-speed q t) • (v-r), b ξ⟫ := by
    funext ξ
    unfold F afterBatch allowance C b
    rw [real_inner_smul_left, real_inner_comm (bias _ _ _ _ _) _]
    ring
  rw [he]
  refine ⟨((integrable_const C).add hi'').add hl, ?_⟩
  erw [integral_add ((integrable_const C).add hi'') hl, integral_add (integrable_const C) hi'',
    integral_const_mul, integral_inner hi, hz, inner_zero_right, add_zero, integral_const,
    probReal_univ, one_smul]
  apply le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ speed q t ^ 2 / 2 by positivity)) C)
  unfold C charge credit
  split
  · rename_i ht0
    subst t
    simp only [anchor, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hu : 0 ≤ price p q R := by unfold price; positivity
    linarith
  · dsimp only [outer]
    linarith only [absorb hp ht _ (gap_pos h z)]

def rounds (p : Params) (g : p.E → p.Ω → p.E) (q : ℝ) :
    ℕ → ℕ → p.E × p.E → (ℕ → ℕ → p.Ω) → p.E × p.E
  | 0, _, s, _ => s
  | n+1, t, s, ξ => rounds p g q n (t+1)
      (epoch p g q t s.1 s.2 (snapshot p g s.1 (ξ 0)) (ξ 1)) (fun i => ξ (i+2))

lemma rounds_measurable (h : Model p f g μ r) (q : ℝ) (n t : ℕ)
    {X : Type*} [MeasurableSpace X] {s : X → p.E × p.E} {ξ : X → ℕ → ℕ → p.Ω}
    (hs : Measurable s) (hx : Measurable ξ) :
    Measurable (fun x => rounds p g q n t (s x) (ξ x)) := by
  induction n generalizing t s ξ with
  | zero => exact hs
  | succ n ih =>
    simp only [rounds]
    apply ih
    · have hb : Measurable (fun x => snapshot p g (s x).1 (ξ x 0)) := by
        unfold snapshot answer
        dsimp only
        apply Measurable.const_smul
        apply Finset.measurable_fun_sum
        intro i _
        exact h.measurable.comp (hs.fst.prodMk (by fun_prop))
      have hw := measurable_walk h q t p.K 0 hs.fst hs.snd hb
        (hs.fst.prodMk (hs.snd.prodMk hs.snd)) ((measurable_pi_apply 1).comp hx)
      unfold epoch finish
      fun_prop
    · fun_prop

lemma rounds_bound [IsProbabilityMeasure μ] (h : Model p f g μ r)
    {R : ℕ} (hp : Schedule p q R)
    {ν : Measure (ℕ → p.Ω)} [IsProbabilityMeasure ν]
    {P : Measure (ℕ → ℕ → p.Ω)} [IsProbabilityMeasure P]
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν)
    (ho : IID (fun i (ξ : ℕ → ℕ → p.Ω) => ξ i) ν P)
    (n t : ℕ) (ht : t+n = R) (s : p.E × p.E) :
    let F := fun ξ => credit p q R f r (rounds p g q n t s ξ)
    Integrable F P ∧ (∫ ξ, F ξ ∂P) ≤
      credit p q t f r s + n * price p q R + startCost p q t / 2 := by
  induction n generalizing t s with
  | zero =>
    simp only [Nat.add_zero] at ht
    subst t
    simp [rounds, startCost, hp.rounds.ne']
  | succ n ih =>
    intro F
    have ht' : t < R := by omega
    have hm : Measurable F := by
      have hf : Measurable f := (continuous_iff_continuousAt.mpr
        (fun y => (h.grad y).continuousAt)).measurable
      have hr := rounds_measurable h q (n+1) t (s := fun _ => s) measurable_const
        (measurable_id (α := ℕ → ℕ → p.Ω))
      unfold F credit outer
      simp only [hp.rounds.ne', ↓reduceIte]
      fun_prop
    let C := (n : ℝ) * price p q R
    have hn (ξ) : 0 ≤ F ξ := credit_pos h hp.pos _ _
    have hs (ξ : ℕ → p.Ω) :
        Integrable (fun η => F (Stream'.cons ξ η)) P ∧
        (∫ η, F (Stream'.cons ξ η) ∂P) ≤
          afterBatch p q t f r s.1 s.2 (snapshot p g s.1 ξ) + C := by
      have hm' : Measurable (fun η : ℕ → ℕ → p.Ω => F (Stream'.cons ξ η)) := by
        apply hm.comp
        refine Measurable.of_eval ?_
        rintro (_|i)
        · exact measurable_const
        · exact measurable_pi_apply i
      have he := epoch_bound h hp.toTuning hd t s.1 s.2 (snapshot p g s.1 ξ)
      have hb := stream_bound ho hm' (fun _ => hn _) (he.1.add (integrable_const C))
        (fun ω => by
          have hh := ih (t+1) (by omega)
            (epoch p g q t s.1 s.2 (snapshot p g s.1 ξ) ω)
          have ht0 : credit p q (t+1) f r = outer (p := p) q (t+1) f r := by
            funext y; simp [credit]
          rw [ht0, show startCost p q (t+1) = 0 by simp [startCost], zero_div, add_zero] at hh
          exact hh)
      refine ⟨hb.1, hb.2.trans ?_⟩
      erw [integral_add he.1 (integrable_const C), integral_const, probReal_univ, one_smul]
      exact add_le_add_left he.2 _
    have hB := batch_bound h hp ht' hd s.1 s.2
    have hu := stream_bound ho hm hn (hB.1.add (integrable_const C)) hs
    refine ⟨hu.1, hu.2.trans ?_⟩
    erw [integral_add hB.1 (integrable_const C), integral_const, probReal_univ, one_smul]
    apply (add_le_add_left hB.2 C).trans
    unfold charge C
    push_cast
    rw [Prod.mk.eta]
    exact le_of_eq (by ring)

end

end LongTails.Proofs.LocalAcceleration
