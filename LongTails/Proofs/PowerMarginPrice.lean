import LongTails.Proofs.PowerMarginAggregate

namespace LongTails.Proofs.PowerMarginPrice

open MeasureTheory OracleTemplate Finset Real
open scoped RealInnerProductSpace unitInterval
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open PowerMarginFacets PowerMarginRectangle PowerMarginLabels PowerMarginPayout
open PowerMarginLink PowerMarginExecution DuelingTestingExecution PowerMarginWitness PowerMarginAggregate

variable {k d : ℕ} [NeZero k] {p : Params} {a : ℝ}

lemma exchange (ha : 0 < a) (x : Profile k d) (z y : Ball d) :
    reward x z - reward x y = (d*√k*k/(16*a))*(facet a x y.val - facet a x z.val) := by
  unfold reward facet
  field_simp
  ring

lemma average (hd : 0 < d) (hc : 1024*k ≤ (d:ℝ))
    {ε : ℝ} (ha : 0 < a) (hε : 32*ε*√k ≤ a) :
    Fintype.card (Profile k d)*(d*(k:ℝ)/256) ≤
    ∑ x : Profile k d, (reward x (aim x) - d*√k*k/(16*a)*ε) := by
  have hk := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos k)
  have he : d*√k*k/(16*a)*ε ≤ d*(k:ℝ)/512 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hε (mul_nonneg (Nat.cast_nonneg d) hk.le)]
  have hh := gain hd hc
  rw [div_le_iff₀ (by positivity)] at hh
  have hs : (√k/32)^2 = (k:ℝ)/1024 := by rw [div_pow,sq_sqrt hk.le]; norm_num
  simp only [reward,hs,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  have hN := Nat.cast_nonneg (α := ℝ) (Fintype.card (Profile k d))
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg d) hk.le),
    mul_le_mul_of_nonneg_left he hN,mul_nonneg hN (mul_nonneg (Nat.cast_nonneg d) hk.le)]

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma failure (hp : parameterRange p) (hψ : Transfer p (power p)) (hβ : p.β ≤ 1)
    (ha : 0 < a) (hρ : 2*a ≤ p.ρ) (hg : a ≤ p.G) (hk : k ≤ p.d)
    (hc : 1024*k ≤ (p.d:ℝ)) (hε : 32*p.ε*√k ≤ a)
    {M : ℕ} (hM : 0 < M) {η t : ℝ} (hη : 0 ≤ η) (ht : 0 < t)
    (hcost : 8*log (↑(((2*M+1)*k)^2:ℕ):ℝ) - 4*log t ≤ p.d*η^2)
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) {N : ℕ}
    (hn : N*fee p k M a (8*(p.d:ℝ)^3) η t ≤ p.d*(k:ℝ)/512) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => N) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  classical
  let P := (A.law : Measure A.Seed).prod (uniforms : Measure (ℕ → I))
  let out (x : Profile k p.d) (s : A.Seed × (ℕ → I)) :=
    execute (oracle (chance hψ (facet a x))) A (fun _ => N) s.1 s.2
  have hd := NeZero.pos p.d
  by_contra! hall
  have all (x : Profile k p.d) : spec.successful p (facet a x) (out x) ⟨P,inferInstance⟩ :=
    hall _ _ (admissible hψ (convex ha.le x) (lipschitz hd ha.le hg x))
  let F := fun (x : Profile k p.d) s => reward x (out x s)
  let g := p.d*√k*k/(16*a)
  have hm (x : Profile k p.d) : Measurable (F x) := by
    have hm₀ : Measurable (fun z : Ball p.d => facet a x z.val) :=
      (lipschitz hd ha.le hg x).continuousOn.domRestrict.measurable
    have hh : F x = fun s => reward x (aim x) - g *
        (facet a x (out x s).val - facet a x (aim x).val) := by
      funext s
      unfold F g
      linarith only [exchange ha x (aim x) (out x s)]
    rw [hh]
    exact measurable_const.sub (measurable_const.mul ((hm₀.comp (all x).1).sub measurable_const))
  have hi (x : Profile k p.d) : Integrable (F x) P :=
    Integrable.of_bound (hm x).aestronglyMeasurable (4*(p.d:ℝ)^3)
      (Filter.Eventually.of_forall fun s => reward_abs hd hk x (out x s))
  have hl (x : Profile k p.d) :
      reward x (aim x) - g*p.ε ≤ ∫ s, F x s ∂P := by
    obtain ⟨u,hu,hiu,hpr⟩ := (all x).2
    let gap := fun s => facet a x (out x s).val - facet a x u.val
    change Integrable gap P at hiu
    change (∫ s, gap s ∂P) ≤ p.ε at hpr
    have h (s) : reward x (aim x) - g*gap s ≤ F x s := by
      have hu' : facet a x u.val ≤ facet a x (aim x).val := hu (aim x).property
      unfold gap F g
      linarith only [exchange ha x (aim x) (out x s),
        mul_le_mul_of_nonneg_left hu' (show 0 ≤ p.d*√k*k/(16*a) by positivity)]
    have h' := integral_mono ((integrable_const _).sub (hiu.const_mul g)) (hi x) h
    change (∫ s, reward x (aim x) - g*gap s ∂P) ≤ _ at h'
    rw [integral_sub (integrable_const _) (hiu.const_mul g),integral_const_mul,
      integral_const,probReal_univ,one_smul] at h'
    exact le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hpr (by unfold g; positivity))) h'
  let T := fun s => ∑ x, F x s
  have hit : Integrable T P := integrable_finsetSum _ fun x _ => hi x
  have hlow := (average hd hc ha hε).trans (sum_le_sum fun x _ => hl x)
  rw [← integral_finsetSum _ (fun x _ => hi x)] at hlow
  let U := Fintype.card (Profile k p.d)*(p.d*(k:ℝ)/512)
  have hu (s : A.Seed) : (∫ ξ : ℕ → I, T (s,ξ) ∂(uniforms : Measure _)) ≤ U := by
    have his (x : Profile k p.d) :
        Integrable (fun ξ => F x (s,ξ)) (uniforms : Measure (ℕ → I)) :=
      Integrable.of_bound ((hm x).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (4*(p.d:ℝ)^3) (Filter.Eventually.of_forall fun ξ => reward_abs hd hk x (out x (s,ξ)))
    unfold T
    rw [integral_finsetSum _ (fun x _ => his x)]
    apply le_trans _ ((earnings hp hψ hβ ha hρ hk hM hη ht hcost A (A.initial s) N).trans
      (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)))
    exact sum_le_sum fun x _ => (payment A (chance hψ (facet a x)) (reward x)
      (reward_abs hd hk x) N s).le
  have hh := integral_mono hit.integral_prod_left (integrable_const U) hu
  rw [← integral_prod _ hit,integral_const,probReal_univ,one_smul] at hh
  have hk' := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos k)
  exact (not_lt.mpr (hlow.trans hh)) (mul_lt_mul_of_pos_left
    (by have : 0 < (p.d:ℝ)*k := by positivity
        linarith) (Nat.cast_pos.mpr Fintype.card_pos))

end LongTails.Proofs.PowerMarginPrice
