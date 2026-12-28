import LongTails.Proofs.MarkovOmissionExecution

open OracleTemplate MeasureTheory
open scoped Classical

namespace LongTails.Proofs.MarkovOmission

open AbcHardOracle AbcHardFunction
open LongTails.Setups.MarkovSmoothNonconvex (Params spec)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

variable {n M D s H N : ℕ} [NeZero M] [NeZero H]
  {p : Params} {S : Scale} {r : unitInterval} {δ : ℝ}

lemma failure (B : Layout p.d (n+1) M D) (c : Fin D)
    (A : Algorithm (Space p.d) (Space p.d) (Space p.d))
    (h : Design p n M D s H N S r δ) :
    ∃ w, ¬spec.successful p (loss B w S p.x0)
      (fun z : A.Seed × (ℕ → Draw M s H) =>
        execute (provider B w S p.x0 c s H r) A (fun _ => N) z.1 z.2)
      ⟨(A.law : Measure A.Seed).prod (stream (Fin s → Fin M) H r : Measure (ℕ → Draw M s H)),
        inferInstance⟩ := by
  by_contra! hc
  let W := Word (n+1) M D
  let T := ℕ → Draw M s H
  let μ : Measure T := stream (Fin s → Fin M) H r
  have : IsProbabilityMeasure μ := (stream (Fin s → Fin M) H r).prop
  let P := (A.law : Measure A.Seed).prod μ
  let L := fun (w : W) (z : A.Seed × T) => ‖gradient (loss B w S p.x0)
    (execute (provider B w S p.x0 c s H r) A (fun _ => N) z.1 z.2)‖
  have hi (w : W) : Integrable (L w) P := (hc w).2.1
  have hle (w : W) : ∫ z, L w z ∂P ≤ p.ε := (hc w).2.2
  let G := {ω : T | charge n N ω < n}
  let g : A.Seed × T → ℝ := Set.indicator (Prod.snd ⁻¹' G) 1
  have hpt (z : A.Seed × T) :
      3*p.ε * (7/8) * Fintype.card W * g z ≤ ∑ w, L w z := by
    by_cases hz : charge n N z.2 < n
    · have hg : g z = 1 := by simp [g, G, hz]
      rw [hg, mul_one]
      let bad := fun w : W => ∃ t : Fin (N+1), ¬safe B c (fun t => (z.2 t).1)
        (readPoint A S p.x0) (advance A S) (A.initial z.1) N (fun b => toUnit S p.x0 (A.output b)) w t
      have hb : 8 * (∑ w, if bad w then (1 : ℝ) else 0) ≤ Fintype.card W :=
        few_bad B c A h z.2 z.1
      have hterm (w : W) : 3*p.ε * (1 - if bad w then (1 : ℝ) else 0) ≤ L w z := by
        split
        · rw [sub_self, mul_zero]; exact norm_nonneg _
        · rename_i hn
          rw [sub_zero, mul_one]
          exact safe_large B c A h z.2 z.1 w hz (fun t => of_not_not (fun e => hn ⟨t,e⟩))
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hterm w)
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one] at hs
      linarith [mul_le_mul_of_nonneg_left hb h.eps.le]
    · have hg : g z = 0 := by simp [g, G, hz]
      rw [hg, mul_zero]
      exact Finset.sum_nonneg (fun w _ => norm_nonneg _)
  obtain ⟨hm,hfrac⟩ := short_prob (Z := Fin s → Fin M) (H := H) r n N h.length h.time
  have hg : MeasurableSet (Prod.snd ⁻¹' G : Set (A.Seed × T)) := measurable_snd hm
  have hgi : ∫ z, g z ∂P = μ.real G := by
    rw [integral_indicator_one hg]
    have he : P.map Prod.snd = μ := by dsimp only [P]; rw [Measure.map_snd_prod]; simp
    rw [Measure.real, ← Measure.map_apply measurable_snd hm, he]
    rfl
  have hint : Integrable (fun z => 3*p.ε * (7/8) * Fintype.card W * g z) P :=
    ((integrable_const (1 : ℝ)).indicator hg).const_mul _
  have hsum : Integrable (fun z => ∑ w, L w z) P :=
    integrable_finsetSum Finset.univ (fun w _ => hi w)
  have hmono := integral_mono hint hsum hpt
  rw [integral_const_mul, hgi, integral_finsetSum Finset.univ (fun w _ => hi w)] at hmono
  have htot : (∑ w, ∫ z, L w z ∂P) ≤ Fintype.card W * p.ε := by
    calc _ ≤ ∑ _w : W, p.ε := Finset.sum_le_sum (fun w _ => hle w)
         _ = _ := by simp
  have : Nonempty W := ⟨fun _ => c⟩
  have hp : 0 < (Fintype.card W : ℝ) * p.ε :=
    mul_pos (by exact_mod_cast Fintype.card_pos) h.eps
  change 3/4 ≤ μ.real G at hfrac
  linarith [mul_le_mul_of_nonneg_left hfrac hp.le]

end LongTails.Proofs.MarkovOmission
