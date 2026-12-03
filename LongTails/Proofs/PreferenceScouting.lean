import LongTails.Proofs.PreferenceSampling
import LongTails.Proofs.SparseConfidenceProbability
import LongTails.Proofs.PreferenceLinkSecants

open MeasureTheory ProbabilityTheory Set OracleTemplate
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Setups.StronglyConvexDueling (Ball Point score)
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Proofs.PreferenceSampling

namespace LongTails.Proofs.PreferenceScouting

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

noncomputable def meanBit {Q : Type} (g : Q → Ω → Bool) {n : ℕ} (x : Q) (z : Fin n → Ω) : ℝ :=
  (∑ i, score (g x (z i))) / n

lemma measurable_meanBit {Q : Type} [MeasurableSpace Q] {g : Q → Ω → Bool}
    (hg : Measurable (Function.uncurry g)) (n : ℕ) :
    Measurable (Function.uncurry (meanBit (n := n) g)) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact (measurable_of_finite score).comp (hg.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

noncomputable def scoreRepresents {d : ℕ} (g : Pair d → Ω → Bool) (n : ℕ) :
    Represents (k := repeatedScore n) ν g (Measure.pi fun _ : Fin n => ν) (meanBit g) :=
  mapRepresents (copiesRepresents (askRepresents (ν := ν) (g := g) id (fun _ b => score b)) n)
    (fun _ z => (∑ i, z i) / n)

lemma meanBit_tail {Q : Type} (g : Q → Ω → Bool) (x : Q) (hg : Measurable (g x))
    {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n => ν).real
      {z | u < |meanBit g x z - ∫ t, score (g x t) ∂ν|} ≤ 2 * Real.exp (-(n:ℝ) * u^2 / 2) := by
  let v := fun t => (score (g x t)+1)/2
  have hs := (measurable_of_finite score).comp hg
  have hv : Measurable v := (hs.add_const _).div_const _
  have hb (t : Ω) : v t ∈ Icc (0:ℝ) 1 := by
    dsimp [v,score]; cases g x t <;> norm_num
  have hi : Integrable (fun t => score (g x t)) ν := by
    apply Integrable.of_bound hs.aestronglyMeasurable 1
    filter_upwards [] with t
    simp [score]; split <;> norm_num
  have hm : (∫ t, v t ∂ν) = ((∫ t, score (g x t) ∂ν)+1)/2 := by
    simp [v,integral_div,integral_add hi (integrable_const _)]
  have hconc := SparseConfidenceProbability.bounded_mean_abs_tail (Measure.pi fun _ : Fin n => ν) hn
    (fun i (z : Fin n → Ω) => v (z i)) (fun i => hv.comp (measurable_pi_apply i))
    (iIndepFun_pi (fun _ => hv.aemeasurable)) (fun i z => hb (z i)) _
    (u/2) (fun i => by
      have h := measurePreserving_eval (fun _ : Fin n => ν) i
      rw [← integral_map h.measurable.aemeasurable hv.aestronglyMeasurable, h.map_eq]) (by positivity)
  have hsub : {z : Fin n → Ω | u < |meanBit g x z - ∫ t, score (g x t) ∂ν|} ⊆
      {z | u/2 < |(∑ i, v (z i))/(n:ℝ) - ∫ t, v t ∂ν|} := by
    intro z hz
    have hN : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    change u/2 < |(∑ i, v (z i))/(n:ℝ) - ∫ t, v t ∂ν|
    rw [hm]
    have hh : (∑ i, v (z i))/(n:ℝ) - ((∫ t, score (g x t) ∂ν)+1)/2 =
        (meanBit g x z - ∫ t, score (g x t) ∂ν)/2 := by
      simp only [v,meanBit,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one]
      field_simp
      ring
    rw [hh,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_lt_div_of_pos_right hz (by norm_num)
  refine ((measureReal_mono (μ := Measure.pi fun _ : Fin n => ν) hsub).trans hconc).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  linarith

lemma score_classify {p : Params} {ψ : ℝ → ℝ} (hψ : Transfer p ψ)
    {t h z : ℝ} (hc : 0 < p.c) (hr : 0 ≤ p.r) (hh : 0 < h)
    (ht : t ∈ Icc (-p.r) p.r) (hz : |z-ψ t| ≤ p.c*h^(p.k+1)/4) :
    (3*h ≤ t → 2*p.c*h^(p.k+1) ≤ z) ∧
    (2*p.c*h^(p.k+1) ≤ z → 0 ≤ t ∧ p.c*h^(p.k+1) ≤ p.C*t^(p.k+1)) := by
  have hpow : 0 < p.c*h^(p.k+1) := mul_pos hc (pow_pos hh _)
  have hdown (ht0 : t ≤ 0) : ψ t ≤ 0 := by
    have hu := (hψ.increments t ht 0 ⟨ht0,hr⟩).1
    rw [hψ.tied] at hu
    simp only [signedPower, zero_mul, zero_sub] at hu
    nlinarith only [hu,mul_nonneg hc.le (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ht0 (pow_nonneg (abs_nonneg t) p.k)))]
  have hab (ht0 : 0 ≤ t) : p.c*t^(p.k+1) ≤ ψ t ∧ ψ t ≤ p.C*t^(p.k+1) := by
    have hψt := hψ.increments 0 ⟨neg_nonpos.mpr hr,hr⟩ t ⟨ht0,ht.2⟩
    simpa [signedPower,hψ.tied,abs_of_nonneg ht0,pow_succ,mul_comm] using hψt
  have hdev := abs_le.mp hz
  constructor
  · intro hlarge
    have ht0 : 0 ≤ t := by linarith
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (by linarith : h ≤ t) p.k) (show 0 ≤ 3*h by linarith)
    have hp' := mul_le_mul_of_nonneg_right hlarge (pow_nonneg ht0 p.k)
    have h3 : 3*h^(p.k+1) ≤ t^(p.k+1) := by rw [pow_succ,pow_succ]; linarith only [hp,hp']
    nlinarith only [hdev.1,(hab ht0).1,mul_le_mul_of_nonneg_left h3 hc.le,hpow]
  · intro h
    have ht0 : 0 ≤ t := by by_contra! he; linarith only [hdown he.le,h,hdev.2,hpow]
    exact ⟨ht0,by linarith only [h,hdev.2,(hab ht0).2,hpow]⟩

lemma firstFlag_measurable {d : ℕ} (n : ℕ) :
    Measurable (@firstFlag d n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun row : Fin (n+1) → Ball d × Bool =>
      if (row 0).2 then row 0 else firstFlag (fun i => row i.succ))
    exact Measurable.ite (measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply 0))
      measurable_const) (measurable_pi_apply 0) (ih.comp (Measurable.of_eval (fun i => measurable_pi_apply i.succ)))

lemma firstFlag_true {d n : ℕ} (row : Fin n → Ball d × Bool) :
    (firstFlag row).2 = true ↔ ∃ i, (row i).2 = true := by
  induction n with
  | zero => simp [firstFlag]
  | succ n ih =>
    simp only [firstFlag, Fin.exists_fin_succ]
    cases he : (row 0).2 <;> simp [he,ih]

lemma firstFlag_source {d n : ℕ} (row : Fin n → Ball d × Bool) (h : (firstFlag row).2 = true) :
    ∃ i, row i = firstFlag row := by
  induction n with
  | zero => simp [firstFlag] at h
  | succ n ih =>
    cases he : (row 0).2 with
    | true => exact ⟨0,by simp [firstFlag,he]⟩
    | false =>
      simp only [firstFlag,he,Bool.false_eq_true,ite_false] at h ⊢
      obtain ⟨i,hi⟩ := ih (fun j => row j.succ) h
      exact ⟨i.succ,hi⟩

lemma independent_row_union (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    {A : Set Ω} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin n => P).real {z | ∃ i, z i ∈ A} ≤ n*P.real A := by
  have he : {z : Fin n → Ω | ∃ i, z i ∈ A} = ⋃ i : Fin n, (fun z : Fin n → Ω => z i) ⁻¹' A := by
    ext z; simp
  rw [he]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simp only [(measurePreserving_eval (fun _ : Fin n => P) _).measureReal_preimage hA.nullMeasurableSet,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

lemma independent_row_miss (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    {A : Set Ω} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin n => P).real {z | ∀ i, z i ∉ A} ≤ Real.exp (-(n:ℝ)*P.real A) := by
  have he : {z : Fin n → Ω | ∀ i, z i ∉ A} = univ.pi (fun _ => Aᶜ) := by ext z; simp
  rw [he,Measure.real,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  change (P.real Aᶜ)^n ≤ _
  have hb : P.real Aᶜ ≤ Real.exp (-P.real A) := by
    rw [measureReal_compl hA]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one]
    linarith only [Real.add_one_le_exp (-(P A).toReal)]
  refine (pow_le_pow_left₀ measureReal_nonneg hb n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma flagged_block {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (x : Ω → Ball d × Bool) (good : Ball d → Prop)
    (hbad : MeasurableSet {z | (x z).2 = true ∧ ¬ good (x z).1})
    (hflag : MeasurableSet {z | (x z).2 = true}) :
    (Measure.pi fun _ : Fin n => P).real
      {z | (firstFlag (fun i => x (z i))).2 = true ∧ ¬good (firstFlag (fun i => x (z i))).1}
        ≤ n * P.real {z | (x z).2 = true ∧ ¬good (x z).1} ∧
    (Measure.pi fun _ : Fin n => P).real
      {z | (firstFlag (fun i => x (z i))).2 = false}
        ≤ Real.exp (-(n:ℝ)*P.real {z | (x z).2 = true}) := by
  constructor
  · refine (measureReal_mono ?_).trans (independent_row_union P n hbad)
    intro z hz
    obtain ⟨i,hi⟩ := firstFlag_source _ hz.1
    refine ⟨i,?_⟩
    change (x (z i)).2 = true ∧ ¬good (x (z i)).1
    change x (z i) = _ at hi
    rw [hi]
    exact hz
  · refine (measureReal_mono ?_).trans (independent_row_miss P n hflag)
    intro z hz i hi
    have ht := (firstFlag_true (fun i => x (z i))).2 ⟨i,hi⟩
    exact Bool.noConfusion (ht.symm.trans hz)

lemma empirical_event {n : ℕ} (hn : 0 < n) {A : Set Ω} (hA : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => ν).real {z | t < |(∑ i, A.indicator (fun _ => (1:ℝ)) (z i))/n-ν.real A|}
       ≤ 2 * Real.exp (-2*n*t^2) := by
  let X := A.indicator (fun _ => (1:ℝ))
  have hm : Measurable X := measurable_const.indicator hA
  refine SparseConfidenceProbability.bounded_mean_abs_tail (Measure.pi fun _ : Fin n => ν) hn
    (fun i (z : Fin n → Ω) => X (z i))
    (fun i => hm.comp (measurable_pi_apply i)) (iIndepFun_pi (fun _ => hm.aemeasurable)) ?_ (ν.real A) t ?_ ht
  · intro i z
    dsimp [X]
    by_cases h : z i ∈ A <;> simp [h]
  · intro i
    have h := measurePreserving_eval (fun _ : Fin n => ν) i
    rw [← integral_map h.measurable.aemeasurable hm.aestronglyMeasurable, h.map_eq]
    exact integral_indicator_one hA

end

end LongTails.Proofs.PreferenceScouting
