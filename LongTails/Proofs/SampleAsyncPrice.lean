import LongTails.Proofs.SampleAsyncMass

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync
noncomputable section

namespace LongTails.Proofs.SampleAsync

variable {H M : ℕ} {p : Params}

def speed (p : Params) (M H : ℕ) := if M = 1 then p.W.val * H else H

def fee (p : Params) (i : Fin M) (u : Fin H) : ℝ :=
  if M = 1 then (duration M u : ℝ) / (p.W.val*((H:ℝ)+1)) else tick i u

def bill (p : Params) (i : Fin M) (s : ℕ → Fin H) (N : ℕ) :=
  ∑ j ∈ Finset.range (p.W.val+N), fee p i (s j)

lemma depth_bill (p : Params) (i : Fin M) (s : ℕ → Fin H) (N : ℕ) :
    (depth p s i N : ℝ) ≤ bill p i s N := by
  by_cases hm : M = 1
  · have hh : p.W.val * (depth p s i N * (H + 1)) ≤
        ∑ j ∈ Finset.range (p.W.val+N), duration M (s j) := by
      rw [← clock_sum]
      have h := Finset.sum_le_sum (s := Finset.univ) fun k _ => start_bound p M s N k
      simp only [Finset.sum_const,Finset.card_univ,Worker,Fintype.card_fin,smul_eq_mul] at h
      exact (Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by omega : 0 < H + 1)).mp
        (min_le_left _ _))).trans h
    have hw := p.W.property
    simp only [bill,fee,ite_eq_left hm,← Finset.sum_div]
    rw [le_div_iff₀ (by positivity),mul_left_comm]
    exact_mod_cast hh
  · have h : depth p s i N ≤ visits s i (p.W.val+N) :=
      (min_le_right _ _).trans (visits_mono _ _ (by unfold before; split <;> omega))
    have hc : (depth p s i N : ℝ) ≤ (visits s i (p.W.val+N) : ℝ) := by exact_mod_cast h
    simpa [visits,bill,fee,hm,tick] using hc

variable [NeZero H]

lemma fee_int (p : Params) (hm : M ≤ H) (i : Fin M) :
    (∫ u, fee p i u ∂uniform H) * speed p M H ≤ 2 := by
  have hh : (H : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne H
  have hw := p.W.property
  by_cases h : M = 1
  · have hd (u : Fin H) : (duration M u : ℝ) = 1 + H * tick i u := by
      have hi := i.isLt
      unfold duration tick
      split_ifs <;> first | omega | simp_all
    simp only [fee,ite_eq_left h,hd,speed,Nat.cast_mul]
    rw [integral_div,integral_add (integrable_const _) Integrable.of_finite,
      integral_const_mul,tick_int hm,mul_inv_cancel₀ hh,integral_const,probReal_univ,one_smul]
    field_simp
    linarith
  · simp only [fee,speed,h,↓reduceIte,tick_int hm,inv_mul_cancel₀ hh]
    norm_num

lemma bill_integral (p : Params) (hm : M ≤ H) (i : Fin M) (N : ℕ)
    (n : ℕ) (hb : 8*(p.W.val+N) ≤ (n+1)*speed p M H)
    {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] :
    let P := ν.prod (draws H)
    Integrable (fun z => bill p i z.2 N) P ∧
      (∫ z, bill p i z.2 N ∂P) ≤ ((n:ℝ)+1)/4 := by
  let P := ν.prod (draws H)
  have he (j : ℕ) :
      MeasurePreserving (fun z : Z × (ℕ → Fin H) => z.2 j) P (uniform H) := by
    refine ⟨(measurable_pi_apply j).comp measurable_snd,?_⟩
    change P.map ((fun s : ℕ → Fin H => s j) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply j) measurable_snd]
    have hs : P.map Prod.snd = draws H := by unfold P; rw [Measure.map_snd_prod]; simp
    rw [hs]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => uniform H) j
  have hi (j : ℕ) : Integrable (fun z => fee p i (z.2 j)) P :=
    ((he j).integrable_comp (measurable_of_countable (fee p i)).aestronglyMeasurable).mpr
      Integrable.of_finite
  constructor
  · exact integrable_finsetSum _ (fun j _ => hi j)
  · have hx (j : ℕ) : ∫ z, fee p i (z.2 j) ∂P = ∫ u, fee p i u ∂uniform H := by
      conv_rhs => rw [← (he j).map_eq]
      exact (integral_map (he j).measurable.aemeasurable
        (measurable_of_countable (fee p i)).aestronglyMeasurable).symm
    change (∫ z, bill p i z.2 N ∂P) ≤ _
    unfold bill
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp only [hx,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hh := Nat.pos_of_ne_zero (NeZero.ne H)
    have hw := p.W.property
    have hs : 0 < (speed p M H : ℝ) := by unfold speed; split <;> positivity
    have hc : 8*((p.W.val+N:ℕ):ℝ) ≤ ((n:ℝ)+1)*speed p M H := by exact_mod_cast hb
    apply le_of_mul_le_mul_right _ hs
    linarith [mul_le_mul_of_nonneg_left (fee_int p hm i)
      (Nat.cast_nonneg (α := ℝ) (p.W.val+N))]

end LongTails.Proofs.SampleAsync
