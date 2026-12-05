import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticScalarTails

noncomputable def tail (a:ℕ→ℝ) (j:ℕ) (b:ℝ) :=
  (Finset.range j).filter (fun i=>b≤a i ∧ a i<2*b ∧ (∑s∈Finset.Ico i j,a s)≤1536*b)

lemma tail_mass (a:ℕ→ℝ) (j:ℕ) {b:ℝ} (bn:0≤b) (an:∀i<j,0≤a i) :
    (∑i∈tail a j b,a i)≤1536*b := by
  classical
  by_cases ne:(tail a j b).Nonempty
  · let k:=(tail a j b).min' ne
    have km:k∈tail a j b:=Finset.min'_mem _ _
    have hs:tail a j b⊆Finset.Ico k j := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hi,Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i hi _=>an i (Finset.mem_Ico.mp hi).2)).trans (Finset.mem_filter.mp km).2.2.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty];positivity

lemma tail_card (a:ℕ→ℝ) (j:ℕ) {b:ℝ} (bp:0<b) (an:∀i<j,0≤a i) :
    ((tail a j b).card:ℝ)≤1536 := by
  have z:=Finset.sum_le_sum (s:=tail a j b) (fun i hi=>(Finset.mem_filter.mp hi).2.1)
  simp only [Finset.sum_const,nsmul_eq_mul] at z
  exact le_of_mul_le_mul_right (z.trans (tail_mass a j bp.le an)) bp

lemma internal (a t:ℕ→ℝ) (j:ℕ) {b:ℝ} (bn:0≤b) (an:∀i<j,0≤a i) (tn:∀i,0≤t i) (tm:Monotone t) :
    (∑i∈tail a j b,(a i*t i)^2)≤3072*b^2*(t j)^2 := by
  have each (i) (hi:i∈tail a j b):(a i*t i)^2≤a i*(2*b*(t j)^2) := by
    obtain ⟨h,_,ub,_⟩:=Finset.mem_filter.mp hi
    have il:=Finset.mem_range.mp h
    have sqt:=pow_le_pow_left₀ (tn i) (tm il.le) 2
    have sqA:=mul_le_mul_of_nonneg_left ub.le (an i il)
    nlinarith only [mul_le_mul_of_nonneg_left sqt (sq_nonneg (a i)),mul_le_mul_of_nonneg_right sqA (sq_nonneg (t j))]
  have summed:=Finset.sum_le_sum (s:=tail a j b) each
  rw [←Finset.sum_mul] at summed
  nlinarith only [summed,mul_le_mul_of_nonneg_right (tail_mass a j bn an) (show 0≤2*b*(t j)^2 by positivity)]

lemma terminal (a t:ℕ→ℝ) (j:ℕ) {b:ℝ} (bp:0<b) (an:∀i<j,0≤a i) (tn:∀i,0≤t i) :
    (∑i∈(tail a j b).filter (fun i=>a i*t i≤4),(a i*t i)^2)≤24576 := by
  have each i (hi:i∈(tail a j b).filter (fun i=>a i*t i≤4)):(a i*t i)^2≤16 := by
    have hz:=Finset.mem_filter.mp hi
    have il:=Finset.mem_range.mp (Finset.mem_filter.mp hz.1).1
    nlinarith only [pow_le_pow_left₀ (mul_nonneg (an i il) (tn i)) hz.2 2]
  have sum:=Finset.sum_le_sum (s:=(tail a j b).filter (fun i=>a i*t i≤4)) each
  simp only [Finset.sum_const,nsmul_eq_mul] at sum
  have nc:(((tail a j b).filter (fun i=>a i*t i≤4)).card:ℝ)≤(tail a j b).card:=by exact_mod_cast Finset.card_filter_le _ _
  linarith only [sum,nc,tail_card a j bp an]

lemma geom (k:ℕ) : (∑l∈Finset.range (k+1),((2:ℝ)^l)^2)≤2*((2:ℝ)^k)^2 := by
  induction k with
  | zero=>norm_num
  | succ k ih=>rw [Finset.sum_range_succ,pow_succ (2:ℝ) k];nlinarith only [ih,sq_nonneg ((2:ℝ)^k)]

lemma dyads {J:ℕ} {A:ℝ} :
    (∑k∈(Finset.range J).filter (fun k=>256*(2:ℝ)^k<A),((2:ℝ)^k)^2) ≤ 2*(A/256)^2 := by
  classical
  let L:=(Finset.range J).filter (fun k=>256*(2:ℝ)^k<A)
  by_cases ne:L.Nonempty
  · let k:=L.max' ne
    have km:k∈L:=Finset.max'_mem _ _
    have hs:L⊆Finset.range (k+1):=fun i hi=>Finset.mem_range.mpr (by have := Finset.le_max' L i hi;dsimp [k];omega)
    have bd:256*(2:ℝ)^k<A:=(Finset.mem_filter.mp km).2
    have hh:((2:ℝ)^k)^2≤(A/256)^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hs (fun s _ _=>sq_nonneg ((2:ℝ)^s))).trans (geom k)).trans (by linarith)
  · change (∑k∈L,_)≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty];positivity

lemma barrier (a t:ℕ→ℝ) (j J:ℕ) (an:∀i<j,0≤a i) (tn:∀i,0≤t i) (tm:Monotone t) :
    (∑k∈(Finset.range J).filter (fun k=>256*(2:ℝ)^k<a j),∑i∈tail a j ((2:ℝ)^k),(a i*t i)^2)≤(a j*t j)^2/8 := by
  let L:=(Finset.range J).filter (fun k=>256*(2:ℝ)^k<a j)
  have each k (_:k∈L):(∑i∈tail a j ((2:ℝ)^k),(a i*t i)^2)≤((2:ℝ)^k)^2*(3072*(t j)^2):=
    (internal a t j (by positivity) an tn tm).trans_eq (by ring)
  have sum:=Finset.sum_le_sum (s:=L) each
  rw [←Finset.sum_mul] at sum
  have upper:=mul_le_mul_of_nonneg_right (dyads (J:=J) (A:=a j)) (show 0≤3072*(t j)^2 by positivity)
  change (∑_∈L,_)≤_
  change (∑k∈L,((2:ℝ)^k)^2)*(3072*(t j)^2)≤_ at upper
  nlinarith only [sum,upper,sq_nonneg (a j*t j)]

end LongTails.Proofs.SeparableLogisticScalarTails
