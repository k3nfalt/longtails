import LongTails.Proofs.SeparableLogisticCoarseInstance
import LongTails.Proofs.SeparableLogisticMultiplicities
import LongTails.Proofs.SeparableLogisticRareExecution
import Mathlib.Analysis.Complex.ExponentialBounds

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRareGeometry
open LongTails.Proofs.SeparableLogisticRareDynamics
open LongTails.Proofs.SeparableLogisticRareExecution
open LongTails.Proofs.SeparableLogisticRareHorizon (risk_ge_rare risk_ge_misclassified)
open LongTails.Proofs.SeparableLogisticMultiplicities
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticNeighbor

private lemma tangent_of_axial {g c m α η : ℝ} (hk : 8192 ≤ η*c) (t : ℕ) (ht : 1 ≤ t)
    (hb : ∀ j < t, |axial g c (path g c m α η j)| ≤ 1/32) :
    3/16 ≤ |(path g c m α η t).y| := by
  let s := path g c m α η
  let H := fun j => if j+1 < t then axial g c (s (j+1)) else 0
  let y : ℕ → ℝ := fun j => Nat.rec (1/2) (fun i z => SeparableLogisticOscillation.next (η*c) (H i) z) j
  have he (j : ℕ) (hj : j+1 ≤ t) : y j = (s (j+1)).y := by
    induction j with
    | zero => norm_num [y, s, path, advance, axial]
    | succ j ih =>
      change SeparableLogisticOscillation.next _ (H j) (y j) = (path _ _ _ _ _ (j+1+1)).y
      rw [ih (by omega), path_succ, show H j = axial g c (s (j+1)) by simp [H, show j+1 < t by omega]]
      rfl
  have h := SeparableLogisticOscillation.trace hk H y t rfl (fun j _ => by
    dsimp only [H]
    split <;> rename_i hj
    · exact hb _ hj
    · norm_num) (fun _ _ => rfl) (t-1) (by omega)
  rw [he _ (by omega), Nat.sub_add_cancel ht] at h
  exact h

private lemma common_failure_of_axial {g c m α η : ℝ} (hk : 8192 ≤ η*c) (t : ℕ)
    (hb : ∀ j ≤ t, |axial g c (path g c m α η j)| ≤ 1/32) :
    firstScore g c η (path g c m α η t) ≤ 0 ∨ secondScore g c η (path g c m α η t) ≤ 0 := by
  let s := path g c m α η
  by_cases h0 : t = 0
  · subst t; left; simp [firstScore, path, axial]
  have hy := tangent_of_axial hk t (by omega) (fun j hj => hb j hj.le)
  change 3/16 ≤ |(s t).y| at hy
  have hx := (abs_le.mp (hb t le_rfl)).2
  rcases le_or_gt 0 (s t).y with h | h
  · rw [abs_of_nonneg h] at hy
    exact Or.inr (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ η*c) (by linarith))
  · rw [abs_of_neg h] at hy
    exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ η*c) (by linarith))

private lemma common_failure_of_rare {g c m α η : ℝ} (hg : 0 < g) (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : 0 < c) (hη : 0 < η) (hk : 8192 ≤ η*c)
    (t : ℕ) (ht : (t : ℝ)*α*g^2 ≤ c/512)
    (hr : -(η*c/128) ≤ rareScore g η (path g c m α η t)) :
    firstScore g c η (path g c m α η t) ≤ 0 ∨ secondScore g c η (path g c m α η t) ≤ 0 := by
  let s := path g c m α η
  have mono : Monotone fun j => (s j).x + α*j := by
    apply monotone_nat_of_le_succ
    intro j
    rw [show s (j+1) = advance g c m α η (s j) from path_succ .., Nat.cast_succ]
    change _ ≤ (s j).x + (2*m*(Real.sigmoid (-firstScore g c η (s j)) +
      Real.sigmoid (-secondScore g c η (s j))) - α*Real.sigmoid (-rareScore g η (s j))) + _
    have hp := Real.sigmoid_nonneg (-firstScore g c η (s j))
    have hq := Real.sigmoid_nonneg (-secondScore g c η (s j))
    linarith only [mul_nonneg hm (add_nonneg hp hq),
      mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-rareScore g η (s j))) hα]
  have hz : (s t).z ≤ α*t := (path_bounds hm hm' hα hα' t).2
  have hrare : -(c/128) ≤ g^2*(-(s t).x+3*(s t).z) := by
    apply (le_of_mul_le_mul_left ?_ hη)
    simpa only [rareScore, s, mul_assoc, mul_div_assoc, mul_neg] using hr
  have hb (j : ℕ) (hj : j ≤ t) : |axial g c (s j)| ≤ 1/32 := by
    have low : (0 : ℝ) ≤ (s j).x + α*j := by simpa [s, path] using mono (Nat.zero_le j)
    have high : (s j).x + α*j ≤ (s t).x + α*t := mono hj
    have hj' : (j : ℝ) ≤ t := by exact_mod_cast hj
    rw [axial, abs_div, abs_of_pos hc, div_le_iff₀ hc, abs_le]
    constructor
    · have hlow : -(α*t) ≤ (s j).x := by linarith [mul_le_mul_of_nonneg_left hj' hα]
      nlinarith only [ht, mul_le_mul_of_nonneg_left hlow (sq_pos_of_pos hg).le, hc]
    · have hhigh : (s j).x ≤ (s t).x + α*t := by linarith [mul_nonneg hα (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      nlinarith only [ht, hrare, mul_le_mul_of_nonneg_left hhigh (sq_pos_of_pos hg).le,
        mul_le_mul_of_nonneg_left hz (sq_pos_of_pos hg).le]
  exact common_failure_of_axial hk t hb

private lemma hard_horizon {g c m α η L ε : ℝ} (hg : 0 < g) (hc : 1/16 ≤ c)
    (hm : 1/4 ≤ m) (hm' : m ≤ 1/2) (hα : 0 < α) (hα' : α ≤ 1/64)
    (hη : 0 < η) (hL : 1 ≤ L) (hacc : ε < m*(Real.exp (-L)/2))
    (hr : 4*ε ≤ α*L) (t : ℕ) (ht : (t : ℝ)*α*g^2 ≤ 1/2^30) :
    ε < risk g c m α η (path g c m α η t) := by
  have hc' : 0 < c := by linarith
  have hm₀ : 0 ≤ m := by linarith
  have hα₁ : α ≤ 1 := by linarith
  have hs : 0 ≤ (t : ℝ)*α*g^2 := by positivity
  by_cases hsmall : η ≤ 2^23*L
  · by_contra! hhit
    have hh := small_step_cost hc' hm₀ hm' hα hα₁ hη.le (by linarith) hacc hr t hhit
    nlinarith only [hh, hL, mul_le_mul_of_nonneg_right hsmall hs,
      mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 2^23*L)]
  by_contra! hhit
  have hk : 8192 ≤ η*c := by nlinarith [mul_le_mul_of_nonneg_left hc hη.le]
  have hrisk := (risk_ge_rare hm₀ hα.le (path g c m α η t)).trans hhit
  have hrare : -(L/4) ≤ rareScore g η (path g c m α η t) := by
    apply (le_of_mul_le_mul_left ?_ hα)
    nlinarith only [hrisk, hr]
  have hbad := common_failure_of_rare hg hm₀ hm' hα.le hα₁ hc' hη hk t (by linarith)
    (show -(η*c/128) ≤ _ by nlinarith [mul_le_mul_of_nonneg_left hc hη.le])
  have htail : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [risk_ge_misclassified hm₀ hα.le _ hbad, mul_le_mul_of_nonneg_left htail hm₀]

private lemma mass_bound {n ε α L M : ℝ} (hn : 0 < n) (ep : 0 < ε) (he : ε ≤ 1/512)
    (hL : L = Real.log (1/(16*ε))) (lp : 0 < L) (hM : M = min n (Real.log (2/ε)/ε))
    (mp : 0 ≤ M) (rounding : α ≤ 4*ε/L + 2/n) : α*M ≤ 10 := by
  have logs : Real.log (2/ε) ≤ 2*L := by
    rw [hL]
    change Real.log (2/ε) ≤ ((2:ℕ):ℝ)*_
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [div_pow, one_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right he ep.le]
  have first : 4*ε/L*M ≤ 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ lp]
    have hh := (le_div_iff₀ ep).mp (hM.le.trans (min_le_right _ _))
    linarith only [hh,logs]
  have second : 2/n*M ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left (hM.le.trans (min_le_left _ _)) (by norm_num)
  apply (mul_le_mul_of_nonneg_right rounding mp).trans
  linarith only [first,second]

private lemma rare_sample (p : Params) (hn : 512 ≤ (p.n : ℕ)) (hε : 0 < p.ε) (he : p.ε ≤ 1/512)
    (hR : 0 < p.R) (hγ : 0 < p.γ) (hratio : p.γ/p.R ≤ 1/8)
    {M : ℝ} (hM : M = min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)) (mp : 0 ≤ M)
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : (t:ℝ) ≤ (p.R/p.γ)^2*M/2^42) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  classical
  let g := p.γ/p.R
  let L := Real.log (1/(16*p.ε))
  have hg : 0 < g := div_pos hγ hR
  have hr : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hi : 0 < 1/(16*p.ε) := by positivity
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le hi).mpr
    refine le_trans (le_of_lt (Real.exp_one_lt_three : Real.exp 1 < (3 : ℝ))) ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨k,r,hk,hrr,hsum,hm,hm',hα',hforce,hround⟩ := choose_counts p.n hn hε hL he
  let e : Fin 3 ↪ Fin p.n := Fin.castLEEmb (by omega)
  let index : Groups k r ≃ Fin p.n := Fintype.equivOfCardEq (by simp [Groups]; omega)
  let D : Data p := data index (first e p.R g) (second e p.R g) (SeparableLogisticRareGeometry.rare e p.R g)
  have hmg : margin D = p.γ := by
    rw [show margin D = p.R*g from rare_margin index hk hrr e hR.le hg.le]
    dsimp [g]; field_simp
  have hrad : radius D = p.R := rare_radius index hk e hR hg.le hratio
  let m := (k : ℝ)/p.n
  let α := (r : ℝ)/p.n
  let c := m*slope g^2
  change 1/3 ≤ m at hm
  change m ≤ 1/2 at hm'
  change α ≤ 1/64 at hα'
  change 4*p.ε ≤ α*L at hforce
  change α ≤ 4*p.ε/L+2/(p.n : ℝ) at hround
  have hα : 0 < α := div_pos (by exact_mod_cast hrr) hr
  have hs := slope_sq hg.le hratio
  have hs' : (3:ℝ)/16 ≤ slope g^2 := by
    have hsq := pow_le_pow_left₀ hg.le hratio 2
    nlinarith
  have hc : 1/16 ≤ c := by
    dsimp [c]
    nlinarith [mul_le_mul hm hs' (by norm_num : (0:ℝ) ≤ 3/16) (by linarith : 0 ≤ m)]
  have hc' : c ≠ 0 := by linarith
  have hacc : p.ε < m*(Real.exp (-L)/2) := by
    rw [Real.exp_neg, Real.exp_log hi, one_div, inv_inv]
    nlinarith [mul_le_mul_of_nonneg_right hm hε.le]
  have hmass := mass_bound hr hε he (show L = _ from rfl) (by linarith only [hL]) hM mp hround
  have inv : (p.R/p.γ)^2 * g^2 = 1 := by dsimp only [g]; field_simp
  refine ⟨⟨D,hmg,hrad⟩, ?_⟩
  have hmiss (j : ℕ) (hj : j ≤ t) : p.ε < loss D ((step D η)^[j] 0) := by
    have hd : (j:ℝ)*α*g^2 ≤ 1/2^30 := by
      have h := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans ht) (mul_pos hα (sq_pos_of_pos hg)).le
      linarith only [h,hmass,congrArg (fun x : ℝ => x*(α*M)) inv]
    change p.ε < loss (data index _ _ _) _
    rw [path_eq index e p.R g η j hc', loss_weights index e p.R g η _ hc']
    exact hard_horizon hg hc (by linarith) hm' hα hα' (mul_pos hη (sq_pos_of_pos hR))
      hL hacc hforce j hd
  change p.ε < loss D ((stoppedStep D η)^[t] 0)
  rw [stopped_of_miss D η t (fun j hj => hmiss j hj.le)]
  exact hmiss t le_rfl

open Real

private lemma bounded_size {n ε : ℝ} (he : 0 < ε) (hh : n ≤ 512 ∨ 1/512 ≤ ε) :
    min n (log (2/ε)/ε) ≤ 8192 := by
  rcases hh with h | h
  · exact (min_le_left _ _).trans (h.trans (by norm_num))
  apply (min_le_right _ _).trans ((div_le_iff₀ he).mpr _)
  have hz : 2/ε ≤ (2:ℝ)^10 := (div_le_iff₀ he).mpr (by linarith only [h])
  have H := log_le_log (by positivity) hz
  rw [log_pow] at H
  linarith only [H, h, log_two_lt_d9]

lemma rare {p : Params} (hp : spec.valid p)
    {η : ℝ} (hη : 0 < η) (t : ℕ) :
    let κ := (p.R/p.γ)^2
    let Δ := log 2 - p.ε
    let M := min (p.n : ℝ) (log (2/p.ε)/p.ε)
    t ≤ ⌊κ*Δ*M/2^42⌋₊ →
      ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨n5, hc, ep, eu, gp, gR⟩ := hp
  have rp := gp.trans_le gR
  intro κ Δ M ht
  change 64 ≤ κ at hc
  have d0 : 0 ≤ Δ := sub_nonneg.mpr eu.le
  have d1 : Δ ≤ 1 := by dsimp only [Δ]; linarith only [log_two_lt_d9, ep]
  have ep1 : p.ε ≤ 1 := by linarith only [eu,log_two_lt_d9]
  have mp : 0 ≤ M := le_min (by positivity)
    (div_nonneg (log_nonneg ((one_le_div ep).mpr (by linarith only [ep1]))) ep.le)
  have hr : p.γ/p.R ≤ 1/8 := by
    have h : 8 ≤ p.R/p.γ := le_of_sq_le_sq (by linarith only [hc]) (div_pos rp gp).le
    have h := (le_div_iff₀ gp).mp h
    exact (div_le_iff₀ rp).mpr (by linarith only [h])
  by_cases rare : 512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512
  · apply rare_sample p rare.1 ep rare.2 rp gp hr rfl mp hη t
    apply ((Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))).trans
    have kd := mul_le_mul_of_nonneg_left d1 (sq_nonneg (p.R/p.γ))
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (kd.trans_eq (mul_one _)) mp
  have hM : M ≤ 8192 := bounded_size ep (by
    by_cases hs : 512 ≤ (p.n : ℕ)
    · exact Or.inr (le_of_not_ge fun h => rare ⟨hs, h⟩)
    · exact Or.inl (by exact_mod_cast (le_of_not_ge hs)))
  have kd : 0 ≤ κ*Δ := mul_nonneg (sq_nonneg _) d0
  apply SeparableLogisticCoarseInstance.exists_coarse p (by omega) gp rp hr eu ep η hη t
  apply ((Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))).trans
  change κ*Δ*M/2^42 ≤ Δ*κ/1048576
  nlinarith only [mul_le_mul_of_nonneg_left hM kd, kd]

end LongTails.Proofs.LogisticNeighbor
