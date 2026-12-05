import LongTails.Proofs.SeparableLogisticHighProfile
import LongTails.Proofs.SeparableLogisticThreeSampleBudget
import LongTails.Proofs.SeparableLogisticPaddedBounds

namespace LongTails.Proofs.SeparableLogisticThreeSamplePadding

open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticPaddedBounds SeparableLogisticExecution

noncomputable def count (p : Params) :=
  let c := (p.R/p.γ)^2
  let L := Real.log (1/p.ε)
  let S := L-2*Real.log c-Real.log L
  if 4≤(p.n:ℕ) ∧ 37/4+1/10^6≤c ∧ 16385≤L ∧ 322≤S then
    ⌊c^2*min L (256*S)/2^83⌋₊
  else if 4≤(p.n:ℕ) then
    let H := 1/Real.sqrt p.ε
    ⌊min 1 (2*(Real.log 2-p.ε))*c*min c H/Real.exp (10^34)⌋₊ else 0

lemma hard {p : Params} (hR : 0<p.R) (hγ : 0<p.γ) (ep : 0<p.ε)
    (hn : 4≤(p.n:ℕ)) (hc : 37/4+1/10^6≤(p.R/p.γ)^2) (large : 16385≤Real.log (1/p.ε))
    (room : 2*Real.log ((p.R/p.γ)^2)+Real.log (Real.log (1/p.ε))+322≤Real.log (1/p.ε))
    {η : ℝ} (hp : 0<η) (T : ℕ) :
    let c := (p.R/p.γ)^2
    let L := Real.log (1/p.ε)
    let S := L-2*Real.log c-Real.log L
    T≤⌊c^2*min L (256*S)/2^83⌋₊ →
    ∃ D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0) := by
  intro c L S cap
  let d : ℕ+ := 3
  let q := active p d
  let C := c-1
  let A := Real.log (1/(2*p.ε))
  let V := A-2*Real.log C-Real.log A
  have sp : 322≤S := by dsimp only [S];linarith only [room]
  have cp : 0<C := by dsimp only [C];linarith only [hc]
  have hg : p.γ/p.R≤1/2 := by
    have pos := div_pos hR hγ
    have big : 2≤p.R/p.γ := by
      by_contra! h
      nlinarith only [hc,mul_nonneg (sub_nonneg.mpr h.le) (show 0≤2+p.R/p.γ by linarith only [pos])]
    rw [div_le_iff₀ hR];linarith only [(le_div_iff₀ hγ).mp big]
  have ⟨hγq,eq⟩ := profile d hR hγ hg
  have eql : A=L-Real.log 2 := by
    dsimp only [A,L];rw [one_div,Real.log_inv,Real.log_mul (by norm_num) ep.ne',one_div,Real.log_inv];ring
  have al : 16384≤A := by linarith only [eql,large,Real.log_two_lt_d9]
  have au : A≤L := by linarith only [eql,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  have bound : S-1≤V := by
    dsimp only [S,V]
    have lc := Real.log_le_log cp (show C≤c by dsimp only [C];linarith)
    have la := Real.log_le_log (by linarith only [al] : 0<A) au
    linarith only [lc,la,eql,Real.log_two_lt_d9]
  have hi : 2*p.ε<Real.log 2 := by
    have e : 2*p.ε=Real.exp (-A) := by dsimp only [A];rw [one_div,Real.log_inv,neg_neg,Real.exp_log (by positivity)]
    rw [e,Real.exp_neg,inv_eq_one_div,div_lt_iff₀ (Real.exp_pos _)]
    have b : 1/2<Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right b.le (Real.exp_pos A).le,Real.add_one_le_exp A,al]
  apply realize d (by decide) (by change 3<(p.n:ℕ);omega) hR hγ hg ep η hp T
  intro I α pos
  apply SeparableLogisticThreeSampleBudget.hard I hR hγq (mul_pos (by norm_num) ep) hi rfl
    (by rw [eq];linarith only [hc]) al (by rw [eq];change 2*Real.log C+Real.log A+320≤A;dsimp only [V] at bound;linarith only [bound,sp]) pos T
  change T≤⌊((q.R/q.γ)^2)^2*min A (256*(A-2*Real.log ((q.R/q.γ)^2)-Real.log A))/2^80⌋₊
  change (q.R/q.γ)^2=C at eq
  rw [eq]
  have hmin : min L (256*S)≤2*min A (256*V) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
    apply le_min
    · exact (min_le_left ..).trans (by linarith only [large,eql,Real.log_two_lt_d9])
    · exact (min_le_right ..).trans (by linarith only [bound,sp])
  have cq : c^2≤4*C^2 := by
    have h := pow_le_pow_left₀ (by linarith only [hc] : 0≤c) (by dsimp only [C];linarith only [hc] : c≤2*C) 2
    nlinarith only [h]
  apply cap.trans (Nat.floor_mono ?_)
  have posM : 0≤min L (256*S) := le_min (by linarith only [large]) (by linarith only [sp])
  nlinarith only [mul_le_mul cq hmin posM (by positivity : 0≤4*C^2)]

lemma at_budget {p : Params} (I : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (ep : 0<p.ε) (eu : p.ε<Real.log 2) {η : ℝ} (hp : 0<η)
    {j : ℕ} (pos : 0<j) (cap : j≤count p) :
    ∃ D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
  unfold count at cap
  dsimp only at cap
  split at cap
  next q =>
    obtain ⟨hn,hc,large,room⟩ := q
    exact hard hR hγ ep hn hc large (by linarith only [room]) hp j cap
  next =>
    split at cap
    next hn => exact SeparableLogisticHighProfile.hard I hR hγ ep eu hn hp j cap
    next => omega

end LongTails.Proofs.SeparableLogisticThreeSamplePadding
