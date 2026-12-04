import LongTails.Proofs.SeparableLogisticThermalTuning
import LongTails.Proofs.SeparableLogisticFeasibleRegime
import LongTails.Proofs.SeparableLogisticBoundaryUpper
import LongTails.Proofs.SeparableLogisticPracticalUpper
import LongTails.Proofs.SeparableLogisticTripleHitting
import LongTails.Proofs.SeparableLogisticFirstScore
import LongTails.Proofs.SeparableLogisticPlanarUpper
import LongTails.Proofs.SeparableLogisticCombinedUpper
import LongTails.Proofs.SeparableLogisticQuantileHitting
import LongTails.Proofs.SeparableLogisticBinomialHitting

namespace LongTails.Proofs.SeparableLogisticUniformHitting

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticUniformRates
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTuning
open LongTails.Proofs.SeparableLogisticUniformExecution
open LongTails.Proofs.SeparableLogisticCombinedUpper
open LongTails.Proofs.SeparableLogisticAccuracyRange

open scoped Classical in
noncomputable def horizon (p : Params) : ℕ :=
  let c := (p.R/p.γ)^2
  let Δ := Real.log 2-p.ε
  let H := 1/Real.sqrt p.ε
  if LongTails.Algorithms.SeparableLogisticThermalRate.regime p then ⌈c*min (2144*H) (2^62*c*(1+Real.log (max 1 (H/c))))⌉₊
  else if c<LongTails.Algorithms.SeparableLogisticFirstRate.limit p then 1
  else if squareStep p then ⌈2144*c*(1/Real.sqrt p.ε)⌉₊
  else if LongTails.Algorithms.SeparableLogisticDistributionRate.sampleRange p then
    let T := 128+⌈2^30*SeparableLogisticPracticalScale.scale p.n c p.ε⌉₊
    if (p.n:ℕ)=3 ∧ c≤33/4 then min (10^8) T else T
  else if (p.n:ℕ)=3 ∧ 33/4<c ∧ c≤33/4+1/10^6 then
    LongTails.Algorithms.SeparableLogisticTripleRate.boundaryCount p.ε (c-33/4)
  else if Δ ≤ 1/32 then ⌈1024*c*Δ⌉₊
  else if (p.n:ℕ)=2 then ⌈65536*Δ*c*(1+Real.log (min c (1/p.ε)))⌉₊+1
  else if 7*p.R ≤ 10*p.γ then
    let β := 1-2*(p.γ/p.R)^2
    ⌈2^24*β*min (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)⌉₊+6
  else if 3-1/(512*(p.n:ℝ)) ≤ 9*(p.γ/p.R)^2 then
    ⌈10000*min (p.n:ℝ) (Real.log (2/p.ε)/p.ε)⌉₊+3
  else
    let T := min (LongTails.Algorithms.SeparableLogisticBinomialRate.count p)
      (min (finiteCount p) (min (generalCount p) (LongTails.Algorithms.SeparableLogisticDistributionRate.count p)))
    if (p.n:ℕ)=3 ∧ c≤33/4 then min (10^8) T else T

lemma hit {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ)
    (hε : 0 < p.ε) (he : p.ε < Real.log 2) :
    0 < uniformRate p ∧ loss D.val ((stoppedStep D.val (uniformRate p))^[horizon p] 0) ≤ p.ε := by
  have ha := accuracy D hε hγ
  dsimp only at ha
  rw [ite_eq_right (not_le.mpr he)] at ha
  unfold horizon uniformRate; dsimp only
  by_cases thermal : LongTails.Algorithms.SeparableLogisticThermalRate.regime p
  · simp only [ite_eq_left thermal]
    exact SeparableLogisticThermalTuning.hit D hR hγ hε he thermal
  simp only [ite_eq_right thermal]
  by_cases hfirst : (p.R/p.γ)^2<LongTails.Algorithms.SeparableLogisticFirstRate.limit p
  · simp only [hfirst,↓reduceIte]
    exact SeparableLogisticFirstScore.hit D hR hγ hε he hfirst
  have hna := SeparableLogisticFirstScore.outside hγ hfirst
  simp only [hfirst,hna,↓reduceIte] at ha ⊢
  classical
  by_cases square : squareStep p
  · simp only [ite_eq_left square]
    obtain ⟨j,hj,he'⟩ := SeparableLogisticStableTail.stable_horizon D hγ hε
    rw [max_eq_right square.1] at hj he'
    exact ⟨by positivity,stopped_reaches D.val _ hj he'⟩
  simp only [ite_eq_right square]
  by_cases hot : LongTails.Algorithms.SeparableLogisticDistributionRate.sampleRange p
  · simp only [hot,↓reduceIte]
    let c := (p.R/p.γ)^2
    let T := 128+⌈2^30*SeparableLogisticPracticalScale.scale p.n c p.ε⌉₊
    let η := if (p.n:ℕ)=3 ∧ c≤33/4 ∧ 10^8≤T then LongTails.Algorithms.SeparableLogisticTripleRate.rate p else
      if 1≤(p.n:ℝ)^2*p.ε ∨ 7*p.R≤10*p.γ then rate p else LongTails.Algorithms.SeparableLogisticDistributionRate.rate p
    change 0<η ∧ loss D.val ((stoppedStep D.val η)^[(if (p.n:ℕ)=3 ∧ c≤33/4 then min (10^8) T else T)] 0)≤p.ε
    dsimp only [η]; split
    next h =>
      rw [ite_eq_left ⟨h.1,h.2.1⟩,min_eq_left h.2.2]
      exact SeparableLogisticTripleHitting.hit D hR hγ hε h.1 h.2.1
    next h =>
      have norm : (if (p.n:ℕ)=3 ∧ c≤33/4 then min (10^8) T else T)=T := by
        split
        next hh => exact min_eq_right (le_of_not_ge (fun hb => h ⟨hh.1,hh.2,hb⟩))
        next _ => rfl
      rw [norm]
      by_cases coarse : 1≤(p.n:ℝ)^2*p.ε ∨ 7*p.R≤10*p.γ
      · rw [ite_eq_left coarse]
        exact ⟨positive_rate D hε hγ,SeparableLogisticPracticalUpper.hit D hR hγ hε he coarse⟩
      rw [ite_eq_right coarse]
      have margin : 100/49≤c := le_of_not_ge (fun h => coarse (Or.inr ((SeparableLogisticPracticalUpper.cutoff hR hγ).mpr h)))
      obtain ⟨pos,hits⟩ := SeparableLogisticQuantileHitting.hit D hR hγ hε
      refine ⟨pos,stopped_later _ _ ?_ hits⟩
      apply (SeparableLogisticFeasibleRegime.sample_count hε _ rfl hot).trans
      apply le_trans _ (Nat.le_add_left _ 128)
      apply Nat.ceil_mono
      have hn : 2≤(p.n:ℝ) := by exact_mod_cast at_least_two D hR hna
      have hscale := SeparableLogisticFeasibleRegime.lower_scale hn margin hε (le_of_not_ge (fun h => coarse (Or.inl h)))
      change 40000*c*(p.n:ℝ)≤2^30*SeparableLogisticPracticalScale.scale p.n c p.ε
      nlinarith only [hscale,mul_nonneg (sq_nonneg (p.R/p.γ)) (by positivity : 0≤(p.n:ℝ))]
  simp only [hot,↓reduceIte]
  by_cases hbnd : (p.n:ℕ)=3 ∧ 33/4<(p.R/p.γ)^2 ∧ (p.R/p.γ)^2≤33/4+1/10^6
  · simp only [hbnd]
    exact SeparableLogisticBoundaryUpper.hit D hR hγ hε he hbnd.1 _ (by ring)
      (sub_pos.mpr hbnd.2.1) (by linarith only [hbnd.2.2])
  simp only [hbnd,↓reduceIte]
  by_cases hcoarse : Real.log 2-p.ε ≤ 1/32
  · simp only [hcoarse,↓reduceIte] at ha ⊢
    exact ⟨positive_rate D hε hγ,ha⟩
  simp only [hcoarse,↓reduceIte] at ha ⊢
  by_cases hn : (p.n:ℕ)=2
  · simp only [hn,↓reduceIte]
    have hc : 1 ≤ (p.R/p.γ)^2 := by
      rw [div_pow,le_div_iff₀ (sq_pos_of_pos hγ)]; nlinarith only [lt_of_not_ge hna,sq_nonneg p.γ]
    obtain ⟨hp,hh⟩ := finite_stopped D hR hγ hε hn.ge
    exact ⟨hp,stopped_later _ _ (SeparableLogisticPlanarUpper.count hn hc he hε (le_of_not_ge hcoarse)) hh⟩
  simp only [hn,↓reduceIte]
  by_cases hangle : 7*p.R ≤ 10*p.γ
  · simp only [hangle,↓reduceIte] at ha ⊢
    exact ⟨positive_rate D hε hγ,ha⟩
  simp only [hangle,↓reduceIte]
  by_cases hg : 3-1/(512*(p.n:ℝ)) ≤ 9*(p.γ/p.R)^2
  · simp only [hg,↓reduceIte]
    exact three_budget D hR hγ hε he hna hcoarse hangle hg
  simp only [hg,↓reduceIte]
  let T := min (LongTails.Algorithms.SeparableLogisticBinomialRate.count p)
    (min (finiteCount p) (min (generalCount p) (LongTails.Algorithms.SeparableLogisticDistributionRate.count p)))
  by_cases hcap : (p.n:ℕ)=3 ∧ (p.R/p.γ)^2≤33/4 ∧ 10^8≤T
  · rw [ite_eq_left hcap,ite_eq_left ⟨hcap.1,hcap.2.1⟩,min_eq_left hcap.2.2]
    exact SeparableLogisticTripleHitting.hit D hR hγ hε hcap.1 hcap.2.1
  rw [ite_eq_right hcap]
  have norm : (if (p.n:ℕ)=3 ∧ (p.R/p.γ)^2≤33/4 then min (10^8) T else T)=T := by
    split
    next h => exact min_eq_right (le_of_not_ge (fun hh => hcap ⟨h.1,h.2,hh⟩))
    next _ => rfl
  rw [norm]
  dsimp only [T]
  by_cases href : LongTails.Algorithms.SeparableLogisticBinomialRate.count p ≤
      min (finiteCount p) (min (generalCount p) (LongTails.Algorithms.SeparableLogisticDistributionRate.count p))
  · rw [ite_eq_left href,min_eq_left href]
    apply SeparableLogisticBinomialHitting.hit D hR hγ hε
    have hlow : 9*(p.γ/p.R)^2 < 3 := lt_trans (lt_of_not_ge hg) (sub_lt_self _ (by positivity))
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hγ)]
    have hr := (div_lt_iff₀ (sq_pos_of_pos hR)).mp (show 9*p.γ^2/p.R^2<3 by
        simpa only [div_pow,mul_div_assoc] using hlow)
    nlinarith only [hr]
  rw [ite_eq_right href,min_eq_right (le_of_not_ge href)]
  by_cases hfin : finiteCount p ≤ min (generalCount p) (LongTails.Algorithms.SeparableLogisticDistributionRate.count p)
  · rw [ite_eq_left hfin,min_eq_left hfin]
    exact finite_stopped D hR hγ hε (at_least_two D hR hna)
  · rw [ite_eq_right hfin,min_eq_right (le_of_not_ge hfin)]
    by_cases hdist : generalCount p ≤ LongTails.Algorithms.SeparableLogisticDistributionRate.count p
    · rw [ite_eq_left hdist,min_eq_left hdist]
      exact ⟨positive_rate D hε hγ,general D hγ hε he hna hcoarse hangle⟩
    · rw [ite_eq_right hdist,min_eq_right (le_of_not_ge hdist)]
      exact SeparableLogisticQuantileHitting.hit D hR hγ hε

end LongTails.Proofs.SeparableLogisticUniformHitting
