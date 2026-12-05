import LongTails.Proofs.SeparableLogisticFeasibleEntrance
import LongTails.Proofs.SeparableLogisticQuantileScales
import LongTails.Proofs.SeparableLogisticQuantileEntrance
import LongTails.Proofs.SeparableLogisticAngles

namespace LongTails.Proofs.SeparableLogisticQuantileHitting

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticDistributionRate
open LongTails.Proofs.SeparableLogisticExecution

lemma hit {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ) (hε : 0 < p.ε) :
    0<rate p ∧ loss D.val ((stoppedStep D.val (rate p))^[count p] 0) ≤ p.ε := by
  let n := (p.n:ℝ)
  let H := max n (1/Real.sqrt p.ε)
  let g := p.γ/(2*p.R)
  let c := (p.R/p.γ)^2
  let V := combined g n H
  let h := H*V
  have hn : 1 ≤ n := by dsimp only [n]; exact_mod_cast p.n.pos
  have hH : 0<H := lt_of_lt_of_le (by linarith only [hn] : 0 < n) (le_max_left _ _)
  have hg : 0<g := by dsimp [g]; positivity
  have hs := SeparableLogisticAngles.pair_margin D 0 0
  have hnrm := (SeparableLogisticComparator.norm_signed_le D.val 0).trans_eq D.property.2
  have hγR : p.γ ≤ p.R := by linarith only [hs.trans (norm_add_le _ _),hnrm]
  have hg' : g ≤ 1 := by dsimp only [g]; rw [div_le_one (by positivity)]; linarith
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨hprev,hcase⟩ := SeparableLogisticGainCount.calibrated hg hg' hn (le_max_left n (1/Real.sqrt p.ε))
  obtain ⟨_,hgrid⟩ := SeparableLogisticGridScales.calibration (n:=1) (H:=H) hg le_rfl (hn.trans (le_max_left _ _))
  have hV : 1≤V := hprev.trans (le_max_left _ _)
  have hVp : 0<V := by linarith
  have hh : H ≤ h := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hV hH.le
  have hh' : n ≤ h := (le_max_left _ _).trans hh
  have hp : 0<h := hH.trans_le hh
  have hη : rate p=h/p.R^2 := rfl
  refine ⟨hη ▸ div_pos hp (sq_pos_of_pos hR),?_⟩
  by_cases h₁ : V=1
  · have hrate : rate p=H/p.R^2 := by rw [hη]; dsimp only [h]; rw [h₁,mul_one]
    obtain ⟨j,hj,hgood⟩ := SeparableLogisticStableTail.stable_horizon D hγ hε
    rw [hrate]
    apply stopped_reaches D.val _ _ hgood
    apply hj.trans
    change ⌈2144*c*H⌉₊ ≤ ⌈20000*c*(n+H/V)⌉₊
    rw [h₁,div_one]; apply Nat.ceil_mono
    nlinarith only [mul_pos hc hH,mul_nonneg hc.le (zero_le_one.trans hn)]
  · have ent : ∃ j≤⌊16384*c*(n+h/V^2)⌋₊,h*loss D.val ((step D.val (h/p.R^2))^[j] 0)≤1/8 := by
      by_cases small : gridScale g 1 H≤gain g n H
      · have eq : gain g n H=V := (max_eq_left small).symm
        rw [eq] at hcase
        obtain ⟨j,hj,he⟩ := SeparableLogisticQuantileEntrance.enters D hR hγ rfl rfl hg' hh' hVp (hcase.resolve_left h₁)
        refine ⟨j,hj.trans (Nat.floor_mono ?_),he⟩
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one.trans hn)) (by positivity)
      · have eq : gridScale g 1 H=V := (max_eq_right (le_of_not_ge small)).symm
        rw [eq] at hgrid
        exact SeparableLogisticFeasibleEntrance.enters D hR hγ rfl rfl hh' hVp (hgrid.resolve_left h₁)
    obtain ⟨j,hj,he⟩ := ent
    let K := ⌈32*c/(h*p.ε)⌉₊
    have htail := SeparableLogisticStableTail.after D hR hγ hε hp hh' he
    change loss D.val ((step D.val (h/p.R^2))^[K] ((step D.val (h/p.R^2))^[j] 0)) ≤ p.ε at htail
    rw [← Function.iterate_add_apply,← hη] at htail
    apply stopped_reaches D.val _ _ htail
    have heps := Real.sq_sqrt hε.le
    have hroot := Real.sqrt_pos.mpr hε
    have hbase := (div_le_iff₀ hroot).mp (show 1/Real.sqrt p.ε ≤ H from le_max_right _ _)
    have hgap : 1 ≤ H^2*p.ε := by
      have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hbase 2
      rwa [one_pow,mul_pow,heps] at hx
    have htailK : 32*c/(h*p.ε) ≤ 32*c*H/V := by
      rw [div_le_div_iff₀ (mul_pos hp hε) hVp]
      dsimp only [h]
      nlinarith only [mul_le_mul_of_nonneg_left hgap (mul_pos hc hVp).le]
    have hsum : (j:ℝ)≤16384*c*(n+H/V) := by
      apply ((Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))).trans
      have eq : h/V^2=H/V := by dsimp only [h]; field_simp
      rw [eq]
    change K+j≤⌈20000*c*(n+H/V)⌉₊
    rw [show K+j=⌈32*c/(h*p.ε)+(j:ℝ)⌉₊ by rw [Nat.ceil_add_natCast (by positivity)]]
    apply Nat.ceil_mono
    apply (add_le_add htailK hsum).trans
    rw [mul_div_assoc]
    nlinarith only [mul_nonneg hc.le (zero_le_one.trans hn),mul_nonneg hc.le (div_nonneg hH.le hVp.le)]

end LongTails.Proofs.SeparableLogisticQuantileHitting
