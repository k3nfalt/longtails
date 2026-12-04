import LongTails.Proofs.SeparableLogisticFineProfile

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticAttenuatedHorizon
open LongTails.Proofs.SeparableLogisticFineProfile

namespace LongTails.Proofs.SeparableLogisticBalancedHorizon

set_option exponentiation.threshold 32768

lemma balanced {p : Params} {g H Z η : ℝ} (P : Instance p) (hg : 0<g) (hg' : g≤1)
    (hR : 0<p.R) (hγ : p.R*g=p.γ) (hη : 0<η) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H) (hZ : H≤Z) (hZ' : Z≤H^2)
    (hn : 128*(1+Real.log Z)≤(p.n:ℝ)) (hcap : 81*2^78*(1+Real.log Z)≤1/g^2) (t : ℕ) :
    let X := distance Z g
    t ≤ ⌊min (H^2/Z) (Z/Real.exp (3*max 0 (X-4)))/(2^18000*g^2)⌋₊ →
    ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let X := distance Z g
  let E := Real.exp (3*max 0 (X-4))
  let M := min (H^2/Z) (Z/E)
  have hH₁ := (show 1≤(p.n:ℝ) by exact_mod_cast p.n.pos).trans hnH
  have hp : 0<H := by linarith only [hH₁]
  have hzp := hp.trans_le hZ
  have hlog := Real.log_le_log hp hZ
  have hn' : 128*(1+Real.log H)≤(p.n:ℝ) := by linarith only [hlog,hn]
  have hm : M≤H := (min_le_left _ _).trans ((div_le_iff₀ hzp).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hZ hp.le]))
  dsimp only
  intro ht
  change t≤⌊M/(2^18000*g^2)⌋₊ at ht
  by_cases hH : 2^16384≤H
  · by_cases hmain : 2^76*(1+Real.log H)^3 ≤ 1/g^2
    · obtain ⟨I,hI⟩ := dense P hg hg' hR hγ hη hε he hscale hnH hn' hH hmain
      exact ⟨I,hI t (ht.trans (Nat.floor_mono (div_le_div_of_nonneg_right hm (by positivity))))⟩
    have hinv : (1/g^2)*g^2=1 := by field_simp
    have hweak : 1/g^2<2^76*(1+Real.log Z)^3 := (lt_of_not_ge hmain).trans_le (by
      gcongr
      linarith only [Real.log_nonneg hH₁])
    have hbig := attenuation_room hg (by positivity) hinv rfl (hH.trans hZ) hcap (X:=X) rfl hweak
    by_cases hlarge : Z≤η*p.R^2
    · have hlinear : p.ε*Z≤1 := (mul_le_mul_of_nonneg_left hZ' hε.le).trans hscale.le
      obtain ⟨I,hI⟩ := large (hH₁.trans hZ) hlarge hg hg' hbig hn hlinear he hR hγ rfl
      refine ⟨I,hI t (ht.trans (Nat.floor_mono ?_))⟩
      calc
        M/(2^18000*g^2) ≤ (Z/E)/(2^18000*g^2) :=
          div_le_div₀ (by positivity [E]) (min_le_right _ _) (by positivity) le_rfl
        _ = Z/(2^18000*g^2*E) := by ring
        _ ≤ Z/(2^440*g^2*(Real.exp X)^3) := by
          apply div_le_div_of_nonneg_left hzp.le (by positivity)
          have hh := mul_le_mul_of_nonneg_right (attenuated_discount (X:=X)) (sq_nonneg g)
          dsimp only [E]; linarith only [hh]
    · have hZ₁ := hH₁.trans hZ
      have hs := (regular hZ₁ hg hg' hbig (k:=0) (by simpa using Real.log_nonneg hZ₁)).2.1
      have h16 : 16≤H := by linarith only [hH]
      have h8 : g≤1/8 := by linarith only [hs]
      have hn₂ : 2≤(p.n:ℕ) := by exact_mod_cast (show (2:ℝ)≤p.n by linarith only [hn',Real.log_nonneg hH₁])
      obtain ⟨I,hI⟩ := SeparableLogisticShortStep.below P hg h8 hR hγ hη h16 hn₂ hnH hε he hscale
        hZ (le_of_not_ge hlarge) (SeparableLogisticTimerParameters.short_room h16 hg h8 hn')
      refine ⟨I,hI t (ht.trans (Nat.floor_mono ?_))⟩
      calc
        M/(2^18000*g^2) ≤ (H^2/Z)/(4096*g^2) := div_le_div₀ (by positivity)
          (min_le_left _ _) (by positivity) (by nlinarith only [sq_nonneg g] : 4096*g^2≤2^18000*g^2)
        _ = _ := by ring
  · apply small_at P hg hR hγ hη hε he hscale hnH hn' (le_of_not_ge hH) t
    exact ht.trans (Nat.floor_mono (div_le_div₀ hp.le hm (by positivity) le_rfl))

lemma proxy {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hscale : p.ε*H^2=1) (hH : 0 < H)
    (t : ℕ) :
    let c := 1/g^2
    let cap := Real.exp (min ((p.n:ℝ)/128) (c/(81*2^78))-1)
    let Y := min H cap
    let X := SeparableLogisticAttenuatedHorizon.distance Y g
    let Z := min cap (min (Y^2) (Y*Real.exp (3*max 0 (X-4)/2)))
    let X' := SeparableLogisticAttenuatedHorizon.distance Z g
    (p.n:ℝ) ≤ Y → t ≤ ⌊c*min (Y^2/Z) (Z/Real.exp (3*max 0 (X'-4)))/2^18000⌋₊ →
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let c := 1/g^2
  let cap := Real.exp (min ((p.n:ℝ)/128) (c/(81*2^78))-1)
  let Y := min H cap
  let X := SeparableLogisticAttenuatedHorizon.distance Y g
  let Z := min cap (min (Y^2) (Y*Real.exp (3*max 0 (X-4)/2)))
  let E := Real.exp (3*max 0 (SeparableLogisticAttenuatedHorizon.distance Z g-4))
  dsimp only
  intro hn ht
  change (p.n:ℝ) ≤ Y at hn
  change t ≤ ⌊c*min (Y^2/Z) (Z/E)/2^18000⌋₊ at ht
  have hy₁ := (show 1 ≤ (p.n:ℝ) by exact_mod_cast p.n.pos).trans hn
  have hy : 0 < Y := by linarith only [hy₁]
  have hYZ : Y≤Z := le_min (min_le_right _ _) (le_min (by nlinarith only [mul_le_mul_of_nonneg_left hy₁ hy.le])
    (le_mul_of_one_le_right hy.le (Real.one_le_exp (div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (by norm_num)))))
  have hZ' : Z≤Y^2 := (min_le_right _ _).trans (min_le_left _ _)
  have hlog := (Real.log_le_iff_le_exp (hy.trans_le hYZ)).mpr (show Z≤cap from min_le_left _ _)
  have hN : 128*(1+Real.log Z) ≤ (p.n:ℝ) := by linarith only [hlog,min_le_left ((p.n:ℝ)/128) (c/(81*2^78))]
  have hC : 81*2^78*(1+Real.log Z) ≤ c := by linarith only [hlog,min_le_right ((p.n:ℝ)/128) (c/(81*2^78))]
  have hsize : 128 ≤ Y := by linarith only [Real.log_nonneg (hy₁.trans hYZ),hN,hn]
  have hYH : Y ≤ H := min_le_left _ _
  have hε : p.ε=1/H^2 := (eq_div_iff (sq_pos_of_pos hH).ne').mpr hscale
  have he : p.ε ≤ 1/Y^2 := hε ▸ one_div_le_one_div_of_le (sq_pos_of_pos hy) (pow_le_pow_left₀ hy.le hYH 2)
  have hlow : 1/Y^2 < Real.log 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hy)]
    nlinarith only [mul_le_mul Real.log_two_gt_d9.le (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤128) hsize 2)
      (by positivity) (show 0 ≤ Real.log 2 by positivity),Real.log_two_gt_d9]
  let P' : Instance {p with ε := 1/Y^2} := ⟨retarget P.val _,P.property⟩
  obtain ⟨I,hI⟩ := balanced P' hg hg' hR hγ hη (by change 0<1/Y^2; positivity) hlow
    (show 1/Y^2*Y^2=1 by field_simp) hn hYZ hZ' hN hC t (by
      change t≤⌊min (Y^2/Z) (Z/E)/(2^18000*g^2)⌋₊
      apply ht.trans
      apply Nat.floor_mono
      dsimp only [c]; ring_nf; rfl)
  exact transfer he I hI

end LongTails.Proofs.SeparableLogisticBalancedHorizon
