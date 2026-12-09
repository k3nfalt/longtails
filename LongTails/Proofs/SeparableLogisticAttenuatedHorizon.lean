import LongTails.Proofs.SeparableLogisticWeightedHorizon
import LongTails.Proofs.SeparableLogisticTimerScales

namespace LongTails.Proofs.SeparableLogisticAttenuatedHorizon

open SeparableLogisticPriority SeparableLogisticGeometricSites SeparableLogisticControlledTrace
open SeparableLogisticCutEvolution SeparableLogisticReservoirRoom SeparableLogisticHorizonScales
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

set_option exponentiation.threshold 2048

noncomputable def distance (H g : ℝ) := 2^40*g*(1+Real.log H)*Real.sqrt (1+Real.log H)

lemma regular {H g : ℝ} (hH : 1 ≤ H) (hg : 0 < g) (hg' : g ≤ 1)
    (hbig : 2^1024 ≤ H*(g/Real.exp (distance H g))^4) {k : ℕ} (hk : (k:ℝ) ≤ Real.log H) :
    0 ≤ distance H g ∧ g ≤ 1/4096 ∧ 80*((k:ℝ)+1)*(4*g^2) ≤ 1 ∧
    2*(4*g^2)*(4*((2*k+1:ℕ):ℝ)/((1/(20*((k:ℝ)+1)))^2*(1/2^50)/8)) ≤ (distance H g)^2 := by
  let L := 1+Real.log H
  have hHp : 0 < H := by linarith only [hH]
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hH]
  have hLp : 0 < L := by linarith
  let X := distance H g
  have hX : 0 ≤ X := by change 0 ≤ 2^40*g*L*Real.sqrt L; positivity
  have he := Real.one_le_exp hX
  let d := g/Real.exp X
  have hd : 0 < d := div_pos hg (Real.exp_pos _)
  have hd' : d ≤ g := div_le_self hg.le he
  have hd1 : d ≤ 1 := hd'.trans hg'
  have hd4 : d^4 ≤ d := by simpa only [pow_succ d 3,one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hd.le hd1 (n := 3)) hd.le
  have hh : 1 ≤ H*d := by change 2^1024 ≤ H*d^4 at hbig; linarith only [hbig,mul_le_mul_of_nonneg_left hd4 hHp.le]
  change 1 ≤ H*(g/Real.exp X) at hh
  rw [←mul_div_assoc,le_div_iff₀ (Real.exp_pos X),one_mul] at hh
  have hXL := (Real.le_log_iff_exp_le hHp).mpr (hh.trans (mul_le_of_le_one_right hHp.le hg'))
  have hxs : X^2=(2:ℝ)^80*g^2*L^3 := by
    change (2^40*g*L*Real.sqrt L)^2=_
    rw [mul_pow,Real.sq_sqrt hLp.le]; ring
  have hscale : (2:ℝ)^80*g^2*L ≤ 1 := by
    apply le_of_mul_le_mul_right (a := L^2) _ (sq_pos_of_pos hLp)
    have hh := pow_le_pow_left₀ hX (show X ≤ L by dsimp only [L]; linarith only [hXL]) 2
    rw [hxs] at hh
    nlinarith only [hh]
  let l := (k:ℝ)+1
  have hl : 0 < l := by dsimp [l]; positivity
  have hl' : l ≤ L := by dsimp only [l,L]; linarith only [hk]
  have hg2 := mul_le_mul_of_nonneg_left hL (sq_nonneg g)
  have hs := mul_le_mul_of_nonneg_right hl' (sq_nonneg g)
  refine ⟨hX,by nlinarith only [hscale,hg2,sq_nonneg (g-1/4096),hg.le],by change 80*l*(4*g^2) ≤ 1; nlinarith only [hscale,hs],?_⟩
  change _ ≤ X^2; rw [hxs]; push_cast
  have heq : 2*(4*g^2)*(4*(2*(k:ℝ)+1)/((1/(20*l))^2*(1/2^50)/8))=
      (2^50*102400)*(2*(k:ℝ)+1)*l^2*g^2 := by field_simp; ring
  change 2*(4*g^2)*(4*(2*(k:ℝ)+1)/((1/(20*l))^2*(1/2^50)/8)) ≤ _
  rw [heq]
  have hdiff : (2*(k:ℝ)+1)*l^2 ≤ 2*l^3 := by
    have h₂ : 2*(k:ℝ)+1 ≤ 2*l := by dsimp only [l]; linarith
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg l)]
  have hl3 := pow_le_pow_left₀ hl.le hl' 3
  nlinarith only [mul_le_mul_of_nonneg_right hdiff (sq_nonneg g),mul_le_mul_of_nonneg_right hl3 (sq_nonneg g),
    mul_nonneg (pow_nonneg hLp.le 3) (sq_nonneg g)]

lemma large {p : Params} {H h η g : ℝ} (hH : 1 ≤ H) (hh : H ≤ h) (hg : 0 < g) (hg' : g ≤ 1)
    (hbig : 2^1024 ≤ H*(g/Real.exp (distance H g))^4)
    (hn : 128*(1+Real.log H) ≤ (p.n:ℝ))
    (hε : p.ε*H≤1) (he : p.ε < Real.log 2) (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : h=η*p.R^2) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^440*g^2*(Real.exp (distance H g))^3)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let X := distance H g
  let d := g/Real.exp X
  have hHp : 0 < H := by linarith
  have hp := hHp.trans_le hh
  have hX := (regular hH hg hg' hbig (k := 0) (by simpa using Real.log_nonneg hH)).1
  have hd : 0 < d := div_pos hg (Real.exp_pos X)
  have hd' : d ≤ g := div_le_self hg.le (Real.one_le_exp hX)
  obtain ⟨k,M,hk,hdec,hw,hM,hM'⟩ := level hd (hd'.trans hg') hH hh hbig
  obtain ⟨hN,hfloor⟩ := dimensions hk hn
  obtain ⟨_,hsmall,hs',hroom⟩ := regular hH hg hg' hbig hk
  have hMp : 2^300 ≤ M := (show 2^300 ≤ 2^300*h/H by rw [le_div_iff₀ hHp]; linarith only [hh]).trans hM
  have hD : 0 ≤ h/2^20 := by positivity
  have hw' : size M (0 : Fin (k+1)) ≤ h*g/2^40 := by rw [hw]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hp.le) (by positivity)
  have hcount : 256*(96*size M (0 : Fin (k+1))+h/2^20) ≤ h*(((p.n:ℕ)/64):ℕ)/(p.n:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hn' : (p.n:ℝ) ≤ 128*(((p.n:ℕ)/64:ℕ):ℝ) := by exact_mod_cast hfloor
    have ha := mul_le_mul_of_nonneg_left hg' hp.le
    have hb : 256*(96*size M (0 : Fin (k+1))+h/2^20) ≤ h/128 := by linarith only [hw',ha,hp.le]
    nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (p.n:ℝ) by positivity),mul_le_mul_of_nonneg_left hn' hp.le]
  let F := SeparableLogisticSampledChain.model h (h/2^20) M (1/2^50) (4*g^2) p.n.pos hN hp hD
    (by norm_num) (by norm_num) (by linarith only [hMp]) (by linarith only [hMp])
    (by norm_num at hMp ⊢; linarith only [hMp]) (by positivity) hs' hcount
  have hbg : 2^1024 ≤ H*g^4 := hbig.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd' 4) hHp.le)
  obtain ⟨hraw,hsc,hgsc,hlog⟩ := SeparableLogisticUniformShooting.scales hg hg' hp
    (hbg.trans (mul_le_mul_of_nonneg_right hh (by positivity)))
  have hterminal : 4*Real.exp X*F.w 0 ≤ F.π 0*(h/2^20) := by
    change 4*Real.exp X*size M (0 : Fin (k+1)) ≤ SeparableLogisticSampleCounts.prob k ((p.n:ℕ)/64) 0*(h/2^20)
    rw [hw]
    have hde : Real.exp X*d=g := by dsimp only [d]; field_simp
    have hpi : 1/20 ≤ SeparableLogisticSampleCounts.prob k ((p.n:ℕ)/64) 0 := by simpa using SeparableLogisticSampleCounts.near hN (0 : Fin (k+1))
    nlinarith only [mul_le_mul_of_nonneg_right hpi hp.le,mul_le_mul_of_nonneg_left hg' hp.le,congrArg (fun z : ℝ => h*z) hde,hp.le]
  apply SeparableLogisticReservoirTrace.scaledWitness F hH hh hg hsmall hraw hsc hgsc hlog hε he hR hγ hη hN
    rfl rfl hw' hM hM' rfl (fun _ => rfl) le_rfl X hX (Or.inr ⟨hroom,hterminal⟩)
  · change (96+h/2^20/size M (0 : Fin (k+1)))*(1/2:ℝ)^k ≤ 2^31/(1/2^50)
    rw [hw,show h/2^20/(h*d/2^40)=2^20/d by field_simp]
    have hb := mul_le_mul_of_nonneg_left hdec (show 0 ≤ 96+2^20/d by positivity)
    have heq : (96+2^20/d)*d=96*d+2^20 := by field_simp
    rw [heq] at hb; linarith only [hb,hd',hg']
  · intro i
    apply units (M := M) (s := 4*g^2) hN (by linarith only [hMp]) hD (by positivity)
    have hs : g^2 ≤ 1 := pow_le_one₀ hg.le hg'
    have hcube : g^2*g ≤ 1 := (mul_le_mul hs hg' hg.le zero_le_one).trans_eq (one_mul _)
    nlinarith only [mul_le_mul_of_nonneg_left hw' (sq_nonneg g),mul_le_mul_of_nonneg_right hcube hp.le,hp.le]

lemma hard {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H)
    (hbig : 2^1024 ≤ H*(g/Real.exp (distance H g))^4)
    (hn : 128*(1+Real.log H) ≤ (p.n:ℝ)) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^440*g^2*(Real.exp (distance H g))^3)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hn₁ : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hH := hn₁.trans hnH
  have hHp : 0 < H := by linarith
  by_cases hh : H ≤ η*p.R^2
  · exact large hH hh hg hg' hbig hn (SeparableLogisticReservoirTrace.linear_accuracy hH hscale) he hR hγ rfl
  obtain ⟨hX,hs,_,_⟩ := regular hH hg hg' hbig (k := 0) (by simpa using Real.log_nonneg hH)
  have hd : 0 ≤ g/Real.exp (distance H g) := by positivity
  have hsmall : g/Real.exp (distance H g) ≤ 1 := (div_le_self hg.le (Real.one_le_exp hX)).trans hg'
  have hH' : 16 ≤ H := by linarith only [hbig,mul_le_mul_of_nonneg_left (pow_le_one₀ hd hsmall (n := 4)) hHp.le]
  have hn' : 2 ≤ (p.n:ℕ) := by exact_mod_cast (show (2:ℝ) ≤ p.n by nlinarith only [hn,Real.log_nonneg hH,sq_nonneg (Real.log H)])
  have hg8 : g ≤ 1/8 := by linarith only [hs]
  have hroom := SeparableLogisticTimerParameters.short_room hH' hg hg8 hn
  obtain ⟨I,hI⟩ := SeparableLogisticShortStep.at_scale P hg hg8 hR hγ hη hH' hn' hnH hε he hscale (le_of_not_ge hh) hroom
  refine ⟨I,fun t ht => hI t (ht.trans (Nat.floor_mono ?_))⟩
  apply div_le_div_of_nonneg_left hHp.le (by positivity)
  have hE := one_le_pow₀ (Real.one_le_exp hX) (n := 3)
  nlinarith only [mul_le_mul_of_nonneg_right hE (sq_nonneg g),sq_nonneg g]

end LongTails.Proofs.SeparableLogisticAttenuatedHorizon
