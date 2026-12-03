import LongTails.Proofs.SeparableLogisticFractionalDuration
import LongTails.Proofs.SeparableLogisticWideCalibration
import LongTails.Proofs.SeparableLogisticWeightedHorizon
import LongTails.Proofs.SeparableLogisticLiftedInverse
import LongTails.Proofs.SeparableLogisticFiringDistribution
import LongTails.Proofs.SeparableLogisticEmpiricalEmbedding
import LongTails.Proofs.SeparableLogisticWeightedParameters

namespace LongTails.Proofs.SeparableLogisticFractionalWitness

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticChainMass
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticSampleCounts
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticFullOrbit
open LongTails.Proofs.SeparableLogisticPackedCounts
open LongTails.Proofs.SeparableLogisticReplayRange
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace

open LongTails.Proofs.SeparableLogisticReservoirTrace (start_energy)
open LongTails.Proofs.SeparableLogisticFractionalPower

set_option exponentiation.threshold 19000

variable {k : ℕ}

lemma witness {p : Params} {H h η g : ℝ} (F : Model k)
    (hH : 1 ≤ H) (hh : H ≤ h) (hg : 0 < g) (hg' : g ≤ 1/4096)
    (hhp : 2^16 ≤ h) (hgsc : 2^20 ≤ h*g)
    (hlog : Real.log h ≤ h*g/2048) (hε : p.ε*H^2=1) (he : p.ε < Real.log 2)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : h=η*p.R^2)
    (hN : k+1 ≤ (p.n:ℕ)/64) (hd : 2*(k+1)+(2*(k+1))^2+1 ≤ (p.n:ℕ))
    (hf : F.s=4*g^2) (hb : F.b=1/2^768) (hw : F.w 0=h*g/2^40)
    (hM : 2^4000*h/H ≤ F.M) (hM' : F.M ≤ 2^4003*h/H)
    (hprob : F.π=prob k ((p.n:ℕ)/64))
    (hmass : ∀ i,F.m i=h*(count k p.n (.inl i):ℝ)/p.n)
    (hB : 96+h/2^20/F.w 0 ≤ F.B)
    (hroom : 40*(4*((2*k+1:ℕ):ℝ)/((1/(20*((k:ℝ)+1)))^2*F.b/8))*F.s ≤ 1)
    (hcap : ∀ l,4*(F.B*(1+5*(96*F.b))^l.val)*size F.M l ≤ F.m (l,false)/4)
    (hdecay : rad F.B*(1/7:ℝ)^k ≤ 2^31/F.b)
    (hunits : ∀ l,2*F.s*F.w l ≤ F.π l*(F.π 0*(h/2^20))) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^18000*g^2)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let D := h/2^20
  let z := 1/(20*((k:ℝ)+1))
  have hHp : 0 < H := by linarith
  have hp : 0 < h := hHp.trans_le hh
  have hDp : 0 ≤ D := by dsimp [D]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have wh : 384*F.w 0 ≤ D := by rw [hw]; dsimp only [D]; nlinarith only [mul_le_mul_of_nonneg_left hg' hp.le,hp.le]
  have hnπ : (∑ i : Site k,F.π i.1)=1 := by rw [hprob]; exact probability hN
  have hzπ (i : Fin (k+1)) : z ≤ F.π i := by rw [hprob]; exact SeparableLogisticSampleCounts.floor hN i
  have hπ : 1/20 ≤ F.π 0 := by rw [hprob]; simpa using near hN (0 : Fin (k+1))
  have hπ' : F.π 0 ≤ 1 := hnπ ▸ Finset.single_le_sum (f := fun i : Site k => F.π i.1) (fun i _ => (F.hp i.1).le) (Finset.mem_univ (0,true))
  have hrad : rad F.b ≤ 1/2^48 := by
    rw [hb,rad_inv (by positivity)]
    have hroot : rad ((2:ℝ)^768)=(2:ℝ)^48 := by
      rw [rad,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num
    rw [hroot]
  obtain ⟨T,x,hx,halt,move,up,duration⟩ := SeparableLogisticFractionalDuration.duration F D z hDp hB wh hz hzπ hnπ hroom
    (by rw [hb]; norm_num) hrad hdecay hunits (by rw [hprob]; exact far hN)
  have hY : (x 0).Y=SeparableLogisticInitialCharge.start F D := by rw [hx]; rfl
  have masses := (distribution F x T D z hDp hY wh move halt hz hzπ hnπ hroom).2.1
  have hsum : (∑ t ∈ Finset.range T,∑ i,mass F (x (t+1)) i) ≤ 2*D/F.s := by
    rw [le_div_iff₀ F.hs,Finset.sum_comm]
    change F.s*(∑ i,total F x T i) ≤ 2*(F.π 0*D) at masses
    dsimp only [SeparableLogisticChainMass.total] at masses
    nlinarith only [masses,mul_le_mul_of_nonneg_right hπ' hDp]
  have hmmin : 2^4000 ≤ F.M := by apply le_trans _ hM; rw [le_div_iff₀ hHp]; exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hfrac := packing hN
  have hcount (i : Group k) : count k p.n i ≤ (p.n:ℕ) := (Finset.single_le_sum (f := count k p.n) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hfrac.2.1
  have hmh (i) : F.m i ≤ h := by
    rw [hmass,div_le_iff₀ (by positivity)]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount (.inl i)) hp.le
  have htarget := SeparableLogisticHaltRange.range F x T D h (h*g/1024) hDp hY move halt hmh
    (by rw [hw]; linarith only [hlog,mul_pos hp hg])
  have hTpos : 0 < T := by
    have hn := (show 0 < F.π 0*D/(512*(2^52/F.b)^16*F.s*F.w (Fin.last k)) by
      dsimp only [D]; positivity [F.hp 0,F.hb,F.hs,F.wp (Fin.last k)])
    exact_mod_cast hn.trans_le duration
  have hstrong (i : Site k) : 1/8 ≤ score F (x T) i := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ T by omega)] using
      SeparableLogisticStrictHalt.floor F (x (T-1)) (x (T-1+1)) (move _ (by omega)) hcap i
  let B : Batch F := ⟨h,g,activeFraction k p.n,helperFraction k p.n,1/p.n,score F (x T),hp,hg,hg',
    Or.inr ⟨hstrong,by linarith only [hgsc]⟩,hf,by dsimp only [activeFraction]; positivity,
    hfrac.2.2.1,by positivity,hfrac.2.2.2.1,hnπ,fun i => (htarget i).1,fun i => (htarget i).2,by
      intro i; rw [hmass,hprob,mul_div_assoc,hfrac.2.2.2.2 i,mul_assoc]⟩
  obtain ⟨o,ho,hstep⟩ := lift F x T move
  let N : Nominal B T := ⟨x,o,move,ho,fun i => (ho T le_rfl i).symm,hstep,2*D/F.s,hsum,by
    change 8*F.s*(2*D/F.s) ≤ h/256
    rw [show 8*F.s*(2*D/F.s)=16*D by field_simp [F.hs.ne']; ring]; dsimp only [D]; linarith,
    by change 128 ≤ h*g; linarith only [hgsc]⟩
  have hpower : 1 ≤ h^2*g^2 := by
    have hh' := pow_le_pow_left₀ zero_le_one (show 1 ≤ h*g by linarith only [hgsc]) 2
    simpa only [one_pow,mul_pow] using hh'
  have hT : (T:ℝ) ≤ h^3 := by
    have henergy := start_energy F D hDp (x 0) hY hnπ
    rw [hw] at henergy
    dsimp only [D] at henergy
    have hu : (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ h := up.trans (by nlinarith only [henergy,mul_le_mul_of_nonneg_left hg' hp.le,hp.le])
    have hc : 1 ≤ h^2*(F.s*(F.b*F.M/8)) := by
      rw [hb,hf]; nlinarith only [mul_le_mul hpower hmmin (by positivity) (mul_nonneg (sq_nonneg h) (sq_nonneg g)),hpower]
    apply le_of_mul_le_mul_right (a := F.s*(F.b*F.M/8)) _ (by positivity [F.hs,F.hb,F.hM])
    nlinarith only [hu,mul_le_mul_of_nonneg_left hc hp.le]
  have hsbound : 2*D/F.s ≤ h^3 := by
    rw [div_le_iff₀ F.hs,hf]; dsimp only [D]
    nlinarith only [mul_le_mul_of_nonneg_left hpower hp.le,hp.le]
  have hcost := SeparableLogisticWideShooting.fits N hhp (by change 1 ≤ h*g; linarith only [hgsc]) hlog hT hsbound
  have heps : p.ε < F.b*F.M/(16*h) := by
    rw [hb,lt_div_iff₀ (by positivity)]
    have h₁ := (div_le_iff₀ hHp).mp hM
    have h₂ : p.ε=1/H^2 := (eq_div_iff (pow_pos hHp 2).ne').mpr hε
    rw [h₂]; field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hM hHp.le,mul_le_mul_of_nonneg_left hH (mul_nonneg (by linarith [F.hM] : 0 ≤ F.M) hHp.le),h₁,hp]
  obtain ⟨I,hI⟩ := SeparableLogisticWeightedWitness.realize N hcost η hR hγ hη heps he
    (count k p.n) hfrac.1 hfrac.2.1 (by
      intro i; cases i with
      | inl i => change _=activeFraction k p.n*F.π i.1; rw [hprob]; exact hfrac.2.2.2.2 i
      | inr i => cases i
                 · change (↑(1:ℕ):ℝ)/(p.n:ℝ)=1/(p.n:ℝ); simp
                 · rfl) hd
  refine ⟨I,fun t ht => hI t (ht.trans ?_)⟩
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (by positivity)]
  have hwl : F.w (Fin.last k)=F.M := by simp [Frame.w,size]
  rw [hwl,div_le_iff₀ (by positivity [F.hs,F.hM]),hf,hb] at duration
  dsimp only [D] at duration
  have hm := (le_div_iff₀ hHp).mp hM'
  have h₁ := mul_le_mul_of_nonneg_right duration hHp.le
  have h₂ := mul_le_mul_of_nonneg_left hm (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg g))
  have h₃ := mul_le_mul_of_nonneg_right hπ (mul_nonneg hp.le hHp.le)
  apply le_of_mul_le_mul_right (a := h) _ hp
  nlinarith only [h₁,h₂,h₃,hp,hHp,mul_nonneg (Nat.cast_nonneg T) (mul_nonneg (sq_nonneg g) hp.le)]

end LongTails.Proofs.SeparableLogisticFractionalWitness

namespace LongTails.Proofs.SeparableLogisticWideHorizon

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticReservoirRoom
open LongTails.Proofs.SeparableLogisticHorizonScales
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Setups.SeparableLogisticLossGD

open LongTails.Proofs.SeparableLogisticFractionalPower

set_option exponentiation.threshold 19000

lemma large {p : Params} {H h η g : ℝ} (hH : 1 ≤ H) (hh : H ≤ h) (hg : 0 < g) (hg' : g ≤ 1)
    (hbig : (2^4096:ℝ)^14 ≤ H^14*g^15) (hr : 2^800*g^2*(1+Real.log H)^3 ≤ 1)
    (hn : 128*(1+Real.log H)^2 ≤ (p.n:ℝ))
    (hε : p.ε*H^2=1) (he : p.ε < Real.log 2) (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : h=η*p.R^2) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^18000*g^2)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨k,M,hk,hdec,hw,hM,hM'⟩ := SeparableLogisticFractionalLevels.level hg hg' hH hh hbig
  obtain ⟨hN,hfloor,hd⟩ := dimensions hk hn
  obtain ⟨hsmall,hs',hroom⟩ := SeparableLogisticFractionalRoom.regularity hk hg hr
  have hHp : 0 < H := by linarith
  have hp : 0 < h := hHp.trans_le hh
  have hMp : 2^4000 ≤ M := (show 2^4000 ≤ 2^4000*h/H by rw [le_div_iff₀ hHp]; linarith only [hh]).trans hM
  have hD : 0 ≤ h/2^20 := by positivity
  have hhalf : 256*(96*size M (0 : Fin (k+1))+h/2^20) ≤ (h/2)*(((p.n:ℕ)/64):ℕ)/(p.n:ℝ) := by
    rw [hw,le_div_iff₀ (by positivity)]
    have hn' : (p.n:ℝ) ≤ 128*(((p.n:ℕ)/64:ℕ):ℝ) := by exact_mod_cast hfloor
    have H₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg' hp.le) (show 0 ≤ (p.n:ℝ) by positivity)
    nlinarith only [H₁,mul_le_mul_of_nonneg_left hn' hp.le,mul_nonneg hp.le (show 0 ≤ (p.n:ℝ) by positivity)]
  have hcount := hhalf.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show h/2 ≤ h by linarith) (Nat.cast_nonneg _)) (by positivity))
  let frame (a : ℝ) (ha : 0 < a) (hfits : 256*(96*size M (0 : Fin (k+1))+h/2^20) ≤ a*(((p.n:ℕ)/64):ℕ)/(p.n:ℝ)) :=
    SeparableLogisticSampledChain.model a (h/2^20) M (1/2^768) (4*g^2) p.n.pos hN ha hD
      (by norm_num) (by norm_num) (by linarith only [hMp]) (by linarith only [hMp])
      (by norm_num at hMp ⊢; linarith only [hMp]) (by positivity) hs' hfits
  let F := frame h hp hcount
  let A := frame (h/2) (by linarith) hhalf
  have hcap (l : Fin (k+1)) : 4*(F.B*(1+5*(96*F.b))^l.val)*size F.M l ≤ F.m (l,false)/4 := by
    have hcapA := A.capacity l
    change _ ≤ (h/2*(SeparableLogisticLevelWeights.copies k ((p.n:ℕ)/64) l:ℝ)/(p.n:ℝ))/2 at hcapA
    apply hcapA.trans_eq
    change _ = (h*(SeparableLogisticLevelWeights.copies k ((p.n:ℕ)/64) l:ℝ)/(p.n:ℝ))/4
    ring
  obtain ⟨hgsc,hlog⟩ := SeparableLogisticWideShooting.scales (hH.trans hh) hg (SeparableLogisticFractionalLevels.small_scale hH hh hg hbig)
  have hhp : 2^16 ≤ h := by nlinarith only [hgsc,mul_le_mul_of_nonneg_left hg' hp.le]
  apply SeparableLogisticFractionalWitness.witness F hH hh hg hsmall hhp hgsc hlog hε he hR hγ hη hN hd
    rfl rfl hw hM hM' rfl (fun _ => rfl) le_rfl hroom hcap
  · change rad (96+h/2^20/size M (0 : Fin (k+1)))*(1/7:ℝ)^k ≤ 2^31/(1/2^768)
    rw [hw,show h/2^20/(h*g/2^40)=2^20/g by field_simp]
    have hr' : 96+2^20/g ≤ 2^21*(1/g) := by
      rw [mul_one_div,le_div_iff₀ hg,add_mul,div_mul_cancel₀ _ hg.ne']; linarith only [hg']
    have hh' := rad_le (by positivity : 0 ≤ 96+2^20/g) hr'
    rw [rad_mul (by norm_num) (by positivity)] at hh'
    have hd' := rad_le (by positivity) hdec
    have he : rad (((7:ℝ)^k)^16)=(7:ℝ)^k := by
      rw [rad,← Real.rpow_natCast ((7:ℝ)^k) 16,← Real.rpow_mul (by positivity)]; norm_num
    rw [he] at hd'
    have hmax := hh'.trans (mul_le_mul (rad_linear (by norm_num : (1:ℝ)≤2^21)) hd' (rad_pos (by positivity)) (by norm_num))
    have hmul := mul_le_mul_of_nonneg_right hmax (show 0 ≤ (1/7:ℝ)^k by positivity)
    rw [mul_assoc (2^21:ℝ),← mul_pow] at hmul; norm_num at hmul ⊢; linarith only [hmul]
  · intro i
    apply units (M := M) (s := 4*g^2) hN (by linarith only [hMp]) hD (by positivity)
    rw [hw]
    have hs : g^2 ≤ 1 := pow_le_one₀ hg.le hg'
    have hcube : g^2*g ≤ 1 := (mul_le_mul hs hg' hg.le zero_le_one).trans_eq (one_mul _)
    nlinarith only [mul_le_mul_of_nonneg_right hcube hp.le,hp.le]

lemma hard {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H)
    (hbig : (2^4096:ℝ)^14 ≤ H^14*g^15) (hr : 2^800*g^2*(1+Real.log H)^3 ≤ 1)
    (hn : 128*(1+Real.log H)^2 ≤ (p.n:ℝ)) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^18000*g^2)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hn₁ : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hH := hn₁.trans hnH
  have hHp : 0 < H := by linarith
  by_cases hh : H ≤ η*p.R^2
  · exact large hH hh hg hg' hbig hr hn hscale he hR hγ rfl
  have hl := Real.log_nonneg hH
  obtain ⟨hs,_,_⟩ := SeparableLogisticFractionalRoom.regularity (k := 0) (by simpa using hl) hg hr
  obtain ⟨hsc,_⟩ := SeparableLogisticWideShooting.scales hH hg (SeparableLogisticFractionalLevels.small_scale hH le_rfl hg hbig)
  have hp : 16 ≤ H := by nlinarith only [hsc,mul_le_mul_of_nonneg_left hg' hHp.le]
  have hlog : Real.log (1+H/(4096*g^2)) ≤ 1+3*Real.log H := by
    have hh' := pow_le_pow_left₀ zero_le_one (show 1 ≤ H*g by linarith only [hsc]) 2
    rw [one_pow,mul_pow] at hh'
    have hv : H/(4096*g^2) ≤ H^3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_left hh' hHp.le,hHp.le]
    have ht := Real.log_le_log (show 0 < 1+H/(4096*g^2) by positivity)
      (show 1+H/(4096*g^2) ≤ 2*H^3 by linarith only [hv,one_le_pow₀ hH (n := 3)])
    rw [Real.log_mul (by norm_num) (pow_pos hHp 3).ne',Real.log_pow] at ht
    norm_num at ht
    linarith only [ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hsize : 128 ≤ (p.n:ℝ) := by nlinarith only [hn,hl,sq_nonneg (Real.log H)]
  have hn₂ : 2 ≤ (p.n:ℕ) := by exact_mod_cast (show 2 ≤ (p.n:ℝ) by linarith)
  have hroom : 16*(6+Real.log (1+H/(4096*g^2)))*g^2 ≤ (p.n:ℝ)-1 := by
    have hs₂ := pow_le_one₀ hg.le hg' (n := 2)
    have hu := mul_le_mul_of_nonneg_right hlog (sq_nonneg g)
    have hz := mul_le_mul_of_nonneg_right hs₂ hl
    nlinarith only [hn,hu,hz,hs₂,sq_nonneg (Real.log H),hl]
  obtain ⟨I,hI⟩ := SeparableLogisticShortStep.at_scale P hg (by linarith only [hs]) hR hγ hη
    (by linarith only [hp]) hn₂ hnH hε he hscale (le_of_not_ge hh) hroom
  refine ⟨I,fun t ht => hI t (ht.trans (Nat.floor_mono ?_))⟩
  apply div_le_div_of_nonneg_left hHp.le (by positivity)
  nlinarith only [sq_nonneg g]

end LongTails.Proofs.SeparableLogisticWideHorizon

namespace LongTails.Proofs.SeparableLogisticWideHorizon

open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Setups.SeparableLogisticLossGD

lemma first {p : Params} {H g η : ℝ} (I : Instance p) (hg : 0 < g)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H) (hn : 128*(1+Real.log H)^2 ≤ (p.n:ℝ))
    (hr : 2^76*g^2*(1+Real.log H)^3 ≤ 1) (hbig : 2^1024 ≤ H*g^4) :
    ∃ D : Instance p,∀ t ≤ ⌊H/(2^440*g^2)⌋₊,p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  have hH := (show 1 ≤ (p.n:ℝ) by exact_mod_cast p.n.pos).trans hnH
  have hk : (0:ℕ) ≤ Real.log H := by simpa using Real.log_nonneg hH
  have hsmall := (SeparableLogisticReservoirRoom.regularity (k := 0) hk hg hr).1
  exact SeparableLogisticWeightedHorizon.hard I hg (by linarith only [hsmall]) hR hγ hη hε he hscale hnH hbig hr hn

lemma second {p : Params} {H g η : ℝ} (I : Instance p) (hg : 0 < g)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H) (hn : 128*(1+Real.log H)^2 ≤ (p.n:ℝ))
    (hr : 2^800*g^2*(1+Real.log H)^3 ≤ 1) (hbig : 2^4096 ≤ H*g^(15/14:ℝ)) :
    ∃ D : Instance p,∀ t ≤ ⌊H/(2^18000*g^2)⌋₊,p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  have hH := (show 1 ≤ (p.n:ℝ) by exact_mod_cast p.n.pos).trans hnH
  have hk : (0:ℕ) ≤ Real.log H := by simpa using Real.log_nonneg hH
  have hsmall := (SeparableLogisticFractionalRoom.regularity (k := 0) hk hg hr).1
  have hb := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2^4096) hbig 14
  rw [mul_pow,← Real.rpow_natCast (g^(15/14:ℝ)) 14,← Real.rpow_mul hg.le,
    show (15/14:ℝ)*(14:ℕ)=15 by norm_num,show (15:ℝ)=(15:ℕ) by norm_num,Real.rpow_natCast] at hb
  exact hard I hg (by linarith only [hsmall]) hR hγ hη hε he hscale hnH hb hr hn

end LongTails.Proofs.SeparableLogisticWideHorizon
