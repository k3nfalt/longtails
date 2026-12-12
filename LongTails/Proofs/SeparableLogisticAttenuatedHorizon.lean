import LongTails.Proofs.SeparableLogisticFractionalDuration
import LongTails.Proofs.SeparableLogisticWideCalibration
import LongTails.Proofs.SeparableLogisticWeightedHorizon

namespace LongTails.Proofs.SeparableLogisticAttenuatedHorizon

open SeparableLogisticPriority SeparableLogisticControlledTrace SeparableLogisticCutEvolution
open SeparableLogisticChainMass SeparableLogisticGeometricSites SeparableLogisticSampleCounts
open SeparableLogisticActiveLift SeparableLogisticEndpointMap SeparableLogisticFullOrbit
open SeparableLogisticPackedCounts SeparableLogisticReplayRange SeparableLogisticReservoirRoom
open SeparableLogisticHorizonScales SeparableLogisticExecution SeparableLogisticFractionalPower
open SeparableLogisticReservoirTrace (start_energy linear_accuracy)
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace

set_option exponentiation.threshold 5000

variable {k : ℕ}

lemma witness {p : Params} {H h η g : ℝ} (F : Model k)
    (hH : 1 ≤ H) (hh : H ≤ h) (hg : 0 < g) (hg' : g ≤ 1/4096)
    (hhp : 2^16 ≤ h) (hgsc : 2^20 ≤ h*g)
    (hlog : Real.log h ≤ h*g/2048) (hε : p.ε*H≤1) (he : p.ε < Real.log 2)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : h=η*p.R^2)
    (hN : k+1 ≤ (p.n:ℕ)/64)
    (hf : F.s=4*g^2) (hb : F.b=1/2^60) (hw : F.w 0 ≤ h*g/2^40)
    (hM : 2^300*h/H ≤ F.M) (hM' : F.M ≤ 2^303*h/H)
    (hprob : F.π=prob k ((p.n:ℕ)/64))
    (hmass : ∀ i,F.m i=h*(count k p.n (.inl i):ℝ)/p.n)
    (hB : 96+h/2^20/F.w 0 ≤ F.B)
    (X : ℝ) (hX : 0 ≤ X)
    (hroom : 2*F.s*(4*((2*k+1:ℕ):ℝ)/((1/(20*((k:ℝ)+1)))^2*F.b/8)) ≤ X^2)
    (hshift : 4*Real.exp X*F.w 0 ≤ F.π 0*(h/2^20))
    (hcap : ∀ l,4*(F.B*(1+5*(96*F.b))^l.val)*size F.M l ≤ F.m (l,false)/4)
    (hdecay : rad F.B*(1/7:ℝ)^k ≤ 2^31/F.b)
    (hunits : ∀ l,2*F.s*F.w l ≤ F.π l*(F.π 0*(h/2^20))) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^486*g^2*(Real.exp X)^3)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let D := h/2^20
  let z := 1/(20*((k:ℝ)+1))
  have hHp : 0 < H := by linarith
  have hp : 0 < h := hHp.trans_le hh
  have hDp : 0 ≤ D := by dsimp [D]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have wh : 384*F.w 0 ≤ D := by dsimp only [D]; nlinarith only [hw,mul_le_mul_of_nonneg_left hg' hp.le,hp.le]
  have hnπ : (∑ i : Site k,F.π i.1)=1 := by rw [hprob]; exact probability hN
  have hzπ (i : Fin (k+1)) : z ≤ F.π i := by rw [hprob]; exact SeparableLogisticSampleCounts.floor hN i
  have hπ : 1/20 ≤ F.π 0 := by rw [hprob]; simpa using near hN (0 : Fin (k+1))
  have hπ' : F.π 0 ≤ 1 := hnπ ▸ Finset.single_le_sum (f := fun i : Site k => F.π i.1) (fun i _ => (F.hp i.1).le) (Finset.mem_univ (0,true))
  obtain ⟨T,x,hx,halt,move,up,duration⟩ := SeparableLogisticFractionalDuration.duration F D z X hDp hB wh hz hzπ hnπ
    hX hroom hshift hb hdecay hunits (by rw [hprob]; exact far hN)
  have hY : (x 0).Y=SeparableLogisticInitialCharge.start F D := by rw [hx]; rfl
  have masses := (totals F x T D hDp hY wh move halt).2.1
  have hsum : (∑ t ∈ Finset.range T,∑ i,mass F (x (t+1)) i) ≤ 2*D/F.s := by
    rw [le_div_iff₀ F.hs,Finset.sum_comm]
    change F.s*(∑ i,total F x T i) ≤ 2*(F.π 0*D) at masses
    dsimp only [SeparableLogisticChainMass.total] at masses
    nlinarith only [masses,mul_le_mul_of_nonneg_right hπ' hDp]
  have hmmin : 2^300 ≤ F.M := by apply le_trans _ hM; rw [le_div_iff₀ hHp]; exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hfrac := packing hN
  have hcount (i : Group k) : count k p.n i ≤ (p.n:ℕ) := (Finset.single_le_sum (f := count k p.n) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hfrac.2.1
  have hmh (i) : F.m i ≤ h := by
    rw [hmass,div_le_iff₀ (by positivity)]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount (.inl i)) hp.le
  have htarget := SeparableLogisticHaltRange.range F x T D h (h*g/1024) hDp hY move halt hmh
    (by linarith only [hw,hlog,mul_pos hp hg])
  have hTpos : 0 < T := by
    by_contra! z
    obtain rfl : T=0 := by omega
    have h := mul_pos (F.hp 0) (show 0 < D by dsimp only [D]; positivity)
    rw [Nat.cast_zero,mul_zero] at duration
    exact (not_lt_of_ge duration) h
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
    dsimp only [D] at henergy
    have hu : (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ h := up.trans (by nlinarith only [henergy,hw,mul_le_mul_of_nonneg_left hg' hp.le,hp.le])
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
    apply (mul_lt_mul_iff_of_pos_right hHp).mp
    nlinarith only [mul_le_mul_of_nonneg_right hε (show 0≤16*h by positivity),h₁,hp]
  obtain ⟨I,hI⟩ := SeparableLogisticWeightedWitness.realize N hcost η hR hγ hη heps he
    (count k p.n) hfrac.1 hfrac.2.1 (by
      intro i; cases i with
      | inl i => change _=activeFraction k p.n*F.π i.1; rw [hprob]; exact hfrac.2.2.2.2 i
      | inr i => cases i
                 · change (↑(1:ℕ):ℝ)/(p.n:ℝ)=1/(p.n:ℝ); simp
                 · rfl)
  refine ⟨I,fun t ht => hI t (ht.trans ?_)⟩
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (by positivity)]
  have hwl : F.w (Fin.last k)=F.M := by simp [Frame.w,size]
  rw [hwl,hf] at duration
  dsimp only [D] at duration
  have hm := (le_div_iff₀ hHp).mp hM'
  have h₁ := mul_le_mul_of_nonneg_right duration hHp.le
  have hV := pow_nonneg (Real.exp_pos X).le 3
  have h₂ := mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg g)) hV)
  have h₃ := mul_le_mul_of_nonneg_right hπ (mul_nonneg hp.le hHp.le)
  apply le_of_mul_le_mul_right (a := h) _ hp
  nlinarith only [h₁,h₂,h₃,hp,hHp,mul_nonneg (Nat.cast_nonneg T) (mul_nonneg (sq_nonneg g) (mul_nonneg hp.le hV))]

noncomputable def distance (H g : ℝ) := 2^40*g*(1+Real.log H)*Real.sqrt (1+Real.log H)

lemma regular {H g : ℝ} (hH : 1 ≤ H) (hg : 0 < g)
    (hscale : 2^80*g^2*(1+Real.log H) ≤ 1) {k : ℕ} (hk : (k:ℝ) ≤ Real.log H) :
    0 ≤ distance H g ∧ g ≤ 1/4096 ∧ 80*((k:ℝ)+1)*(4*g^2) ≤ 1 ∧
    2*(4*g^2)*(4*((2*k+1:ℕ):ℝ)/((1/(20*((k:ℝ)+1)))^2*(1/2^60)/8)) ≤ (distance H g)^2 := by
  let L := 1+Real.log H
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hH]
  have hLp : 0 < L := by linarith
  have hX : 0 ≤ distance H g := by change 0 ≤ 2^40*g*L*Real.sqrt L; positivity
  have hxs : (distance H g)^2=(2:ℝ)^80*g^2*L^3 := by
    change (2^40*g*L*Real.sqrt L)^2=_
    rw [mul_pow,Real.sq_sqrt hLp.le]; ring
  change (2:ℝ)^80*g^2*L ≤ 1 at hscale
  let l := (k:ℝ)+1
  have hl : 0 < l := by dsimp [l]; positivity
  have hl' : l ≤ L := by dsimp only [l,L]; linarith only [hk]
  have hg2 := mul_le_mul_of_nonneg_left hL (sq_nonneg g)
  have hs := mul_le_mul_of_nonneg_right hl' (sq_nonneg g)
  refine ⟨hX,by nlinarith only [hscale,hg2,sq_nonneg (g-1/4096),hg.le],by change 80*l*(4*g^2) ≤ 1; nlinarith only [hscale,hs],?_⟩
  rw [hxs]; push_cast
  have heq : 2*(4*g^2)*(4*(2*(k:ℝ)+1)/((1/(20*l))^2*(1/2^60)/8))=
      (2^60*102400)*(2*(k:ℝ)+1)*l^2*g^2 := by field_simp; ring
  change 2*(4*g^2)*(4*(2*(k:ℝ)+1)/((1/(20*l))^2*(1/2^60)/8)) ≤ _
  rw [heq]
  have hdiff : (2*(k:ℝ)+1)*l^2 ≤ 2*l^3 := by
    have h₂ : 2*(k:ℝ)+1 ≤ 2*l := by dsimp only [l]; linarith
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg l)]
  have hl3 := pow_le_pow_left₀ hl.le hl' 3
  nlinarith only [mul_le_mul_of_nonneg_right hdiff (sq_nonneg g),mul_le_mul_of_nonneg_right hl3 (sq_nonneg g),
    mul_nonneg (pow_nonneg hLp.le 3) (sq_nonneg g)]

lemma level {h H d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hH : 1 ≤ H) (hh : H ≤ h)
    (hbig : 2^4096 ≤ H^11*d^20) :
    ∃ k : ℕ,∃ M : ℝ,(k:ℝ) ≤ Real.log H ∧ 1 ≤ ((7:ℝ)^k)^4*d^3 ∧
      size M (0 : Fin (k+1))=h*d/2^40 ∧ 2^300*h/H ≤ M ∧ M ≤ 2^303*h/H := by
  have hHp : 0 < H := by linarith
  have hp : 0 < h := hHp.trans_le hh
  have split : H^11*d^20=(H*d)^11*d^9 := by ring
  rw [split] at hbig
  let Z := H*d/2^340
  have hZ : 1 ≤ Z := by
    dsimp only [Z]; rw [le_div_iff₀ (by positivity),one_mul]
    by_contra! small
    have a := pow_lt_pow_left₀ small (by positivity) (by decide : 11 ≠ 0)
    have b : (H*d)^11*d^9 ≤ (H*d)^11 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le hd')
    have c : ((2:ℝ)^340)^11 ≤ 2^4096 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    linarith only [a,b,c,hbig]
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hZ (by norm_num : (1:ℝ)<8)
  have h8 : (0:ℝ)<8^k := by positivity
  have hlog := Real.log_le_log h8 (hk.trans (show Z ≤ H by
    dsimp only [Z]; nlinarith only [mul_le_mul_of_nonneg_left hd' hHp.le,hHp.le]))
  rw [Real.log_pow] at hlog
  have hlog8 : 1 ≤ Real.log 8 := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
  have deep : 1 ≤ ((7:ℝ)^k)^4*d^3 := by
    have hv : H*d ≤ 8^k*2^343 := by
      dsimp only [Z] at hk'; rw [pow_succ (8:ℝ) k,div_lt_iff₀ (by positivity)] at hk'
      linarith only [hk']
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hHp hd).le hv 11) (pow_nonneg hd.le 9)
    have b : ((2:ℝ)^343)^11 ≤ 2^4096 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    have c : 1 ≤ ((8:ℝ)^k)^11*d^9 := by
      apply le_of_mul_le_mul_right (a := ((2:ℝ)^343)^11) _ (by positivity)
      rw [one_mul]
      apply b.trans (hbig.trans (a.trans_eq _))
      rw [mul_pow]; ring
    have e : ((8:ℝ)^k)^11 ≤ ((7:ℝ)^k)^12 := by
      rw [pow_right_comm,pow_right_comm (7:ℝ)]; exact pow_le_pow_left₀ (by positivity) (by norm_num) k
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [one_pow]
    apply c.trans ((mul_le_mul_of_nonneg_right e (by positivity)).trans_eq _)
    ring
  let M := h*d/(2^40*8^k)
  refine ⟨k,M,by nlinarith only [hlog,mul_le_mul_of_nonneg_left hlog8 (Nat.cast_nonneg k)],deep,?_,?_,?_⟩
  · dsimp [M,size]; field_simp
  · dsimp only [M]; rw [div_le_div_iff₀ hHp (by positivity)]
    dsimp only [Z] at hk
    nlinarith only [mul_le_mul_of_nonneg_right hk hp.le]
  · dsimp only [M]; rw [div_le_div_iff₀ (by positivity) hHp]
    dsimp only [Z] at hk'
    rw [pow_succ (8:ℝ) k] at hk'
    nlinarith only [mul_le_mul_of_nonneg_right hk'.le hp.le]

lemma large {p : Params} {H h η g : ℝ} (hH : 1 ≤ H) (hh : H ≤ h) (hg : 0 < g)
    (hscale : 2^80*g^2*(1+Real.log H) ≤ 1)
    (hbig : 2^4096 ≤ H^11*(g/Real.exp (distance H g))^20)
    (hn : 128*(1+Real.log H) ≤ (p.n:ℝ))
    (hε : p.ε*H≤1) (he : p.ε < Real.log 2) (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : h=η*p.R^2) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^486*g^2*(Real.exp (distance H g))^3)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let X := distance H g
  let d := g/Real.exp X
  have hHp : 0 < H := by linarith
  have hp := hHp.trans_le hh
  obtain ⟨hX,hs,_,_⟩ := regular hH hg hscale (k := 0) (by simpa using Real.log_nonneg hH)
  have hg' : g ≤ 1 := by linarith only [hs]
  have hd : 0 < d := div_pos hg (Real.exp_pos X)
  have hd' : d ≤ g := div_le_self hg.le (Real.one_le_exp hX)
  obtain ⟨k,M,hk,hdec,hw,hM,hM'⟩ := level hd (hd'.trans hg') hH hh hbig
  obtain ⟨hN,hfloor⟩ := dimensions hk hn
  obtain ⟨_,hsmall,hs',hroom⟩ := regular hH hg hscale hk
  have hMp : 2^300 ≤ M := (show 2^300 ≤ 2^300*h/H by rw [le_div_iff₀ hHp]; linarith only [hh]).trans hM
  have hD : 0 ≤ h/2^20 := by positivity
  have hw' : size M (0 : Fin (k+1)) ≤ h*g/2^40 := by rw [hw]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hp.le) (by positivity)
  have hhalf : 256*(96*size M (0 : Fin (k+1))+h/2^20) ≤ (h/2)*(((p.n:ℕ)/64):ℕ)/(p.n:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hn' : (p.n:ℝ) ≤ 128*(((p.n:ℕ)/64:ℕ):ℝ) := by exact_mod_cast hfloor
    have hb : 256*(96*size M (0 : Fin (k+1))+h/2^20) ≤ h/256 := by
      linarith only [hw',mul_le_mul_of_nonneg_left hg' hp.le,hp.le]
    nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (p.n:ℝ) by positivity),mul_le_mul_of_nonneg_left hn' hp.le]
  have hcount := hhalf.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show h/2 ≤ h by linarith) (Nat.cast_nonneg _)) (by positivity))
  let frame (a : ℝ) (ha : 0 < a) (hfits : 256*(96*size M (0 : Fin (k+1))+h/2^20) ≤ a*(((p.n:ℕ)/64):ℕ)/(p.n:ℝ)) :=
    SeparableLogisticSampledChain.model a (h/2^20) M (1/2^60) (4*g^2) p.n.pos hN ha hD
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
  obtain ⟨hgsc,hlog⟩ := SeparableLogisticWideShooting.scales (hH.trans hh) hg (by
    have a : d^20 ≤ g^15 := (pow_le_pow_of_le_one hd.le (hd'.trans hg') (by decide : 15 ≤ 20)).trans
      (pow_le_pow_left₀ hd.le hd' 15)
    have b : H^11 ≤ h^14 := (pow_le_pow_right₀ hH (by decide : 11 ≤ 14)).trans (pow_le_pow_left₀ hHp.le hh 14)
    have c : ((2:ℝ)^20)^15 ≤ 2^4096 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    exact c.trans (hbig.trans (mul_le_mul b a (by positivity) (by positivity))))
  have hhp : 2^16 ≤ h := by nlinarith only [hgsc,mul_le_mul_of_nonneg_left hg' hp.le]
  have hterminal : 4*Real.exp X*F.w 0 ≤ F.π 0*(h/2^20) := by
    change 4*Real.exp X*size M (0 : Fin (k+1)) ≤ SeparableLogisticSampleCounts.prob k ((p.n:ℕ)/64) 0*(h/2^20)
    rw [hw]
    have hde : Real.exp X*d=g := by dsimp only [d]; field_simp
    have hpi : 1/20 ≤ SeparableLogisticSampleCounts.prob k ((p.n:ℕ)/64) 0 := by simpa using SeparableLogisticSampleCounts.near hN (0 : Fin (k+1))
    nlinarith only [mul_le_mul_of_nonneg_right hpi hp.le,mul_le_mul_of_nonneg_left hg' hp.le,congrArg (fun z : ℝ => h*z) hde,hp.le]
  apply witness F hH hh hg hsmall hhp hgsc hlog hε he hR hγ hη hN
    rfl rfl hw' hM hM' rfl (fun _ => rfl) le_rfl X hX hroom hterminal hcap
  · change rad (96+h/2^20/size M (0 : Fin (k+1)))*(1/7:ℝ)^k ≤ 2^31/(1/2^60)
    rw [hw,show h/2^20/(h*d/2^40)=2^20/d by field_simp]
    have small : 96+2^20/d ≤ 2^21*(1/d) := by
      rw [mul_one_div,le_div_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']; linarith only [hd',hg']
    have a := rad_le (by positivity : 0 ≤ 96+2^20/d) small
    rw [rad_mul (by norm_num) (by positivity)] at a
    have b : rad (1/d) ≤ 7^k := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
      rw [rad_spec (by positivity),one_div,inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
      linarith only [hdec]
    have c := a.trans (mul_le_mul (rad_linear (by norm_num : (1:ℝ)≤2^21)) b (rad_pos (by positivity)) (by norm_num))
    have e := mul_le_mul_of_nonneg_right c (show 0 ≤ (1/7:ℝ)^k by positivity)
    rw [mul_assoc (2^21:ℝ),← mul_pow] at e; norm_num at e ⊢; linarith only [e]
  · intro i
    apply units (M := M) (s := 4*g^2) hN (by linarith only [hMp]) hD (by positivity)
    have hs : g^2 ≤ 1 := pow_le_one₀ hg.le hg'
    have hcube : g^2*g ≤ 1 := (mul_le_mul hs hg' hg.le zero_le_one).trans_eq (one_mul _)
    nlinarith only [mul_le_mul_of_nonneg_left hw' (sq_nonneg g),mul_le_mul_of_nonneg_right hcube hp.le,hp.le]

lemma hard {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H) (hH : 16 ≤ H)
    (hgap : 2^80*g^2*(1+Real.log H) ≤ 1)
    (hbig : 2^4096 ≤ H^11*(g/Real.exp (distance H g))^20)
    (hn : 128*(1+Real.log H) ≤ (p.n:ℝ)) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^486*g^2*(Real.exp (distance H g))^3)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hH1 : 1 ≤ H := by linarith
  by_cases hh : H ≤ η*p.R^2
  · exact large hH1 hh hg hgap hbig hn (linear_accuracy hH1 hscale) he hR hγ rfl
  obtain ⟨hX,hs,_,_⟩ := regular hH1 hg hgap (k := 0) (by simpa using Real.log_nonneg hH1)
  have hn' : 2 ≤ (p.n:ℕ) := by exact_mod_cast (show (2:ℝ) ≤ p.n by linarith only [hn,Real.log_nonneg hH1])
  obtain ⟨I,hI⟩ := SeparableLogisticShortStep.at_scale P hg (by linarith only [hs]) hR hγ hη
    hH hn' hnH hε he hscale (le_of_not_ge hh)
  refine ⟨I,fun t ht => hI t (ht.trans (Nat.floor_mono ?_))⟩
  apply div_le_div_of_nonneg_left (by linarith) (by positivity)
  have e := one_le_pow₀ (n := 3) (Real.one_le_exp hX)
  nlinarith only [mul_le_mul_of_nonneg_left e (sq_nonneg g),sq_nonneg g]

end LongTails.Proofs.SeparableLogisticAttenuatedHorizon
