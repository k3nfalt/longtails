import LongTails.Proofs.SeparableLogisticAttenuatedDuration
import LongTails.Proofs.SeparableLogisticLiftedInverse
import LongTails.Proofs.SeparableLogisticFiringDistribution
import LongTails.Proofs.SeparableLogisticEmpiricalEmbedding
import LongTails.Proofs.SeparableLogisticWeightedParameters
import LongTails.Proofs.SeparableLogisticPolynomialModerate

namespace LongTails.Proofs.SeparableLogisticReservoirTrace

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

set_option exponentiation.threshold 2048

variable {k : ℕ}

lemma start_energy (F : Model k) (D : ℝ) (hD : 0 ≤ D) (v : Node F)
    (hv : v.Y=SeparableLogisticInitialCharge.start F D) (hπ : (∑ i : Site k,F.π i.1)=1) :
    energy F v ≤ D+F.w 0 := by
  have hw (i : Fin (k+1)) : F.w i ≤ F.w 0 := by
    rw [Frame.w,compare_size F.M 0 i (Fin.zero_le _)]
    exact le_mul_of_one_le_right (F.wp _).le (one_le_pow₀ (by norm_num))
  calc
    _ ≤ ∑ i : Site k,F.π i.1*(D+F.w 0) := by
      apply Finset.sum_le_sum; intro i _
      apply mul_le_mul_of_nonneg_left _ (F.hp _).le
      rw [hv,SeparableLogisticInitialCharge.start]
      have hh := mul_le_mul_of_nonneg_right (show F.b ≤ 1 by linarith [F.small]) (F.wp i.1).le
      split <;> linarith [hw i.1,F.wp i.1]
    _ = _ := by rw [← Finset.sum_mul,hπ,one_mul]

lemma linear_accuracy {ε H : ℝ} (hH : 1≤H) (hε : ε*H^2=1) : ε*H≤1 := by
  have hp : 0<H := by linarith
  apply (mul_le_mul_iff_of_pos_right hp).mp
  nlinarith only [hε,hH]

lemma scaledWitness {p : Params} {H h η g : ℝ} (F : Model k)
    (hH : 1 ≤ H) (hh : H ≤ h) (hg : 0 < g) (hg' : g ≤ 1/4096)
    (hhp : 2^128 ≤ h) (hsc : 2^24 ≤ h*g^2) (hgsc : 2^24 ≤ h*g)
    (hlog : Real.log h ≤ h*g/2048) (hε : p.ε*H≤1) (he : p.ε < Real.log 2)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : h=η*p.R^2)
    (hN : k+1 ≤ (p.n:ℕ)/64)
    (hf : F.s=4*g^2) (hb : F.b=1/2^50) (hw : F.w 0 ≤ h*g/2^40)
    (hM : 2^300*h/H ≤ F.M) (hM' : F.M ≤ 2^303*h/H)
    (hprob : F.π=prob k ((p.n:ℕ)/64))
    (hmass : ∀ i,F.m i=h*(count k p.n (.inl i):ℝ)/p.n)
    (hB : 96+h/2^20/F.w 0 ≤ F.B)
    (X : ℝ) (hX : 0 ≤ X)
    (hroom : (X=0 ∧ 40*(4*((2*k+1:ℕ):ℝ)/((1/(20*((k:ℝ)+1)))^2*F.b/8))*F.s ≤ 1) ∨
      (2*F.s*(4*((2*k+1:ℕ):ℝ)/((1/(20*((k:ℝ)+1)))^2*F.b/8)) ≤ X^2 ∧
        4*Real.exp X*F.w 0 ≤ F.π 0*(h/2^20)))
    (hdecay : F.B*(1/2:ℝ)^k ≤ 2^31/F.b)
    (hunits : ∀ l,2*F.s*F.w l ≤ F.π l*(F.π 0*(h/2^20))) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^440*g^2*(Real.exp X)^3)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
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
  have htail : 1/20 ≤ F.π (Fin.last k) := by rw [hprob]; exact far hN
  obtain ⟨T,x,hx,halt,move,up,duration⟩ : ∃ T : ℕ,∃ x : ℕ → Node F,
      x 0=SeparableLogisticInitialCharge.initial F D hDp hB ∧ (¬∃ i,eligible F.w (x T).Y i) ∧
      (∀ t < T,Move F (x t) (x (t+1))) ∧ (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ energy F (x 0) ∧
      (F.b*(F.π 0*D))/(2^51*F.s*F.w (Fin.last k)*(Real.exp X)^3) ≤ T := by
    rcases hroom with ⟨rfl,hr⟩|⟨hr,hs⟩
    · simpa only [Real.exp_zero,one_pow,mul_one] using SeparableLogisticNominalHorizon.duration F D z hDp hB wh hz hzπ hnπ hr
        (by rw [hb]; norm_num) hdecay hunits htail
    · exact SeparableLogisticAttenuatedDuration.duration F D z X hDp hB wh hz hzπ hnπ hX hr hs
        (by rw [hb]; norm_num) hdecay hunits htail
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
  let B : Batch F := ⟨h,g,activeFraction k p.n,helperFraction k p.n,1/p.n,score F (x T),hp,hg,hg',
    Or.inl ((div_le_iff₀ hp).mpr (by nlinarith only [hsc])),hf,by dsimp only [activeFraction]; positivity,
    hfrac.2.2.1,by positivity,hfrac.2.2.2.1,hnπ,fun i => (htarget i).1,fun i => (htarget i).2,by
      intro i; rw [hmass,hprob,mul_div_assoc,hfrac.2.2.2.2 i,mul_assoc]⟩
  obtain ⟨o,ho,hstep⟩ := lift F x T move
  let N : Nominal B T := ⟨x,o,move,ho,fun i => (ho T le_rfl i).symm,hstep,2*D/F.s,hsum,by
    change 8*F.s*(2*D/F.s) ≤ h/256
    rw [show 8*F.s*(2*D/F.s)=16*D by field_simp [F.hs.ne']; ring]; dsimp only [D]; linarith,
    by change 128 ≤ h*g; linarith only [hgsc]⟩
  have hT : (T:ℝ) ≤ h^2 := by
    have henergy := start_energy F D hDp (x 0) hY hnπ
    dsimp only [D] at henergy
    have hu : (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ h := up.trans (by nlinarith only [henergy,hw,mul_le_mul_of_nonneg_left hg' hp.le,hp.le])
    have hc : 1 ≤ h*(F.s*(F.b*F.M/8)) := by
      rw [hb,hf]; nlinarith only [mul_le_mul hsc hmmin (by positivity) (mul_nonneg hp.le (sq_nonneg g)),hsc]
    apply le_of_mul_le_mul_right (a := F.s*(F.b*F.M/8)) _ (by positivity [F.hs,F.hb,F.hM])
    nlinarith only [hu,mul_le_mul_of_nonneg_left hc hp.le]
  have hsbound : 2*D/F.s ≤ h^2 := by
    rw [div_le_iff₀ F.hs,hf]; dsimp only [D]
    nlinarith only [mul_le_mul_of_nonneg_left hsc hp.le]
  have hcost := SeparableLogisticUniformShooting.fits N hhp (by change 1 ≤ h*g^2; linarith only [hsc]) hT hsbound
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
  rw [hwl,div_le_iff₀ (by positivity [F.hs,F.hM]),hf,hb] at duration
  dsimp only [D] at duration
  have hm := (le_div_iff₀ hHp).mp hM'
  have h₁ := mul_le_mul_of_nonneg_right duration hHp.le
  have hV := pow_nonneg (Real.exp_pos X).le 3
  have h₂ := mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg g)) hV)
  have h₃ := mul_le_mul_of_nonneg_right hπ (mul_nonneg hp.le hHp.le)
  apply le_of_mul_le_mul_right (a := h) _ hp
  nlinarith only [h₁,h₂,h₃,hp,hHp,mul_nonneg (Nat.cast_nonneg T) (mul_nonneg (sq_nonneg g) (mul_nonneg hp.le hV))]

lemma witness {p : Params} {H h η g : ℝ} (F : Model k)
    (hH : 1 ≤ H) (hh : H ≤ h) (hg : 0 < g) (hg' : g ≤ 1/4096)
    (hhp : 2^128 ≤ h) (hsc : 2^24 ≤ h*g^2) (hgsc : 2^24 ≤ h*g)
    (hlog : Real.log h ≤ h*g/2048) (hε : p.ε*H^2=1) (he : p.ε < Real.log 2)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : h=η*p.R^2)
    (hN : k+1 ≤ (p.n:ℕ)/64)
    (hf : F.s=4*g^2) (hb : F.b=1/2^50) (hw : F.w 0=h*g/2^40)
    (hM : 2^300*h/H ≤ F.M) (hM' : F.M ≤ 2^303*h/H)
    (hprob : F.π=prob k ((p.n:ℕ)/64))
    (hmass : ∀ i,F.m i=h*(count k p.n (.inl i):ℝ)/p.n)
    (hB : 96+h/2^20/F.w 0 ≤ F.B)
    (hroom : 40*(4*((2*k+1:ℕ):ℝ)/((1/(20*((k:ℝ)+1)))^2*F.b/8))*F.s ≤ 1)
    (hdecay : F.B*(1/2:ℝ)^k ≤ 2^31/F.b)
    (hunits : ∀ l,2*F.s*F.w l ≤ F.π l*(F.π 0*(h/2^20))) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^440*g^2)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  simpa only [Real.exp_zero,one_pow,mul_one] using scaledWitness F hH hh hg hg' hhp hsc hgsc hlog (linear_accuracy hH hε) he hR hγ hη
    hN hf hb hw.le hM hM' hprob hmass hB 0 le_rfl (Or.inl ⟨rfl,hroom⟩) hdecay hunits

end LongTails.Proofs.SeparableLogisticReservoirTrace

namespace LongTails.Proofs.SeparableLogisticShortStep

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticTwoTypeHorizon
open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticRareScalar
open LongTails.Proofs.SeparableLogisticActiveData

open LongTails.Proofs.SeparableLogisticModerateHorizon

lemma orthogonal {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ)) {g b B : ℝ}
    (hg : 0 < g) (hb : 0 < b) (hgb : g ≤ b) (hunit : g^2+b^2=1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hX : B*g^2 ≤ 1) (T : ℕ) (hT : ((p.n : ℝ)*p.ε)*(4+16*T*(B*g^2)) < 1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let s := g^2/b
  have hs : 0 < s := by dsimp [s]; positivity
  have hsg : s ≤ g := by
    dsimp only [s]; rw [div_le_iff₀ hb]; nlinarith [mul_le_mul_of_nonneg_left hgb hg.le]
  have hc : g^2-b*s=0 := by dsimp only [s]; field_simp; ring
  let d := g^2+s^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 2*g^2 := by dsimp only [d]; nlinarith [pow_le_pow_left₀ hs.le hsg 2]
  apply of_term hk hn hg hb hs (hsg.trans hgb) hunit hR hγ he T
  dsimp only
  rw [hc]; simp only [mul_zero,zero_add,add_zero,zero_mul]
  let A := B*k/2
  let Z := B*d/2
  let q := coeff B A Z 0 d k
  let f := fun t => Z+d*(q t).2

  have hh := mul_le_mul_of_nonneg_left hd' hB.le
  have hBd : B*d ≤ 2 := by linarith
  have he₁ : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]
  have hinc : Real.exp (B*d)-1 ≤ 16*(B*g^2) := by
    let z := B*d/2
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hz' : z ≤ 1 := by dsimp only [z]; linarith
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (2:ℝ)) (sub_nonneg.mpr hz') hz
      (show 1-z+z=1 by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
    have hz2 : z*2=B*d := by dsimp only [z]; ring
    rw [hz2] at h
    have hm := mul_le_mul_of_nonneg_left he₁ hz
    dsimp only [z] at h hm
    nlinarith only [h,hm,hh,mul_nonneg hB.le (sq_nonneg g)]
  have hcost (t : ℕ) : Real.exp (f t) ≤ 3+16*(t:ℝ)*(B*g^2) := by
    induction t with
    | zero =>
      change Real.exp (Z+d*0) ≤ _
      have hZ : Z ≤ 1 := by dsimp only [Z]; linarith
      simpa using (Real.exp_le_exp.mpr hZ).trans Real.exp_one_lt_three.le
    | succ t ih =>
      have hs' : f (t+1)=f t+B*d*Real.sigmoid (-(f t)) := by
        dsimp only [f,q,coeff]; simp only [zero_mul,add_zero]; ring
      rw [hs',Nat.cast_succ]
      linarith only [ih,hinc,exp_increment (x := f t) (b := B*d*Real.sigmoid (-(f t)))
        (X := B*d) (mul_nonneg hB.le hd.le) le_rfl]
  intro t ht
  change _ < Real.log (1+Real.exp (-(f t)))
  apply risk_of_exp (hcost t) (by positivity)
  have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht.le
  have hp := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ B*g^2)
  have hw := mul_le_mul_of_nonneg_left hp (show 0 ≤ (p.n : ℝ)*p.ε by positivity)
  nlinarith only [hw,hT]

lemma hard {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ)) {g B : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1/8) (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B)
    (hε : 0 < p.ε) (he : p.ε < Real.log 2) (hnε : (p.n:ℝ)*p.ε ≤ 1/16) (T : ℕ) (hT : 1 ≤ T)
    (hroom : 16*(6+Real.log ((T:ℝ)+1))*g^2 ≤ k)
    (hbudget : ((p.n:ℝ)*p.ε)*(T:ℝ)*(B*g^2) ≤ 1/4096) :
    ∃ I : Instance p, ∀ j ≤ T,p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  let b := Real.sqrt (1-g^2)
  have hsq := pow_le_pow_left₀ hg.le hg' 2
  have hunit : b^2=1-g^2 := Real.sq_sqrt (by nlinarith)
  have hb : 1/2 ≤ b := by nlinarith [show 0 ≤ b from Real.sqrt_nonneg _]
  by_cases hx : B*g^2 ≤ 1
  · apply orthogonal hk hn hg (by linarith) (by linarith) (by linarith) hR hγ hB hε he hx T
    nlinarith only [hbudget,hnε]
  · have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    have hB' := mul_le_mul_of_nonneg_left (le_of_not_ge hx) hk'.le
    have hroom' : 16*(6+Real.log ((T:ℝ)+1)) ≤ B*k := by
      apply le_of_mul_le_mul_right (a := g^2) _ (sq_pos_of_pos hg)
      nlinarith only [hroom,hB']
    have h := LongTails.Proofs.SeparableLogisticPolynomialModerate.room (B := B*k/9) (by positivity) T
      (by linarith only [hroom'])
    have h₀ : B*k/9*9=B*k := by ring
    rw [h₀] at h
    apply tuned hk hn hg hg' hb (by linarith) hR hγ hB (le_of_not_ge hx) hε he T h.1 h.2
    have hc := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6
    rw [← Real.exp_nat_mul] at hc
    norm_num at hc
    have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
    have hn₀ : 0 ≤ (p.n:ℝ)*p.ε*(B*g^2) := by positivity
    have hh := mul_le_mul_of_nonneg_left ht hn₀
    have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ (p.n:ℝ)*p.ε*(T:ℝ)*(B*g^2) by positivity)
    nlinarith only [hh,hc',hbudget,hnε,hn₀]

lemma below {p : Params} {g H η Z : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1/8)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hH : 16 ≤ H) (hn : 2 ≤ (p.n : ℕ))
    (hnH : (p.n:ℝ) ≤ H) (hε : 0 < p.ε) (he : p.ε < Real.log 2) (hscale : p.ε*H^2=1)
    (hZ : H ≤ Z) (hstep : η*p.R^2 ≤ Z)
    (hroom : 16*(6+Real.log (1+H/(4096*g^2)))*g^2 ≤ (p.n : ℝ)-1) :
    ∃ I : Instance p, ∀ j ≤ ⌊H^2/(4096*g^2*Z)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let T := ⌊H^2/(4096*g^2*Z)⌋₊
  by_cases ht : T=0
  · refine ⟨P,fun j hj => ?_⟩
    change j ≤ T at hj
    have h : j=0 := by omega
    simpa only [h,Function.iterate_zero_apply,loss_zero] using he
  let B := η*p.R^2/(p.n:ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hB' : B*(p.n:ℝ)=η*p.R^2 := div_mul_cancel₀ _ (by positivity)
  have hHp : 0 < H := by linarith
  have hZp := hHp.trans_le hZ
  have hT' : (T:ℝ) ≤ H^2/(4096*g^2*Z) := Nat.floor_le (by positivity)
  have hlo := (le_div_iff₀ (show 0 < 4096*g^2*Z by positivity)).mp hT'
  have hT : (T:ℝ) ≤ H/(4096*g^2) := hT'.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hZ (mul_nonneg hHp.le (sq_nonneg g))])
  have hεH : p.ε*H=1/H := (eq_div_iff hHp.ne').mpr (by linarith only [hscale])
  have hnε := mul_le_mul_of_nonneg_right hnH hε.le
  have hs : (p.n:ℝ)*p.ε ≤ 1/16 := by
    have hinv := one_div_le_one_div_of_le (show (0:ℝ)<16 by norm_num) hH
    linarith only [hnε,hεH,hinv]
  have hk : 0 < (p.n:ℕ)-1 := by omega
  have hkn : ((p.n:ℕ)-1:ℕ)+1=p.n := by omega
  have hk' : (((p.n:ℕ)-1:ℕ):ℝ)=(p.n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hr := Real.log_le_log (by positivity : 0 < (T:ℝ)+1) (show (T:ℝ)+1 ≤ 1+H/(4096*g^2) by linarith)
  obtain ⟨I,hI⟩ := hard hk hkn hg hg' hR hγ hB hε he hs T (by omega) (by
    rw [hk']; linarith only [hroom,mul_le_mul_of_nonneg_right hr (sq_nonneg g)]) (by
    have h₁ := mul_le_mul_of_nonneg_right (hB'.le.trans hstep) (mul_nonneg hε.le (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg g)))
    have h₂ := mul_le_mul_of_nonneg_right hlo hε.le
    nlinarith only [h₁,h₂,hscale])
  have heq : B*(p.n:ℝ)/p.R^2=η := by rw [hB']; field_simp
  exact ⟨I,by simpa only [heq] using hI⟩

lemma at_scale {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1/8)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hH : 16 ≤ H) (hn : 2 ≤ (p.n : ℕ))
    (hnH : (p.n:ℝ) ≤ H) (hε : 0 < p.ε) (he : p.ε < Real.log 2) (hscale : p.ε*H^2=1)
    (hstep : η*p.R^2 ≤ H)
    (hroom : 16*(6+Real.log (1+H/(4096*g^2)))*g^2 ≤ (p.n : ℝ)-1) :
    ∃ I : Instance p, ∀ j ≤ ⌊H/(4096*g^2)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  have hHp : 0 < H := by linarith
  have hr : H^2/(4096*g^2*H)=H/(4096*g^2) := by field_simp
  simpa only [hr] using below P hg hg' hR hγ hη hH hn hnH hε he hscale le_rfl hstep hroom

end LongTails.Proofs.SeparableLogisticShortStep

namespace LongTails.Proofs.SeparableLogisticWeightedHorizon

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticReservoirRoom
open LongTails.Proofs.SeparableLogisticHorizonScales
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Setups.SeparableLogisticLossGD

set_option exponentiation.threshold 2048

lemma large {p : Params} {H h η g : ℝ} (hH : 1 ≤ H) (hh : H ≤ h) (hg : 0 < g) (hg' : g ≤ 1)
    (hbig : 2^1024 ≤ H*g^4) (hr : 2^76*g^2*(1+Real.log H)^3 ≤ 1)
    (hn : 128*(1+Real.log H) ≤ (p.n:ℝ))
    (hε : p.ε*H^2=1) (he : p.ε < Real.log 2) (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : h=η*p.R^2) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^440*g^2)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨k,M,hk,hdec,hw,hM,hM'⟩ := level hg hg' hH hh hbig
  obtain ⟨hN,hfloor⟩ := dimensions hk hn
  obtain ⟨hsmall,hs',hroom⟩ := regularity hk hg hr
  have hHp : 0 < H := by linarith
  have hp : 0 < h := hHp.trans_le hh
  have hMp : 2^300 ≤ M := (show 2^300 ≤ 2^300*h/H by rw [le_div_iff₀ hHp]; linarith only [hh]).trans hM
  have hD : 0 ≤ h/2^20 := by positivity
  have hcount : 256*(96*size M (0 : Fin (k+1))+h/2^20) ≤ h*(((p.n:ℕ)/64):ℕ)/(p.n:ℝ) := by
    rw [hw,le_div_iff₀ (by positivity)]
    have hn' : (p.n:ℝ) ≤ 128*(((p.n:ℕ)/64:ℕ):ℝ) := by exact_mod_cast hfloor
    have H₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg' hp.le) (show 0 ≤ (p.n:ℝ) by positivity)
    nlinarith only [H₁,mul_le_mul_of_nonneg_left hn' hp.le,mul_nonneg hp.le (show 0 ≤ (p.n:ℝ) by positivity)]
  let F := SeparableLogisticSampledChain.model h (h/2^20) M (1/2^50) (4*g^2) p.n.pos hN hp hD
    (by norm_num) (by norm_num) (by linarith only [hMp]) (by linarith only [hMp])
    (by norm_num at hMp ⊢; linarith only [hMp]) (by positivity) hs' hcount
  obtain ⟨hraw,hsc,hgsc,hlog⟩ := SeparableLogisticUniformShooting.scales hg hg' hp
    (hbig.trans (mul_le_mul_of_nonneg_right hh (by positivity)))
  apply SeparableLogisticReservoirTrace.witness F hH hh hg hsmall hraw hsc hgsc hlog hε he hR hγ hη hN
    rfl rfl hw hM hM' rfl (fun _ => rfl) le_rfl hroom
  · change (96+h/2^20/size M (0 : Fin (k+1)))*(1/2:ℝ)^k ≤ 2^31/(1/2^50)
    rw [hw,show h/2^20/(h*g/2^40)=2^20/g by field_simp]
    have hd' := mul_le_mul_of_nonneg_left hdec (show 0 ≤ 96+2^20/g by positivity)
    have heq : (96+2^20/g)*g=96*g+2^20 := by field_simp
    rw [heq] at hd'; linarith only [hd',hg']
  · intro i
    apply units (M := M) (s := 4*g^2) hN (by linarith only [hMp]) hD (by positivity)
    rw [hw]
    have hs : g^2 ≤ 1 := pow_le_one₀ hg.le hg'
    have hcube : g^2*g ≤ 1 := (mul_le_mul hs hg' hg.le zero_le_one).trans_eq (one_mul _)
    nlinarith only [mul_le_mul_of_nonneg_right hcube hp.le,hp.le]

lemma hard {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H)
    (hbig : 2^1024 ≤ H*g^4) (hr : 2^76*g^2*(1+Real.log H)^3 ≤ 1)
    (hn : 128*(1+Real.log H) ≤ (p.n:ℝ)) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^440*g^2)⌋₊,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hn₁ : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hH := hn₁.trans hnH
  have hHp : 0 < H := by linarith
  by_cases hh : H ≤ η*p.R^2
  · exact large hH hh hg hg' hbig hr hn hscale he hR hγ rfl
  have hl := Real.log_nonneg hH
  obtain ⟨hs,_,_⟩ := regularity (k := 0) (by simpa using hl) hg hr
  obtain ⟨hp,hsc,_,_⟩ := SeparableLogisticUniformShooting.scales hg hg' hHp hbig
  have hlog : Real.log (1+H/(4096*g^2)) ≤ 1+2*Real.log H := by
    have hi : 1 ≤ H*g^2 := by linarith only [hsc]
    have hv : H/(4096*g^2) ≤ H^2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_left hi hHp.le,hHp.le]
    have ht := Real.log_le_log (show 0 < 1+H/(4096*g^2) by positivity)
      (show 1+H/(4096*g^2) ≤ 2*H^2 by linarith only [hv,one_le_pow₀ hH (n := 2)])
    rw [Real.log_mul (by norm_num) (pow_pos hHp 2).ne',Real.log_pow] at ht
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

end LongTails.Proofs.SeparableLogisticWeightedHorizon
