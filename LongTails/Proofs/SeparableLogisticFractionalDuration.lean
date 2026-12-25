import LongTails.Proofs.SeparableLogisticCutBudget

namespace LongTails.Proofs.SeparableLogisticLevelSum

open SeparableLogisticPriority SeparableLogisticControlledTrace SeparableLogisticCutEvolution
open SeparableLogisticWarmState SeparableLogisticLevelCut
open SeparableLogisticTraceMoments SeparableLogisticLevelOccupancy SeparableLogisticChainMass
open SeparableLogisticGeometricSites SeparableLogisticInitialCharge SeparableLogisticFractionalPower

variable {k : ℕ}

lemma leaf (F : Model k) (x : ℕ → Node F) (T : ℕ) {N : ℝ} (total_eq : (∑ i,total F x T i)=N)
    (hN : F.w 0 ≤ N) (hb : F.b ≤ 1/2^48) (hB : Real.sqrt F.B ≤ 2^11*4^k)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (hstart : (x 0).p.1 = 0)
    (hinit : ∀ j : Fin (k+1),0 < j.val → potential F.π F.w (x 0).Y j ≤ 96) :
    (∑ t ∈ hits x T (Fin.last k),mom (load F x t)) ≤ 2^26/F.b*(N/F.M) := by
  classical
  let l := fun t => (active x t).1.val
  let r := load F x
  let v := fun t => (1/2:ℝ)^l t
  let c := F.b/512
  let U := (1/2:ℝ)^k*(N/F.M)
  let S := ∑ t ∈ Finset.range T,v t*mom (r t)
  have hM : 0 < F.M := by linarith [F.hM]
  have hb₀ := F.hb
  have hc : 0 < c := by positivity
  have hN₀ : 0 ≤ N := (F.wp 0).le.trans hN
  have hv (t) : 0 < v t := by positivity
  have hr (t) : 0 ≤ r t := div_nonneg (mass_pos F _ _).le (F.wp _).le
  have hl (t) : l t ≤ k := Nat.le_of_lt_succ (active x t).1.isLt
  have big : 1 ≤ U := by
    have h : F.M*8^k ≤ N := by simpa [Frame.w,size] using hN
    have p : (1/2:ℝ)^k*8^k=4^k := by rw [← mul_pow]; norm_num
    have q : (8:ℝ)^k ≤ N/F.M := by rw [le_div_iff₀ hM]; linarith only [h]
    calc
      _ ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
      _ = (1/2:ℝ)^k*8^k := p.symm
      _ ≤ U := mul_le_mul_of_nonneg_left q (by positivity)
  have mass_sum : (∑ t ∈ Finset.range T,mass F (x (t+1)) (active x t)) ≤ N := by
    rw [← total_eq]
    unfold SeparableLogisticChainMass.total
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun t _ => Finset.single_le_sum
      (fun i _ => (mass_pos F (x (t+1)) i).le) (Finset.mem_univ (active x t))
  have hw (t) : F.w (active x t).1=F.M*8^(k-l t) := rfl
  have first : (∑ t ∈ Finset.range T,v t*r t) ≤ U := by
    have point (t) : v t*r t ≤ (1/2:ℝ)^k/F.M*mass F (x (t+1)) (active x t) := by
      have hp := mass_pos F (x (t+1)) (active x t)
      have e : v t=(1/2:ℝ)^k*2^(k-l t) := by
        dsimp only [v]
        have : (1/2:ℝ)^k=(1/2:ℝ)^l t*(1/2:ℝ)^(k-l t) := by rw [← pow_add,Nat.add_sub_of_le (hl t)]
        rw [this,mul_assoc,← mul_pow]; norm_num
      have q : (2:ℝ)^(k-l t) ≤ 8^(k-l t) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      change v t*(mass F (x (t+1)) (active x t)/F.w (active x t).1) ≤ _
      rw [hw,e,mul_div_assoc',div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hM]
      nlinarith only [mul_le_mul_of_nonneg_left q
        (show 0 ≤ (1/2:ℝ)^k*mass F (x (t+1)) (active x t)*F.M by positivity)]
    have h := Finset.sum_le_sum (s := Finset.range T) fun t _ => point t
    rw [← Finset.mul_sum] at h
    apply h.trans
    calc
      _ ≤ (1/2:ℝ)^k/F.M*N := mul_le_mul_of_nonneg_left mass_sum (by positivity)
      _ = U := by dsimp only [U]; ring
  have top : (∑ t ∈ Finset.range T,if l t=0 then mom (r t) else 0) ≤ 2^12*U := by
    have hB₀ : 0 ≤ F.B := by linarith [F.sizeBound]
    have point (t) (ht : t ∈ Finset.range T) : (if l t=0 then mom (r t) else 0) ≤
        2*Real.sqrt F.B/(F.M*8^k)*mass F (x (t+1)) (active x t) := by
      have hp := mass_pos F (x (t+1)) (active x t)
      split_ifs with h
      · have active_zero : (active x t).1=0 := Fin.ext h
        have cap := (x t).control 0
        change potential F.π F.w (x t).Y 0 ≤ F.B*(1+5*(96*F.b))^min 0 ((x t).p.1.val+1) at cap
        simp only [Nat.zero_min,pow_zero,mul_one] at cap
        have hs := SeparableLogisticLeafMoment.root_score F x t 0 active_zero (hm t (Finset.mem_range.mp ht))
        have root : Real.sqrt (r t) ≤ 2*Real.sqrt F.B := (Real.sqrt_le_left (by positivity)).mpr (by
          rw [mul_pow,Real.sq_sqrt hB₀]; change r t ≤ _ at hs; linarith only [hs,cap])
        apply (mul_le_mul_of_nonneg_left root (hr t)).trans_eq
        change mass F (x (t+1)) (active x t)/F.w (active x t).1*_=_
        rw [hw,h,Nat.sub_zero]; ring
      · positivity
    have h := Finset.sum_le_sum point
    rw [← Finset.mul_sum] at h
    apply h.trans
    calc
      _ ≤ 2*(2^11*4^k)/(F.M*8^k)*N := mul_le_mul (by gcongr) mass_sum
        (Finset.sum_nonneg fun t _ => (mass_pos F _ _).le) (by positivity)
      _ = 2^12*U := by
        have e : (4:ℝ)^k=(1/2:ℝ)^k*8^k := by rw [← mul_pow]; norm_num
        dsimp only [U]; rw [e]; field_simp
  have chain : c/2*S - 2^15*(∑ t ∈ Finset.range T,v t*r t) -
      c*(∑ t ∈ Finset.range T,if l t=0 then mom (r t) else 0) ≤ 2^11 := by
    apply le_trans _ (account F x T hm hb hstart hinit)
    unfold S
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [cost,v,l,r,c]
    ring
  have bound : c/2*S ≤ 2^16*U := by
    have c₁ : c ≤ 1 := by dsimp only [c]; norm_num at hb; linarith
    linarith only [chain,mul_le_mul_of_nonneg_left top hc.le,
      mul_le_mul_of_nonneg_right c₁ (show 0 ≤ 2^12*U by linarith only [big]),first,big]
  have last : (1/2:ℝ)^k*(∑ t ∈ hits x T (Fin.last k),mom (load F x t)) ≤ S := by
    rw [Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (show hits x T (Fin.last k) ⊆ Finset.range T from Finset.filter_subset _ _)
      fun t _ _ => mul_nonneg (hv t).le (nonneg (hr t)))
    apply Finset.sum_congr rfl; intro t ht
    have e : l t=k := (Finset.mem_filter.mp ht).2
    dsimp only [v]; rw [e]
  have h := mul_le_mul_of_nonneg_left last (by positivity : 0 ≤ c/2)
  have fin := h.trans bound
  have half : 0 < (1/2:ℝ)^k := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hb₀]
  apply le_of_mul_le_mul_left _ half
  dsimp only [c,U] at fin
  linarith only [fin]

end LongTails.Proofs.SeparableLogisticLevelSum

namespace LongTails.Proofs.SeparableLogisticFractionalDuration

open SeparableLogisticPriority SeparableLogisticControlledTrace SeparableLogisticCutEvolution
open SeparableLogisticTraceMoments SeparableLogisticLevelOccupancy SeparableLogisticChainMass
open SeparableLogisticGeometricSites SeparableLogisticInitialCharge SeparableLogisticFractionalPower

variable {k : ℕ}

lemma count {ι : Type*} (S : Finset ι) (f : ι → ℝ) {N T W E : ℝ}
    (hT : 0 ≤ T) (hW : 1 ≤ W) (hE : 1 ≤ E) (hf : ∀ i ∈ S,0 ≤ f i)
    (hc : (S.card:ℝ) ≤ T) (hload : N/(40*E) ≤ (∑ i ∈ S,f i)*W+T)
    (hmom : (∑ i ∈ S,mom (f i)) ≤ 2^74*(N/W)) :
    N ≤ 2^168*E^3*W*T := by
  have hpW : 0 < W := zero_lt_one.trans_le hW
  have hpE : 0 < E := zero_lt_one.trans_le hE
  have point := Finset.sum_le_sum fun i hi => truncate (θ := 2^162*E^2) (K := 2^81*E)
    (hf i hi) (by positivity) (by positivity) (by
      rw [show (2:ℝ)^162*E^2=(2^81*E)^2 by ring,Real.sqrt_sq (by positivity)])
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div] at point
  have mass : (∑ i ∈ S,f i)*W ≤ T*(2^162*E^2)*W+N/(128*E) := by
    calc
      _ ≤ (T*(2^162*E^2)+2^74*(N/W)/(2^81*E))*W := by
        apply mul_le_mul_of_nonneg_right _ hpW.le
        exact point.trans (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
          (div_le_div_of_nonneg_right hmom (by positivity)))
      _ = _ := by field_simp; ring
  have one : 1 ≤ E^2*W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) hW
  have total : N/(40*E) ≤ T*(2^162*E^2)*W+N/(128*E)+T := by linarith only [hload,mass]
  have scaled := mul_le_mul_of_nonneg_right total hpE.le
  have e₁ : N/(40*E)*E=N/40 := by field_simp
  have e₂ : (T*(2^162*E^2)*W+N/(128*E)+T)*E=2^162*(E^3*W*T)+N/128+T*E := by field_simp
  rw [e₁,e₂] at scaled
  have tail : T*E ≤ E^3*W*T := by
    have h := mul_le_mul_of_nonneg_right one (mul_nonneg hT hpE.le)
    linarith only [h,show E^2*W*(T*E)=E^3*W*T by ring]
  have pos : 0 ≤ E^3*W*T := by positivity
  linarith only [scaled,tail,pos]

lemma duration (F : Model k) (D z X : ℝ) (hD : 0 ≤ D) (hB : 96+D/F.w 0 ≤ F.B)
    (wh : 384*F.w 0 ≤ D) (hz : 0 < z) (hπ : ∀ l,z ≤ F.π l) (hnorm : (∑ i : Site k,F.π i.1)=1)
    (hX : 0 ≤ X) (hR : 2*F.s*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8)) ≤ X^2)
    (hshift : 4*Real.exp X*F.w 0 ≤ F.π 0*D)
    (hb : F.b=1/2^48) (hdecay : Real.sqrt F.B ≤ 2^11*4^k)
    (hunits : ∀ l : Fin (k+1),2*F.s*F.w l ≤ F.π l*(F.π 0*D))
    (hleaf : 1/20 ≤ F.π (Fin.last k)) :
    ∃ T : ℕ,∃ x : ℕ → Node F,
      x 0=initial F D hD hB ∧ (¬∃ i,eligible F.w (x T).Y i) ∧ (∀ t < T,Move F (x t) (x (t+1))) ∧
      (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ energy F (x 0) ∧
      F.π 0*D ≤ 2^169*F.s*F.w (Fin.last k)*(Real.exp X)^3*T := by
  obtain ⟨T,x,hx,halt,ht,hup⟩ := run F (initial F D hD hB)
  have hm (t : ℕ) (h : t < T) := (ht t h).2
  have hY : (x 0).Y=start F D := by rw [hx]; rfl
  let E := Real.exp X
  have hp : 0 < E := Real.exp_pos _
  have he : 1 ≤ E := Real.one_le_exp hX
  let N := ∑ i,total F x T i
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => (mass_pos F _ i).le
  have hstart : (x 0).p.1 = 0 := by rw [hx]; rfl
  obtain ⟨hlo,hocc⟩ := SeparableLogisticAttenuatedDuration.distribution F x T D z X hD hY wh hm halt
    hz hπ hnorm hX hR hshift
  change F.π 0*D/2 ≤ F.s*N at hlo
  let leaf : Fin (k+1) := Fin.last k
  let W := F.w leaf
  have hW : 1 ≤ W := by have hh := SeparableLogisticWarmState.weight F.env leaf; change 8 ≤ W at hh; linarith
  have hWM : W=F.M := by simp [W,leaf,size]
  have hwN : F.w 0 ≤ N := by
    have one : F.π 0 ≤ 1 := hnorm ▸ Finset.single_le_sum (f := fun i : Site k => F.π i.1)
      (fun i _ => (F.hp i.1).le) (Finset.mem_univ (0,true))
    apply le_of_mul_le_mul_left _ F.hs
    linarith only [hlo,(hunits 0).trans (mul_le_of_le_one_left (mul_nonneg (F.hp 0).le hD) one)]
  have hmom : (∑ t ∈ hits x T leaf,mom (load F x t)) ≤ 2^74*(N/W) := by
    have h := SeparableLogisticLevelSum.leaf F x T (N := N) rfl hwN hb.le hdecay hm hstart
      (fun j hj => hY ▸ SeparableLogisticNominalHorizon.initial_tail F D j hj)
    rw [hb,← hWM] at h
    exact h.trans_eq (by norm_num)
  have hc : ((hits x T leaf).card:ℝ) ≤ T := by
    exact_mod_cast (Finset.card_le_card (show hits x T leaf ⊆ Finset.range T from Finset.filter_subset _ _)).trans_eq (Finset.card_range T)
  have hl : N/(40*E) ≤ (∑ i ∈ hits x T leaf,load F x i)*W+T := by
    apply le_trans _ ((hocc (leaf,true)).1.trans (gross F x T leaf hm))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hleaf (mul_nonneg hp.le hN)]
  have hcount := count (hits x T leaf) (load F x) (Nat.cast_nonneg T) hW he
    (fun t _ => div_nonneg (mass_pos F _ _).le (F.wp _).le) hc hl hmom
  refine ⟨T,x,hx,halt,hm,by rwa [hx],?_⟩
  have h := mul_le_mul_of_nonneg_left hcount F.hs.le
  change F.π 0*D ≤ 2^169*F.s*W*E^3*T
  linarith only [h,hlo,show F.s*(2^168*E^3*W*T)=2^168*F.s*W*E^3*T by ring]

end LongTails.Proofs.SeparableLogisticFractionalDuration
