import LongTails.Proofs.SeparableLogisticFiringDistribution
import LongTails.Proofs.SeparableLogisticLogTransport

namespace LongTails.Proofs.SeparableLogisticAttenuatedDuration

open SeparableLogisticPriority SeparableLogisticControlledTrace SeparableLogisticCutEvolution
open SeparableLogisticWarmState SeparableLogisticGeometricSites SeparableLogisticInitialCharge
open SeparableLogisticChainMass SeparableLogisticReverseVoltage SeparableLogisticTraceMoments

variable {k : ℕ}

lemma distribution (F : Model k) (x : ℕ → Node F) (T : ℕ) (D z X : ℝ)
    (hD : 0 ≤ D) (hx : (x 0).Y=start F D) (wh : 384*F.w 0 ≤ D)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (halt : ¬∃ i,eligible F.w (x T).Y i)
    (hz : 0 < z) (hπ : ∀ l,z ≤ F.π l) (hnorm : (∑ i : Site k,F.π i.1)=1)
    (hX : 0 ≤ X) (hR : 2*F.s*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8)) ≤ X^2)
    (hshift : 4*Real.exp X*F.w 0 ≤ F.π 0*D) :
    let N := ∑ i,total F x T i
    F.π 0*D/2 ≤ F.s*N ∧
      ∀ i : Site k,F.π i.1*N/(2*Real.exp X) ≤ total F x T i ∧
        total F x T i ≤ 2*F.π i.1*(Real.exp X*N) := by
  let Q := total F x T
  let N := ∑ i,Q i
  let u := fun i : Site k => Q i/F.π i.1+F.w 0/F.s
  have h₀ := (totals F x T D hD hx wh hm halt).1
  change F.π 0*D/2 ≤ F.s*N at h₀
  refine ⟨h₀,?_⟩
  have hq (i : Site k) : 0 ≤ Q i := Finset.sum_nonneg (fun t _ => (mass_pos F _ _).le)
  have hu (i : Site k) : 0 < u i := add_pos_of_nonneg_of_pos (div_nonneg (hq i) (F.hp _).le) (div_pos (F.wp _) F.hs)
  obtain ⟨hv,_⟩ := conservation F x T hm
  have hsuper (i : Site k) : 0 ≤ SeparableLogisticGraphFlux.current (wire F) u i+F.s*F.π i.1*u i := by
    have hc : SeparableLogisticGraphFlux.current (wire F) u i =
        SeparableLogisticGraphFlux.current (wire F) (fun j => Q j/F.π j.1) i := by
      unfold SeparableLogisticGraphFlux.current u; simp only [add_sub_add_right_eq_sub]
    have hi := hv i
    change (x 0).Y i-(x T).Y i=Q i-SeparableLogisticGramInverse.off F.K Q i at hi
    have hinit : 0 ≤ (x 0).Y i := by rw [hx,start]; split <;> positivity [F.hb,F.wp i.1]
    have htop : F.w i.1 ≤ F.w 0 := by
      rw [Frame.w,compare_size F.M 0 i.1 (Fin.zero_le _)]
      exact le_mul_of_one_le_right (F.wp _).le (one_le_pow₀ (by norm_num))
    have hlast := (le_abs_self _).trans ((terminal_abs F (x T) halt i).trans htop)
    have heq : F.s*F.π i.1*u i=F.s*Q i+F.π i.1*F.w 0 := by
      dsimp only [u]; field_simp [(F.hp i.1).ne',F.hs.ne']
    rw [hc,voltage,← hi,heq]
    nlinarith only [mul_nonneg (F.hp i.1).le hinit,mul_le_mul_of_nonneg_left hlast (F.hp i.1).le]
  have hsym (i j : Site k) : wire F i j=wire F j i := by
    unfold wire; rw [show F.K i j=F.K j i from SeparableLogisticLevelGram.symmetric ..]; ring
  have hE : 1 ≤ Real.exp X := Real.one_le_exp hX
  apply SeparableLogisticLogTransport.masses (fun i : Site k => F.π i.1) Q hE
    (div_nonneg (F.wp 0).le F.hs.le) (fun i => F.hp _) hnorm (show (∑ i,Q i)=N from rfl)
  · rw [← mul_div_assoc,div_le_iff₀ F.hs]
    linarith only [h₀,hshift,show F.s*N=N*F.s by ring,show N/2*F.s=N*F.s/2 by ring,
      show 4*Real.exp X*F.w 0=4*(Real.exp X*F.w 0) by ring]
  · intro i j
    apply SeparableLogisticLogTransport.compare (wire F) (fun i : Site k => F.π i.1) u hu
      (fun i j => mul_nonneg (mul_nonneg (F.hp _).le (F.hp _).le) (F.nonneg _ _))
      hsym hnorm hsuper (fun v i j => SeparableLogisticConductance.path F v i j hz hπ) _ hX hR
    positivity [F.hb]

end LongTails.Proofs.SeparableLogisticAttenuatedDuration

namespace LongTails.Proofs.SeparableLogisticAttenuatedDuration

open SeparableLogisticPriority SeparableLogisticControlledTrace SeparableLogisticCutEvolution
open SeparableLogisticWarmState SeparableLogisticGeometricSites SeparableLogisticInitialCharge
open SeparableLogisticChainMass SeparableLogisticTraceMoments SeparableLogisticLevelOccupancy

variable {k : ℕ}

private lemma count {ι : Type*} (S : Finset ι) (f : ι → ℝ) {N T W V E : ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (hW : 1 ≤ W) (hV : 1 ≤ V) (hE : 1 ≤ E)
    (hc : (S.card:ℝ) ≤ T) (hload : N/(40*E) ≤ (∑ i ∈ S,f i)*W+T)
    (hsq : (∑ i ∈ S,(f i)^2) ≤ V*E*(N/W)) :
    N ≤ (6400*V*W*E^3)*T := by
  have hp : 0 < E := by linarith
  have hwp : 0 < W := by linarith
  have hvp : 0 < V := by linarith
  have hmass := (div_le_iff₀ (by positivity : 0 < 40*E)).mp hload
  by_cases h : N ≤ 80*E*T
  · have hh := mul_le_mul_of_nonneg_right (show E ≤ E^3 by
      simpa only [pow_succ E 2] using le_mul_of_one_le_left hp.le (one_le_pow₀ hE (n := 2))) hT
    have hVW : 1 ≤ V*W := one_le_mul_of_one_le_of_one_le hV hW
    have h₂ := mul_le_mul_of_nonneg_right hVW (mul_nonneg (pow_nonneg hp.le 3) hT)
    nlinarith only [h,hh,h₂,mul_nonneg (pow_nonneg hp.le 3) hT]
  · have hsum : (1/(80*E))*(N/W) ≤ ∑ i ∈ S,f i := by
      rw [show (1/(80*E))*(N/W)=N/(W*(80*E)) by ring,div_le_iff₀ (by positivity)]
      nlinarith only [hmass,lt_of_not_ge h]
    have hsq' : (∑ i ∈ S,(f i)^2) ≤ (V*E)*1*(N/W) := by rwa [mul_one]
    have hh := SeparableLogisticFiringMoments.count S f (div_pos hN hwp)
      (by positivity : 0 ≤ 1/(80*E)) (mul_pos hvp hp) zero_lt_one hsum hsq'
    rw [div_le_iff₀ (by positivity),mul_one] at hh
    have hbad := mul_le_mul_of_nonneg_right hh (show 0 ≤ (80*E)^2*W by positivity)
    have hx : (1/(80*E))^2*(N/W)*((80*E)^2*W)=N := by field_simp
    rw [hx] at hbad
    nlinarith only [hbad,mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hvp.le hwp.le) (pow_nonneg hp.le 3))]

lemma duration (F : Model k) (D z X : ℝ) (hD : 0 ≤ D) (hB : 96+D/F.w 0 ≤ F.B)
    (wh : 384*F.w 0 ≤ D) (hz : 0 < z) (hπ : ∀ l,z ≤ F.π l) (hnorm : (∑ i : Site k,F.π i.1)=1)
    (hX : 0 ≤ X) (hR : 2*F.s*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8)) ≤ X^2)
    (hshift : 4*Real.exp X*F.w 0 ≤ F.π 0*D)
    (hb : F.b ≤ 1/2^40) (hdecay : F.B*(1/2:ℝ)^k ≤ 2^31/F.b)
    (hunits : ∀ l : Fin (k+1),2*F.s*F.w l ≤ F.π l*(F.π 0*D))
    (hleaf : 1/20 ≤ F.π (Fin.last k)) :
    ∃ T : ℕ,∃ x : ℕ → Node F,
      x 0=initial F D hD hB ∧ (¬∃ i,eligible F.w (x T).Y i) ∧ (∀ t < T,Move F (x t) (x (t+1))) ∧
      (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ energy F (x 0) ∧
      (F.b*(F.π 0*D))/(2^51*F.s*F.w (Fin.last k)*(Real.exp X)^3) ≤ T := by
  obtain ⟨T,x,hx,halt,ht,hup⟩ := run F (initial F D hD hB)
  have hm (t : ℕ) (h : t < T) := (ht t h).2
  have hY : (x 0).Y=start F D := by rw [hx]; rfl
  let E := Real.exp X
  have hp : 0 < E := Real.exp_pos _
  have he : 1 ≤ E := Real.one_le_exp hX
  let N := ∑ i,total F x T i
  have hstart (hh : 0 < T) : root F x 0 := by
    have h := (hm 0 hh).chosen
    rw [hx] at h
    change regular F.w (x 0).Y (active x 0); rw [hY]
    exact first_regular F D _ h
  obtain ⟨hlo,hocc⟩ := distribution F x T D z X hD hY wh hm halt hz hπ hnorm hX hR hshift
  change F.π 0*D/2 ≤ F.s*N at hlo
  have hDp : 0 < D := by linarith [F.wp 0]
  have hNp : 0 < N := by
    by_contra! hh
    linarith only [hlo,mul_pos (F.hp 0) hDp,mul_nonpos_of_nonneg_of_nonpos F.hs.le hh]
  have hu (j : Fin (k+1)) : 1 ≤ F.π j*(E*N)/F.w j := by
    rw [le_div_iff₀ (F.wp j),one_mul]
    apply le_of_mul_le_mul_right (a := F.s) _ F.hs
    have h := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hNp.le he) (F.hp j).le
    nlinarith only [hunits j,mul_le_mul_of_nonneg_left hlo (F.hp j).le,mul_le_mul_of_nonneg_right h F.hs.le]
  let leaf : Fin (k+1) := Fin.last k
  let W := F.w leaf
  let V := (2:ℝ)^37/F.b
  have hW : 1 ≤ W := by have hh := SeparableLogisticWarmState.weight F.env leaf; change 8 ≤ W at hh; linarith
  have hV : 1 ≤ V := by dsimp only [V]; rw [le_div_iff₀ F.hb]; linarith only [F.small]
  have hmoment := SeparableLogisticLeafMoment.bound F x T (E*N) (mul_pos hp hNp) hu hb hm hstart
    (fun j hj => hY ▸ SeparableLogisticNominalHorizon.initial_tail F D j hj) (fun i => (hocc i).2)
  have hpi : F.π leaf ≤ 1 := hnorm ▸ Finset.single_le_sum (f := fun i : Site k => F.π i.1)
    (fun i _ => (F.hp i.1).le) (Finset.mem_univ (leaf,true))
  have hcoef : 24*(2^31/F.b)+16*F.B*(1/2:ℝ)^k ≤ V := by
    dsimp only [V]; rw [show (2:ℝ)^37/F.b=64*(2^31/F.b) by ring]
    nlinarith only [hdecay,show (0:ℝ) ≤ 2^31/F.b by positivity [F.hb]]
  have hsq : (∑ t ∈ hits x T leaf,(load F x t)^2) ≤ V*E*(N/W) := by
    apply hmoment.trans
    rw [show V*E*(N/W)=V*(E*N/W) by ring]
    apply mul_le_mul hcoef _ (by positivity [F.hp leaf,F.wp leaf]) (by linarith only [hV])
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (mul_nonneg hp.le hNp.le) hpi) (F.wp _).le
  have hc : ((hits x T leaf).card:ℝ) ≤ T := by
    exact_mod_cast (Finset.card_le_card (show hits x T leaf ⊆ Finset.range T from Finset.filter_subset _ _)).trans_eq (Finset.card_range T)
  have hl : N/(40*E) ≤ (∑ i ∈ hits x T leaf,load F x i)*W+T := by
    apply le_trans _ ((hocc (leaf,true)).1.trans (gross F x T leaf hm))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hleaf (mul_nonneg hp.le hNp.le)]
  have hcount := count (hits x T leaf) (load F x) hNp (Nat.cast_nonneg T) hW hV he hc hl hsq
  refine ⟨T,x,hx,halt,hm,by rwa [hx],?_⟩
  rw [div_le_iff₀ (show 0 < 2^51*F.s*W*E^3 by positivity [F.hs,F.wp leaf])]
  have hh := mul_le_mul_of_nonneg_right hcount F.hb.le
  dsimp only [V] at hh
  rw [show 6400*(2^37/F.b)*W*E^3*T*F.b=6400*2^37*W*E^3*T by field_simp [F.hb.ne']] at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh F.hs.le,mul_le_mul_of_nonneg_left hlo F.hb.le,
    mul_nonneg (Nat.cast_nonneg T) (mul_nonneg F.hs.le (mul_nonneg (F.wp leaf).le (pow_nonneg hp.le 3)))]

end LongTails.Proofs.SeparableLogisticAttenuatedDuration
