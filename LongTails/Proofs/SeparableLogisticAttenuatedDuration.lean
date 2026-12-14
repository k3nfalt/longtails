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
