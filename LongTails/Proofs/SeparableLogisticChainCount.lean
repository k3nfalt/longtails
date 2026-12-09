import LongTails.Proofs.SeparableLogisticChainPair
import LongTails.Proofs.SeparableLogisticChainRoot
import LongTails.Proofs.SeparableLogisticBinomialCount
import LongTails.Proofs.SeparableLogisticFeasibleTimes

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticReferenceChain
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.SeparableLogisticBinomialCount
open LongTails.Proofs.SeparableLogisticWeakPairs
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticChainCount

lemma depth {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ) (x : Fin p.n → Point p)
    (hrow : x=row D.val) {B θ m loss e κ : ℝ} (T F : ℕ) (hx : ∀ i,‖x i‖≤1)
    (hθ : 0<θ) (hB : 0<B) (hm : 0<m) (he : 0≤e) (hk : 0<κ) (hk' : κ≤1)
    (hsize : (p.n:ℝ)*θ≤κ*m/8) (htau : 1/(B*θ)≤κ*m/4)
    (hsmall : (p.n:ℝ)*θ≤e*m) (hτ : 1/(B*θ)≤e*m) (hwork : 2*(p.n:ℝ)*T/B≤e*m^2)
    (hmass : ∀ t<T,m≤∑ i,weight x B t i) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hT : σ F≤T) (hfeas : ∀ k≤F,∀ i,0≤⟪point x B (σ k),x i⟫)
    (k r q s l : ℕ) (P : Chain x B m loss e (σ s) q)
    (hterm : let z := ((q+r:ℕ):ℝ)
      z+2-loss+(z+6)*e+2*κ≤(z+2)^2*(p.γ/p.R)^2)
    (hend : s+l≤F) (hslow : total x B (σ (s+l))-total x B (σ s)≤P.H)
    (hcap : total x B (σ (s+l))-total x B (σ s)<2^k*m) :
    l+1≤2*volume k r := by
  let S := fun a => total x B (σ a)
  have hmono : Monotone S := fun i j hij => total_mono x B (hσ.monotone hij)
  have first (s : ℕ) (hs : s<F) : m≤S (s+1)-S s := by
    have hst := hσ (show s<s+1 by omega)
    have hh := total_mono x B (Nat.succ_le_of_lt hst)
    rw [total_succ] at hh
    have hl := (hσ.monotone (show s+1≤F by omega)).trans hT
    dsimp only [S]; linarith only [hh,hmass _ (hst.trans_le hl)]
  induction k generalizing r q s l with
  | zero =>
    have hzero : l=0 := by
      by_contra! h
      have hstep := first s (by omega)
      have hs := hmono (show s+1≤s+l by omega)
      change S (s+l)-S s<2^0*m at hcap
      linarith only [hstep,hs,hcap]
    have hV := positive 0 r
    omega
  | succ k ih =>
    cases r with
    | zero =>
      suffices l≤1 by simpa [volume] using (show l+1≤2 by omega)
      by_contra! h
      have hn := hσ (show s<s+1 by omega)
      have h2 := hσ (show s+1<s+l by omega)
      have ht := (hσ.monotone hend).trans hT
      have hinc : (∑ i,weight x B (σ s) i) ≤ P.H := by
        have hh := total_mono x B (show σ s+1≤σ (s+l) by omega)
        rw [total_succ] at hh; linarith only [hh,hslow]
      apply acute_step x (σ s) hx hB hθ hm hk hk' (by simpa using hsize) htau
        (hfeas s (by omega)) (hmass _ (by omega)) (hmass _ (by omega))
      intro i hi j hj
      subst x
      apply SeparableLogisticChainPair.pair D hR hγ P hm hB hθ he hsmall hτ hinc _ hk i j hi hj
      simpa only [Nat.add_zero] using hterm
    | succ r =>
      let A := 2^k*m
      have ha : 0<A := by dsimp only [A]; positivity
      have hcap' : S (s+l)-S s < 2*A := by
        change S (s+l)-S s<2^(k+1)*m at hcap
        dsimp only [A]; rw [pow_succ] at hcap; linarith only [hcap]
      by_cases hcut : A≤S (s+l)-S s
      · obtain ⟨j,hj,hleft,hright⟩ := crossing S s l ha hcut
        let u := s+(j+1)
        let v := l-(j+1)
        have huv : u+v=s+l := by dsimp only [u,v]; omega
        have hle := hmono (show s+j≤s+l by omega)
        have hleft' := ih (r+1) q s j P hterm (by omega) (by
          change S (s+j)-S s≤P.H
          change S (s+l)-S s≤P.H at hslow
          linarith only [hslow,hle]) hleft
        have hsu : s<u := by dsimp only [u]; omega
        have hue : u≤s+l := by dsimp only [u]; omega
        have hprefix := hmono hue
        have hM := first s (by omega)
        have hgrow := hmono (show s+1≤u by omega)
        let P' := extend x P hB hm he hx (hfeas s (by omega)) (hσ.monotone hsu.le)
          ((hσ.monotone (hue.trans hend)).trans hT) (by
            change m≤S u-S s; linarith only [hM,hgrow]) (by
            change S u-S s≤P.H; change S (s+l)-S s≤P.H at hslow
            linarith only [hprefix,hslow]) (by simpa using hwork)
        have hright' := ih r (q+1) u v P' (by
          simpa only [show q+1+r=q+(r+1) by omega] using hterm) (huv ▸ hend) (by
          change S (u+v)-S u≤S u-S s; rw [huv]
          change A ≤ S u-S s at hright; linarith only [hcap',hright]) (by
          change S (u+v)-S u<A; rw [huv]; change A ≤ S u-S s at hright
          linarith only [hcap',hright])
        rw [pascal]; omega
      · have hleft := ih (r+1) q s l P hterm hend hslow (lt_of_not_ge hcut)
        rw [pascal]; omega

end LongTails.Proofs.SeparableLogisticChainCount
