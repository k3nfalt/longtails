import LongTails.Proofs.SeparableLogisticChargedChain
import LongTails.Proofs.SeparableLogisticSparseTransition
import LongTails.Proofs.SeparableLogisticChainPair

namespace LongTails.Proofs.SeparableLogisticPulseRank

open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticCriticalGeometry SeparableLogisticTrajectory SeparableLogisticCoverage
open SeparableLogisticReferenceChain SeparableLogisticIntervalEnergy
open scoped RealInnerProductSpace

lemma pitch {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m loss e d : ℝ} {t q : ℕ} (P : Chain (row D.val) B m loss e t q)
    (hm : 0<m) (hB : 0<B) (hθ : 0<θ) (he : 0≤e) (dp : 0≤d)
    (hsmall : (p.n:ℝ)*θ≤e*m) (htau : 1/(B*θ)≤e*m)
    (gap : (q:ℝ)+2-loss+(q+6)*e-((q:ℝ)+2)^2*(p.γ/p.R)^2≤8*d)
    (little : 4*(∑ i,weight (row D.val) B t i)≤P.H)
    (i j : Fin p.n) (hi : i∈touch (row D.val) B θ (t+1)) (hj : j∈touch (row D.val) B θ t) :
    -(8*d)≤⟪row D.val j,row D.val i⟫ := by
  obtain ⟨k,hk,least,bound⟩:=LogisticUniformSparseTransition.read D hR hγ P hm hB hθ he hsmall htau i j hi hj
  apply le_trans _ (least j hj)
  let a:=⟪row D.val k,row D.val i⟫
  change -(8*d)≤a
  by_cases an : 0≤a
  · linarith only [an,dp]
  change _≤a+max 0 (-a)*(∑ i,weight (row D.val) B t i)/P.H at bound
  rw [max_eq_right (by linarith only [an] : 0≤-a)] at bound
  have pos:=hm.trans_le P.lower
  have h : -a*(∑ i,weight (row D.val) B t i)/P.H≤-a/4 := (div_le_iff₀ pos).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left little (show 0≤-a by linarith only [an])])
  linarith only [h,bound,gap,dp]

lemma growth {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m loss loss' e d : ℝ} {t q r : ℕ}
    (P : Chain (row D.val) B m loss e t q) (Z : Chain (row D.val) B m loss' e t r)
    (hm : 0<m) (hB : 0<B) (hθ : 0<θ) (he : 0≤e) (eu : e≤1/128) (dp : 0≤d)
    (hsmall : (p.n:ℝ)*θ≤e*m) (htau : 1/(B*θ)≤e*m)
    (gap : (q:ℝ)+2-loss+(q+6)*e-((q:ℝ)+2)^2*(p.γ/p.R)^2≤8*d)
    (terminal : (r:ℝ)+2-loss'+(r+6)*e+3/4≤((r:ℝ)+2)^2*(p.γ/p.R)^2)
    (little : 4*(∑ i,weight (row D.val) B t i)≤P.H)
    (ft : ∀ i,0≤⟪point (row D.val) B t,row D.val i⟫)
    (f0 : m≤∑ i,weight (row D.val) B t i) (f1 : m≤∑ i,weight (row D.val) B (t+1) i) :
    Z.H<128*d*(∑ i,weight (row D.val) B t i) := by
  let x:=row D.val
  let M:=∑ i,weight x B t i
  by_contra! small
  change 128*d*M≤Z.H at small
  have hp:=hm.trans_le Z.lower
  have mn : 0≤M:=hm.le.trans f0
  have sm : (Fintype.card (Fin p.n):ℝ)*θ≤(1/4)*m/8 := by
    rw [Fintype.card_fin];nlinarith only [hsmall,mul_le_mul_of_nonneg_right eu hm.le,hm]
  have tau : 1/(B*θ)≤(1/4)*m/4 := by nlinarith only [htau,mul_le_mul_of_nonneg_right eu hm.le,hm]
  apply SeparableLogisticWeakPairs.acute_step x t (row_norm D hR) hB hθ hm (by norm_num : 0<(1/4:ℝ))
    (by norm_num) sm tau ft f0 f1
  intro i hi j hj
  obtain ⟨k,hk,least,bound⟩:=LogisticUniformSparseTransition.read D hR hγ Z hm hB hθ he hsmall htau i j hi hj
  have lower:=pitch D hR hγ P hm hB hθ he dp hsmall htau gap little i k hi hk
  have neg : max 0 (-⟪x k,x i⟫)≤8*d := max_le (by linarith only [dp]) (by linarith only [lower] )
  have bill : max 0 (-⟪x k,x i⟫)*M/Z.H≤1/16 := (div_le_iff₀ hp).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right neg mn,small])
  apply le_trans _ (least j hj)
  change _≤⟪x k,x i⟫+max 0 (-⟪x k,x i⟫)*M/Z.H at bound
  linarith only [bound,bill,terminal]

lemma dominant {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m loss e d κ : ℝ} {s t T q : ℕ} (P : Chain (row D.val) B m loss e s q)
    (hm : 0<m) (hB : 0<B) (hθ : 0<θ) (he : 0≤e) (kp : 0<κ) (ku : κ≤1)
    (hsmall : (p.n:ℝ)*θ≤e*m) (htau : 1/(B*θ)≤e*m)
    (size : (p.n:ℝ)*θ≤κ*m/8) (heat : 1/(B*θ)≤κ*m/4) (work : 2*(p.n:ℝ)*T/B≤e*m^2)
    (st : s≤t) (endT : t≤T) (fs : ∀ i,0≤⟪point (row D.val) B s,row D.val i⟫)
    (ft : ∀ i,0≤⟪point (row D.val) B t,row D.val i⟫)
    (f0 : m≤∑ i,weight (row D.val) B t i) (f1 : m≤∑ i,weight (row D.val) B (t+1) i)
    (floor : m≤total (row D.val) B t-total (row D.val) B s)
    (slow : total (row D.val) B t-total (row D.val) B s≤P.H)
    (last : (∑ i,weight (row D.val) B t i)≤total (row D.val) B t-total (row D.val) B s)
    (room : (q:ℝ)+3-(loss+16*d)+(q+7)*e+2*κ≤((q:ℝ)+3)^2*(p.γ/p.R)^2) :
    ∃ j,s≤j ∧ j<t ∧ (1-16*d)*(total (row D.val) B t-total (row D.val) B s)≤mass (row D.val) B j := by
  by_contra! no
  let x:=row D.val
  let Z:=SeparableLogisticChargedChain.extend x P hB hm he (row_norm D hR) fs st endT floor slow work (fun j lo hi=>(no j lo hi).le)
  apply SeparableLogisticWeakPairs.acute_step x t (row_norm D hR) hB hθ hm kp ku (by simpa using size) heat ft f0 f1
  intro i hi j hj
  refine SeparableLogisticChainPair.pair D hR hγ Z hm hB hθ he hsmall htau last ?_ kp i j hi hj
  push_cast
  convert room using 1 <;> ring_nf

end LongTails.Proofs.SeparableLogisticPulseRank
