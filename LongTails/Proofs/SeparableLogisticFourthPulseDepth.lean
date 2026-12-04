import LongTails.Proofs.SeparableLogisticSparseTransition
import LongTails.Proofs.SeparableLogisticCriticalGeometry

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticReferenceChain
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticFourthPulseDepth

open LogisticUniformSparseTransition

lemma pitch {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m loss e d : ℝ} {t : ℕ} (P : Chain (row D.val) B m loss e t 2)
    (hm : 0<m) (hB : 0<B) (hθ : 0<θ) (he : 0≤e)
    (hsmall : (p.n:ℝ)*θ≤e*m) (htau : 1/(B*θ)≤e*m)
    (los : 0≤loss) (hinc : 4*(∑ i,weight (row D.val) B t i)≤P.H)
    (ed : e≤d) (geom : 4-16*(p.γ/p.R)^2 ≤ d)
    (i j : Fin p.n) (hi : i∈touch (row D.val) B θ (t+1)) (hj : j∈touch (row D.val) B θ t) :
    -(8*d) ≤ ⟪row D.val j,row D.val i⟫ := by
  let x:=row D.val
  obtain ⟨k,hk,hmin,h⟩:=read D hR hγ P hm hB hθ he hsmall htau i j hi hj
  let u:=⟪x k,x i⟫
  have dp:=he.trans ed
  have hp:=hm.trans_le P.lower
  apply le_trans _ (hmin j hj)
  change -(8*d) ≤ u
  by_cases hu : 0≤u
  · linarith
  have a : max 0 (-u)= -u := max_eq_right (by linarith)
  have cut : max 0 (-u)*(∑ l,weight x B t l)/P.H ≤ -u/4 := by
    rw [a,div_le_iff₀ hp]
    change 4*(∑ l,weight x B t l)≤P.H at hinc
    nlinarith only [mul_le_mul_of_nonneg_left hinc (le_of_lt (neg_pos.mpr (lt_of_not_ge hu)))]
  change ((((2:ℕ):ℝ)+2)^2*(p.γ/p.R)^2-(((2:ℕ):ℝ)+2-loss+(((2:ℕ):ℝ)+6)*e))/2 ≤ u+max 0 (-u)*(∑ l,weight x B t l)/P.H at h
  norm_num at h
  linarith


lemma growth {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m loss e d : ℝ} {t : ℕ}
    (P : Chain (row D.val) B m loss e t 2) (Z : Chain (row D.val) B m loss e t 3)
    (hm : 0<m) (hB : 0<B) (hθ : 0<θ) (he : 0≤e) (eu : e≤1/128)
    (hsmall : (p.n:ℝ)*θ≤e*m) (htau : 1/(B*θ)≤e*m)
    (los : 0≤loss) (ed : e≤d) (geom : 4-16*(p.γ/p.R)^2≤d)
    (geometry : 6≤25*(p.γ/p.R)^2)
    (hinc : 4*(∑ i,weight (row D.val) B t i)≤P.H)
    (feas : ∀ i,0≤⟪point (row D.val) B t,row D.val i⟫)
    (f0 : m≤∑ i,weight (row D.val) B t i) (f1 : m≤∑ i,weight (row D.val) B (t+1) i) :
    Z.H < 128*d*(∑ i,weight (row D.val) B t i) := by
  let x:=row D.val
  let M:=∑ i,weight x B t i
  by_contra! no
  change 128*d*M≤Z.H at no
  have dp:=he.trans ed
  have hp:=hm.trans_le Z.lower
  have mnon : 0≤M := hm.le.trans f0
  have sm : (Fintype.card (Fin p.n):ℝ)*θ ≤ (1/4)*m/8 := by
    rw [Fintype.card_fin]
    nlinarith only [hsmall,mul_le_mul_of_nonneg_right eu hm.le,hm]
  have tau : 1/(B*θ) ≤ (1/4)*m/4 := by
    nlinarith only [htau,mul_le_mul_of_nonneg_right eu hm.le,hm]
  apply LongTails.Proofs.SeparableLogisticWeakPairs.acute_step x t (row_norm D hR) hB hθ hm
    (by norm_num : 0<(1/4:ℝ)) (by norm_num) sm tau feas f0 f1
  intro i hi j hj
  obtain ⟨k,hk,hmin,h⟩:=read D hR hγ Z hm hB hθ he hsmall htau i j hi hj
  have lb:=pitch D hR hγ P hm hB hθ he hsmall htau los hinc ed geom i k hi hk
  have a : max 0 (-⟪x k,x i⟫)≤8*d := max_le (by linarith) (by linarith only [lb])
  have q : max 0 (-⟪x k,x i⟫)*M/Z.H≤1/16 := by
    rw [div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right a mnon,no]
  apply le_trans _ (hmin j hj)
  change ((((3:ℕ):ℝ)+2)^2*(p.γ/p.R)^2-(((3:ℕ):ℝ)+2-loss+(((3:ℕ):ℝ)+6)*e))/2 ≤
      ⟪x k,x i⟫+max 0 (-⟪x k,x i⟫)*M/Z.H at h
  norm_num at h
  linarith only [h,q,los,eu,geometry]

end LongTails.Proofs.SeparableLogisticFourthPulseDepth
