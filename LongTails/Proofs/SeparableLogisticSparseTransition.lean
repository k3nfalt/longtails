import LongTails.Proofs.SeparableLogisticChainRoot
import LongTails.Proofs.SeparableLogisticCriticalGeometry

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticReferenceChain
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open scoped RealInnerProductSpace

namespace LogisticUniformSparseTransition

lemma read {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m loss e : ℝ} {s q : ℕ} (P : Chain (row D.val) B m loss e s q)
    (hm : 0<m) (hB : 0<B) (hθ : 0<θ) (he : 0≤e)
    (hsmall : (p.n:ℝ)*θ≤e*m) (htau : 1/(B*θ)≤e*m)
    (i j : Fin p.n) (hi : i∈touch (row D.val) B θ (s+1))
    (hj : j∈touch (row D.val) B θ s) :
    ∃ k ∈ touch (row D.val) B θ s,
      (∀ l ∈ touch (row D.val) B θ s, ⟪row D.val k,row D.val i⟫ ≤ ⟪row D.val l,row D.val i⟫) ∧
      (((q:ℝ)+2)^2*(p.γ/p.R)^2-((q:ℝ)+2-loss+(q+6)*e))/2 ≤
        ⟪row D.val k,row D.val i⟫+max 0 (-⟪row D.val k,row D.val i⟫)*
          (∑ l,weight (row D.val) B s l)/P.H := by
  classical
  let x := row D.val
  let W := ∑ k,P.coef k • x k
  let A := touch x B θ s
  let w := weight x B s
  have hH := hm.trans_le P.lower
  obtain ⟨k,hkA,hmin⟩ := A.exists_min_image (fun l => ⟪x l,x i⟫) ⟨j,hj⟩
  let u := ⟪x k,x i⟫
  let a := max 0 (-u)
  have ha : 0≤a := le_max_left _ _
  have hwi (l) : 0≤w l := Real.sigmoid_nonneg _
  have hinner (l) : -1≤⟪x l,x i⟫ := by
    have h := (abs_le.mp (abs_real_inner_le_norm (x l) (x i))).1
    have h' := mul_le_mul (row_norm D hR l) (row_norm D hR i) (norm_nonneg _) zero_le_one
    linarith
  have hl (l) : -a*w l-θ≤w l*⟪x l,x i⟫ := by
    by_cases hl : l∈A
    · have hb : -a≤⟪x l,x i⟫ := by linarith only [hmin l hl,(le_max_right 0 (-u)),show u=⟪x k,x i⟫ from rfl]
      linarith only [mul_le_mul_of_nonneg_left hb (hwi l),hθ]
    · have hw : w l ≤ θ := le_of_not_ge (fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      nlinarith only [mul_le_mul_of_nonneg_left (hinner l) (hwi l),hw,mul_nonneg ha (hwi l)]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => hl l)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hsi := margin_touched x hB hθ _ i (Finset.mem_filter.mp hi).2
  change ⟪point x B s+∑ l,w l • x l,x i⟫≤_ at hsi
  rw [inner_add_left,sum_inner] at hsi
  simp only [real_inner_smul_left] at hsi
  have hsk := margin_touched x hB hθ _ k (Finset.mem_filter.mp hkA).2
  have hkW : ⟪W,x k⟫≤e := by
    apply (mul_le_mul_iff_right₀ hH).mp
    nlinarith only [P.order k,hsk,htau,mul_le_mul_of_nonneg_right P.lower he]
  have abol : P.H*(a*(∑ l,w l)/P.H)=a*∑ l,w l := by field_simp
  have hiW : ⟪W,x i⟫≤2*e+a*(∑l,w l)/P.H := by
    apply (mul_le_mul_iff_right₀ hH).mp
    nlinarith only [P.order i,hsi,hsum,hsmall,htau,abol,
      mul_le_mul_of_nonneg_right P.lower he]
  let b := fun l => P.coef l+(if l=k then (1:ℝ) else 0)+(if l=i then 1 else 0)
  have hb (l) : 0≤b l := by dsimp only [b]; split <;> split <;> linarith [P.nonneg l]
  have htot : ∑ l,b l=(q:ℝ)+2 := by simp [b,Finset.sum_add_distrib,P.mass]; ring
  have hvec : ∑ l,b l • x l=W+x k+x i := by simp [b,add_smul,Finset.sum_add_distrib,W,ite_smul]
  have hcone := cone_margin D hR b hb (by rw [htot]; positivity)
  change _≤‖∑ l,b l • x l‖ at hcone
  rw [htot,hvec] at hcone
  have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) (div_nonneg hγ hR.le)) hcone 2
  rw [mul_pow,norm_add_sq_real,norm_add_sq_real,inner_add_left] at hsq
  have hW : ‖W‖^2≤(q:ℝ)-loss+q*e := P.energy
  have hxk := pow_le_pow_left₀ (norm_nonneg (x k)) (row_norm D hR k) 2
  have hxi := pow_le_pow_left₀ (norm_nonneg (x i)) (row_norm D hR i) 2
  refine ⟨k,hkA,hmin,?_⟩
  change _ ≤ ⟪x k,x i⟫+a*(∑ l,w l)/P.H
  linarith only [hsq,hW,hiW,hkW,hxk,hxi]

lemma root_pitch {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m loss e d : ℝ} {t : ℕ} (P : Chain (row D.val) B m loss e t 1)
    (hm : 0<m) (hB : 0<B) (hθ : 0<θ) (he : 0≤e)
    (hsmall : (p.n:ℝ)*θ≤e*m) (htau : 1/(B*θ)≤e*m)
    (los : 0≤loss) (hinc : 4*(∑ i,weight (row D.val) B t i)≤P.H)
    (ed : e≤d) (geom : 3-9*(p.γ/p.R)^2 ≤ d)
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
  change ((((1:ℕ):ℝ)+2)^2*(p.γ/p.R)^2-(((1:ℕ):ℝ)+2-loss+(((1:ℕ):ℝ)+6)*e))/2 ≤ u+max 0 (-u)*(∑ l,weight x B t l)/P.H at h
  norm_num at h
  linarith


lemma growth {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m loss e d : ℝ} {t : ℕ}
    (P : Chain (row D.val) B m loss e t 1) (Z : Chain (row D.val) B m loss e t 2)
    (hm : 0<m) (hB : 0<B) (hθ : 0<θ) (he : 0≤e) (eu : e≤1/128)
    (hsmall : (p.n:ℝ)*θ≤e*m) (htau : 1/(B*θ)≤e*m)
    (los : 0≤loss) (ed : e≤d) (geom : 3-9*(p.γ/p.R)^2≤d)
    (geometry : 5≤16*(p.γ/p.R)^2)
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
  have lb:=root_pitch D hR hγ P hm hB hθ he hsmall htau los hinc ed geom i k hi hk
  have a : max 0 (-⟪x k,x i⟫)≤8*d := max_le (by linarith) (by linarith only [lb])
  have q : max 0 (-⟪x k,x i⟫)*M/Z.H≤1/16 := by
    rw [div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right a mnon,no]
  apply le_trans _ (hmin j hj)
  change ((((2:ℕ):ℝ)+2)^2*(p.γ/p.R)^2-(((2:ℕ):ℝ)+2-loss+(((2:ℕ):ℝ)+6)*e))/2 ≤
      ⟪x k,x i⟫+max 0 (-⟪x k,x i⟫)*M/Z.H at h
  norm_num at h
  linarith only [h,q,los,eu,geometry]

end LogisticUniformSparseTransition
