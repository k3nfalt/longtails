import LongTails.Proofs.SeparableLogisticReferenceChain
import LongTails.Proofs.SeparableLogisticCriticalGeometry

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticReferenceChain
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticChainPair

lemma pair {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m loss e κ : ℝ} {s q : ℕ} (P : Chain (row D.val) B m loss e s q)
    (hm : 0<m) (hB : 0<B) (hθ : 0<θ) (he : 0≤e)
    (hsmall : (p.n:ℝ)*θ≤e*m) (htau : 1/(B*θ)≤e*m)
    (hinc : ∑ i,weight (row D.val) B s i≤P.H)
    (hterm : (q:ℝ)+2-loss+(q+6)*e+2*κ≤((q:ℝ)+2)^2*(p.γ/p.R)^2)
    (hstrict : 0<κ) (i j : Fin p.n) (hi : i∈touch (row D.val) B θ (s+1))
    (hj : j∈touch (row D.val) B θ s) : κ≤⟪row D.val j,row D.val i⟫ := by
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
  have hiW : ⟪W,x i⟫≤2*e+a := by
    apply (mul_le_mul_iff_right₀ hH).mp
    change ∑ l,w l≤P.H at hinc
    nlinarith only [P.order i,hsi,hsum,hsmall,htau,mul_le_mul_of_nonneg_left hinc ha,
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
  have hbound : κ≤u+a := by change κ≤⟪x k,x i⟫+a; linarith only [hterm,hsq,hW,hiW,hkW,hxk,hxi]
  have hu : κ≤u := by
    by_cases hn : 0≤u
    · simpa [a,max_eq_left (neg_nonpos.mpr hn)] using hbound
    · rw [show a= -u from max_eq_right (by linarith)] at hbound
      linarith
  exact hu.trans (hmin j hj)

end LongTails.Proofs.SeparableLogisticChainPair
