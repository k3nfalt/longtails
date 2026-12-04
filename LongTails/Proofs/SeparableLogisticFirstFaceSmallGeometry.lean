import LongTails.Proofs.SeparableLogisticFirstFaceRadial

namespace LongTails.Proofs.SeparableLogisticFirstFaceSmallGeometry

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma angle (x y w u : E) {g S : ℝ} (s0 : 1/2≤S) (gp : 0≤g) (g2 : 5/16≤g^2) (hu : ‖u‖=1)
    (hx : ‖x‖≤1) (hy : ‖y‖≤1) (sx : g≤⟪u,x⟫) (sy : g≤⟪u,y⟫) (sw : g*S≤⟪u,w⟫)
    (weak : ⟪x,y⟫≤1/65536) (touch : ⟪w,x⟫+⟪w,y⟫≤1/65536) : 912/1000*S≤‖w‖ := by
  let l:=5*S/6
  have sp : 0<S := by linarith only [s0]
  have lp : 0≤l := by dsimp only [l];positivity
  have cone:=SeparableLogisticFirstFaceRadial.cone x y w u sp.le gp lp hu sx sy sw
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg lp,real_inner_smul_right,inner_add_right] at cone
  have norm : ‖x+y‖^2≤2+2/65536 := by
    rw [norm_add_sq_real];nlinarith only [weak,pow_le_pow_left₀ (norm_nonneg _) hx 2,pow_le_pow_left₀ (norm_nonneg _) hy 2]
  have h1:=mul_le_mul_of_nonneg_left norm (sq_nonneg l)
  have h2:=mul_le_mul_of_nonneg_left touch lp
  have h3:=mul_le_mul_of_nonneg_right g2 (sq_nonneg (S+2*l))
  by_contra! no
  have h4:=mul_self_lt_mul_self (norm_nonneg _) no
  dsimp only [l] at h1 h2 h3 cone
  nlinarith only [h1,h2,h3,cone,h4,mul_le_mul_of_nonneg_right s0 sp.le]

lemma distance {n D S W : ℝ} (hn : n≤13) (np : 0<n) (dp : 0≤D)
    (mass : S=n/2+D) (nw : 912/1000*S≤W) (wb : W^2≤n^2/4+n*D+S^2/10000) :
    S-W≤98/100 := by
  have sp : 0<S := by linarith only [np,dp,mass]
  have wz:=mul_self_le_mul_self (by positivity : 0≤912/1000*S) nw
  have ds : D≤412/1000*S := by
    by_contra! no
    have q:=mul_self_lt_mul_self (by positivity : 0≤412/1000*S) no
    nlinarith only [wz,wb,q,congrArg (fun r:ℝ=>r^2) mass,sq_nonneg S]
  linarith only [nw,hn,mass,ds]

lemma pair {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) (B : ℝ)
    {t : ℕ} (ht : 1≤t) {i j : Fin n} (ij : i≠j)
    (wp : 1/4≤‖point x B t‖) (ci : ⟪point x B t,x i⟫≤1/65536) (cj : ⟪point x B t,x j⟫≤1/65536)
    (gap : total x B t-‖point x B t‖≤98/100) : False := by
  let w:=point x B t
  let q:=coeff x B t
  let h:=fun k=>⟪w,x k⟫/‖w‖
  have positive : 0<‖w‖ := by linarith only [wp]
  have hb k : h k≤1 := (div_le_one positive).mpr ((real_inner_le_norm _ _).trans (by
    simpa using mul_le_mul_of_nonneg_left (hx k) positive.le))
  have weak k (hh : ⟪w,x k⟫≤1/65536) : h k≤1/128 :=
    (div_le_iff₀ positive).mpr (by linarith only [wp,hh])
  have ip : (∑ k,q k*⟪w,x k⟫)=‖w‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    conv_rhs => rhs;rw [show w=∑ k,q k • x k from point_eq x B t]
    simp only [inner_sum,real_inner_smul_right]
  have loss : (∑ k,q k*(1-h k))≤98/100 := by
    simp only [h,mul_sub,mul_one,Finset.sum_sub_distrib,←mul_div_assoc,←Finset.sum_div,ip,
      sq, mul_div_cancel_right₀ _ positive.ne']
    exact gap
  have sub:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k=>q k*(1-h k))
    (Finset.subset_univ ({i,j}:Finset (Fin n))) (fun k _ _=>mul_nonneg (coeff_nonneg x B t k) (sub_nonneg.mpr (hb k)))
  simp only [Finset.sum_insert (show i∉({j}:Finset (Fin n)) by simp [ij]),Finset.sum_singleton] at sub
  have lower k (h' : h k≤1/128) := mul_le_mul (show 1/2≤q k from SeparableLogisticTriple.initial_weight x B t ht k)
    (show 127/128≤1-h k by linarith only [h']) (by norm_num : (0:ℝ)≤127/128) (coeff_nonneg x B t k)
  linarith only [loss,sub,lower i (weak i ci),lower j (weak j cj)]

end LongTails.Proofs.SeparableLogisticFirstFaceSmallGeometry
