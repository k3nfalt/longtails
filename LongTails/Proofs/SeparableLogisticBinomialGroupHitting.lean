import LongTails.Algorithms.SeparableLogisticBinomialGroupRate
import LongTails.Proofs.SeparableLogisticGrowingStopping
import LongTails.Proofs.SeparableLogisticFourthCriticalInterval
import LongTails.Algorithms.SeparableLogisticFourthRate
import LongTails.Proofs.SeparableLogisticFourthCount
import LongTails.Proofs.SeparableLogisticBinomialHitting

import LongTails.Proofs.SeparableLogisticBinomialSpan

namespace LongTails.Proofs.SeparableLogisticBinomialGroupHitting

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticBinomialGroupRate
open SeparableLogisticTrajectory SeparableLogisticNormalization SeparableLogisticExecution
open scoped RealInnerProductSpace

lemma hit {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (r : ℕ) (rn : 0<r) (large : 2^30*((r:ℝ)+2)^4≤p.n)
    (near : (p.R/p.γ)^2≤((r:ℝ)+2)+(p.n:ℝ)^2/(((p.n:ℝ)-((r:ℝ)+2))^2-((r:ℝ)+2))+1/(128*(p.n:ℝ))) :
    0<rate p r ∧ loss D.val ((stoppedStep D.val (rate p r))^[count p r] 0)≤p.ε := by
  obtain ⟨hR,_,_,_,_,_,_⟩:=rows_scaled D hγ
  let x:=SeparableLogisticCriticalGeometry.row D.val
  have hx:=SeparableLogisticCriticalGeometry.row_norm D hR
  have hr k : signed D.val k=p.R • x k := by
    dsimp only [x,SeparableLogisticCriticalGeometry.row]
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  obtain ⟨u,hu,sep⟩:=SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R

  let k:ℝ:=r+2
  let C:=k+n^2/((n-k)^2-k)
  let a:=m/(2^20*n)
  let e:=m/(2^24*n*((r:ℝ)+8)^2)
  let κ:=16*e
  let d:=512*(max 0 (c-C)+a)
  let U:=2*(c+1)*n
  let Y:=Real.log (U/m)
  let K:=⌊Y/Real.log (3/2)⌋₊+1
  let J:=⌊Y/Real.log (1/(4*d))⌋₊+1
  let I:=⌊Real.log (4*(c+1))/Real.log (3/2)⌋₊+1
  let N:=2*max ((K+r).choose r) ((J+r+1).choose (r+1))
  let T:=count p r
  let θ:=e*m/(8*n*(T:ℝ))
  let B:=max (4*n/m) (4/(θ*e*m))
  have n1 : 1≤n := by dsimp only [n];exact_mod_cast p.n.pos
  have np : 0<n := zero_lt_one.trans_le n1
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have mu : m≤1/2 := min_le_left _ _
  have rp : 0≤(r:ℝ):=Nat.cast_nonneg _
  have k2 : 2≤k := by dsimp only [k];linarith only [rp]
  have kp : 0<k := by linarith only [k2]
  have ep : 0<e := by dsimp only [e];positivity
  have ap : 0<a := by dsimp only [a];positivity
  have kp' : 0<κ := mul_pos (by norm_num) ep
  have gp : 0<g := by dsimp only [g];positivity
  have cp : 0<c := by dsimp only [c];positivity
  have cg : c*g^2=1 := by dsimp only [c,g];field_simp
  change 2^30*k^4≤n at large
  change c≤C+1/(128*n) at near
  have wide : 10^6≤n := by nlinarith only [large,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) k2 4]
  have mult : n*a=m/2^20 := by dsimp only [a];field_simp
  have bill : 16*(k+6)^2*e=a := by dsimp only [a,e,k];field_simp;ring
  let h:=k*e+2*κ+2*r*(k+2)*e
  have hcap : h+e≤a := by
    dsimp only [h,κ]
    have kr : (r:ℝ)=k-2 := by dsimp only [k];ring
    rw [kr]
    nlinarith only [bill,mul_nonneg (sq_nonneg k) ep.le,mul_nonneg kp.le ep.le,ep]
  have cash : n*(h+e)≤1/4096 := by nlinarith only [mult,mul_le_mul_of_nonneg_left hcap np.le,mu,mp]
  have eu : e≤1 := by
    have h0 : 0≤h := by dsimp only [h];positivity
    nlinarith only [cash,mul_le_mul_of_nonneg_right n1 ep.le,mul_nonneg np.le h0]
  have gap : max 0 (c-C)≤1/(128*n) := max_le (by positivity) (by linarith only [near])
  have dp : 0<d := by dsimp only [d];positivity
  have nd : n*d≤5 := by
    have inv : n*(1/(128*n))=1/128 := by field_simp
    dsimp only [d]
    nlinarith only [mul_le_mul_of_nonneg_left gap np.le,mult,mu,inv]
  have du : 4*d<1 := by nlinarith only [nd,mul_le_mul_of_nonneg_right wide dp.le]
  obtain ⟨_,_,_,shift⟩:=SeparableLogisticGroupThreshold.scale k2 large
  change n*(C-(k+1))≤_ at shift
  have nl : 4*k+1≤n := by
    have level : k≤k^4 := by nlinarith only [sq_nonneg (k^2-1),mul_le_mul_of_nonneg_right k2 kp.le,k2]
    nlinarith only [large,level,k2]
  have cu : c≤k+2 := by
    have inv : n*(1/(128*n))=1/128 := by field_simp
    apply (mul_le_mul_iff_right₀ np).mp
    nlinarith only [shift,mul_le_mul_of_nonneg_left near np.le,inv,nl,k2]
  have kgu : κ≤g^2 := by
    apply (mul_le_mul_iff_right₀ cp).mp
    have a1 : a≤1 := by nlinarith only [mult,mul_le_mul_of_nonneg_right n1 ap.le,mu]
    dsimp only [κ];nlinarith only [mul_le_mul_of_nonneg_right cu ep.le,cg,bill,a1,mul_nonneg (sq_nonneg k) ep.le,mul_nonneg kp.le ep.le,ep]
  have tm : T=⌈2*U⌉₊+I*N+4 := rfl
  have tr : 1≤(T:ℝ) := by exact_mod_cast (show 1≤T by omega)
  have timePos : 0<(T:ℝ) := by linarith only [tr]
  have tp : 0<θ := by dsimp only [θ];positivity
  have bp : 0<B := (div_pos (mul_pos (by norm_num) np) mp).trans_le (le_max_left _ _)
  have bounded : 4*n≤B*m := (div_le_iff₀ mp).mp (le_max_left _ _)
  have cost : 4≤B*(θ*e*m) := (div_le_iff₀ (mul_pos (mul_pos tp ep) mp)).mp (le_max_right _ _)
  have hτ : 1/(B*θ)≤e*m/4 := (div_le_iff₀ (mul_pos bp tp)).mpr (by
    calc
      1≤B*(θ*e*m)/4 := (le_div_iff₀ (by norm_num)).mpr (by simpa only [one_mul] using cost)
      _=_ := by ring)
  have toll : 8*n*T*θ=e*m := by dsimp only [θ];field_simp
  have small : n*θ≤e*m/8 := by
    dsimp only [θ]
    have pp : 0<8*n*(T:ℝ) := by positivity
    rw [←mul_div_assoc,div_le_iff₀ pp]
    nlinarith only [mul_le_mul_of_nonneg_left tr (show 0≤n*e*m by positivity)]
  have work : 2*n*T/B≤e*m^2 := (div_le_iff₀ bp).mpr (by
    have haveMass:=mul_le_mul_of_nonneg_right cost (show 0≤8*n*(T:ℝ) by positivity)
    have equiv : B*(θ*e*m)*(8*n*(T:ℝ))=B*(e*m)^2 := by
      rw [show B*(θ*e*m)*(8*n*(T:ℝ))=B*(e*m)*(8*n*T*θ) by ring,toll];ring
    rw [equiv] at haveMass
    nlinarith only [haveMass,mul_le_mul_of_nonneg_right eu (show 0≤B*e*m^2 by positivity),mul_nonneg np.le (Nat.cast_nonneg T : (0:ℝ)≤T)])
  have wake : 2/(B*θ)+n*θ≤e*m := by rw [show 2/(B*θ)=1/(B*θ)+1/(B*θ) by ring];linarith only [hτ,small,mul_nonneg ep.le mp.le]
  have hs k : g≤⟪u,x k⟫ := by
    have h:=sep k
    rw [hr k,real_inner_smul_right] at h
    exact (div_le_iff₀ hR).mpr (by linarith only [h])
  change 0<B*n/p.R^2 ∧ _
  refine ⟨by positivity,?_⟩
  by_contra! miss
  have mass t (ht : t<T) : m≤∑ i,weight x B t i := by
    have fail : p.ε<loss D.val ((step D.val (B*n/p.R^2))^[t] 0) :=
      lt_of_not_ge fun h=>miss.not_ge (stopped_reaches D.val _ ht.le h)
    rw [path_scaled D.val x hR.ne' hr B t] at fail
    unfold loss at fail
    simp_rw [score_scaled D.val x hR.ne' hr B] at fail
    rw [lt_div_iff₀ np] at fail
    simpa [m,n,Fintype.card_fin] using mass_of_failure x B p.ε t (by simpa [mul_comm] using fail)
  have cap:=total_bound_factor x u B gp hu hs hx mp bp (by norm_num : (0:ℝ)≤1/2) (by linarith only [bounded,n1]) T mass
  rw [Fintype.card_fin,le_div_iff₀ (sq_pos_of_pos gp)] at cap
  have cap' : total x B T≤U := by
    dsimp only [U]
    nlinarith only [mul_le_mul_of_nonneg_right cap cp.le,congrArg (fun z:ℝ=>total x B T*z) cg,np, mul_nonneg cp.le np.le]
  have up : 0<U := by dsimp only [U];positivity

  have dbl : (1:ℝ)+1/2=3/2 := by norm_num
  have kbound:=SeparableLogisticBinomialHitting.grow (δ:=1/2) up mp (by norm_num)
  rw [dbl] at kbound
  have bpos : 0<1/(4*d)-1 := sub_pos.mpr ((lt_div_iff₀ (by positivity)).mpr (by linarith only [du]))
  have jbound:=SeparableLogisticBinomialHitting.grow up mp bpos
  rw [show 1+(1/(4*d)-1)=1/(4*d) by ring] at jbound
  have ibound:=SeparableLogisticBinomialHitting.grow (u:=4*(c+1)) (m:=1) (δ:=1/2) (by positivity) zero_lt_one (by norm_num)
  rw [dbl,div_one,mul_one] at ibound
  change 4*(c+1)<(3/2:ℝ)^I at ibound
  have scales : U<(3/2:ℝ)^I*((p.n:ℝ)/2) := by change U<(3/2:ℝ)^I*(n/2);dsimp only [U];nlinarith only [mul_lt_mul_of_pos_right ibound np]
  have time : 2*U+(3+I*N:ℕ)<T := by rw [tm];push_cast;linarith only [Nat.le_ceil (2*U)]
  obtain ⟨σ,order,start,late,feasible,slow⟩:=SeparableLogisticGrowingStopping.select_at (δ:=1/2) x (by norm_num) bp.le N I T cap' time (by simpa only [dbl] using scales)
  have gu : g≤1 := by
    let i:Fin p.n:=0
    exact (hs i).trans ((real_inner_le_norm _ _).trans (by rw [hu,one_mul];exact hx i))
  have kw : κ≤1 := kgu.trans (by nlinarith only [pow_le_pow_left₀ gp.le gu 2])
  have toll : 8*n*T*θ=e*m := by dsimp only [θ];field_simp
  have cheap : (k+1)*e≤d := by
    dsimp only [d]
    nlinarith only [bill,ep,mul_nonneg (sq_nonneg k) ep.le,mul_nonneg kp.le ep.le,le_max_left 0 (c-C),ap]
  have loop : (k+1)*(1/(B*θ)+n*T*θ)≤d*m := by
    have bound : 1/(B*θ)+n*T*θ≤e*m := by nlinarith only [hτ,toll,mul_nonneg ep.le mp.le]
    nlinarith only [mul_le_mul_of_nonneg_left bound (by linarith only [k2] : 0≤k+1),mul_le_mul_of_nonneg_right cheap mp.le]
  apply SeparableLogisticBinomialSpan.bound x hx u hu gp gu cg hs rn bp tp mp (by linarith only [mu]) kp' kw kgu ep.le ep.le
    (by dsimp only [κ];nlinarith only [small,mul_nonneg ep.le mp.le]) dp (by dsimp only [κ];nlinarith only [hτ,mul_nonneg ep.le mp.le])
    wake (by linarith only [bounded,n1]) K J T work (by nlinarith only [toll,mul_nonneg ep.le mp.le]) mass cap' kbound jbound
    large cash near (by dsimp only [d];linarith only [hcap]) loop σ order start late feasible (by change 2*(total x B (σ N)-total x B (σ 0))≤total x B (σ 0);linarith only [slow])

end LongTails.Proofs.SeparableLogisticBinomialGroupHitting
