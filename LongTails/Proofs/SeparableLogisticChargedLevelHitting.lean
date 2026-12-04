import LongTails.Algorithms.SeparableLogisticChargedLevelRate
import LongTails.Proofs.SeparableLogisticGrowingStopping
import LongTails.Proofs.SeparableLogisticChargedLevelWindow
import LongTails.Proofs.SeparableLogisticFourthCriticalInterval
import LongTails.Algorithms.SeparableLogisticFourthRate
import LongTails.Proofs.SeparableLogisticFourthCount
import LongTails.Proofs.SeparableLogisticBinomialHitting

namespace LongTails.Proofs.SeparableLogisticChargedLevelHitting

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticChargedLevelRate
open SeparableLogisticTrajectory SeparableLogisticNormalization SeparableLogisticExecution
open scoped RealInnerProductSpace

lemma tuned (K r : ℕ) :
    let j0:=depth K r
    let n0:ℕ:=2^(j0+1)
    let δ:ℝ:=1/2^j0
    let α:=growth K r
    let ζ:ℝ:=(j0:ℝ)/2
    let R:=base K r
    0<δ ∧ δ*2^j0≤1 ∧ δ≤1/2 ∧ 2≤(n0:ℝ)*δ ∧ 0<n0 ∧ 1≤j0 ∧ 1≤α ∧ 1≤ζ ∧ 2≤R ∧ ζ^n0≤R ∧
      1≤(α-1)*R*ζ ∧ R+1+α^(j0-1)≤α^j0*R := by
  intro j0 n0 δ α ζ R
  have j2 : 2≤j0 := le_max_left _ _
  have j2r : (2:ℝ)≤(j0:ℝ) := by exact_mod_cast j2
  have R2 : 2≤R := (le_max_left _ _).trans (le_max_left _ _)
  have Rp : ζ^n0≤R := (le_max_right _ _).trans (le_max_left _ _)
  have pw : (0:ℝ)<2^j0 := by positivity
  have p4 : (4:ℝ)≤2^j0 := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) j2
    norm_num at this ⊢; exact this
  let u:=2/((j0:ℝ)*(R-1))
  have up : 0<u := by dsimp only [u]; exact div_pos (by norm_num) (mul_pos (by linarith only [j2r]) (by linarith only [R2]))
  have ue : u*((j0:ℝ)*(R-1))=2 := div_mul_cancel₀ _ (mul_pos (by linarith only [j2r]) (by linarith only [R2])).ne'
  have αe : α=1+u := rfl
  refine ⟨by positivity,(one_div_mul_cancel pw.ne').le,?_,?_,by positivity,by omega,by linarith only [αe,up],
    by dsimp only [ζ]; linarith only [j2r],R2,Rp,?_,?_⟩
  · rw [div_le_div_iff₀ pw (by norm_num)]; linarith only [p4]
  · dsimp only [n0,δ]; push_cast; rw [pow_succ]; field_simp; exact le_rfl
  · rw [αe,show 1+u-1=u by ring]
    dsimp only [ζ]
    nlinarith only [ue,up,j2r,R2,mul_pos up (show (0:ℝ)<j0 by linarith only [j2r])]
  · obtain ⟨i,hi⟩ : ∃ i,j0=i+1 := ⟨j0-1,by omega⟩
    have bern := one_add_mul_le_pow (show (-2:ℝ)≤u by linarith only [up]) i
    rw [show j0-1=i by omega,hi,pow_succ,αe]
    have ie : (j0:ℝ)=(i:ℝ)+1 := by rw [hi]; push_cast; rfl
    rw [ie] at ue
    have i0 : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg _
    have yp : 0<(1+u)^i := by positivity
    nlinarith only [bern,ue,up,R2,i0,mul_nonneg i0 up.le,
      mul_le_mul_of_nonneg_right bern (show 0≤R-1+u*R by nlinarith only [up,R2])]

lemma hit {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (r : ℕ) (near : (p.R/p.γ)^2≤((r:ℝ)+4)+1/256) (low : (r:ℝ)+3≤(p.R/p.γ)^2)
    (five : 5≤(p.R/p.γ)^2) :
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
  let v:ℝ:=r
  let e:=m/(4096*n*(v+9))
  let d:=max 0 (c-(v+4))+(v+9)*e
  let U:=2*(c+1)*n
  let Y:=Real.log (U/m)
  let K:=⌊Y/Real.log 2⌋₊+1
  let J:=⌊Y/Real.log (1+1/(128*d))⌋₊+1
  let I:=⌊Real.log (4*(c+1))/Real.log 2⌋₊+1
  let W:=⌊Y/Real.log (1/(16*d))⌋₊+1
  let N:=⌈cost (flat K r) J (Y/Real.log (3/2)) (Y/Real.log (1/(16*d))) r W⌉₊+1
  let T:=count p r
  let θ:=e*m/(8*n*(T:ℝ))
  let B:=max (4*n/m) (4/(θ*e*m))
  have n1 : 1≤n := by dsimp only [n];exact_mod_cast p.n.pos
  have np : 0<n := zero_lt_one.trans_le n1
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have mu : m≤1/2 := min_le_left _ _
  have ep : 0<e := by dsimp only [e];positivity
  have vp : 0≤v := Nat.cast_nonneg _
  have v9 : 0<v+9 := by linarith only [vp]
  have es : (v+9)*e≤1/4096 := by
    dsimp only [e]
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right n1 v9.le,mul_le_mul_of_nonneg_left mu v9.le,vp]
  have ed : e≤d := by dsimp only [d];nlinarith only [le_max_left 0 (c-(v+4)),mul_nonneg vp ep.le,ep]
  have dp:=ep.trans_le ed
  change c≤v+4+1/256 at near
  have ds : d≤1/128 := by
    have positive : max 0 (c-(v+4))≤1/256 := max_le (by norm_num) (by linarith only [near])
    dsimp only [d];linarith only [es,positive]
  have gp : 0<g := by dsimp only [g];positivity
  have cp : 0<c := by dsimp only [c];positivity
  have cg : c*g^2=1 := by dsimp only [c,g];field_simp
  have geom : v+4+(v+8)*e-(v+4)^2*g^2≤8*d := by
    have h : v+4-(v+4)^2*g^2≤c-(v+4) := by
      apply (mul_le_mul_iff_right₀ cp).mp
      nlinarith only [congrArg (fun z:ℝ=>(v+4)^2*z) cg,sq_nonneg (c-(v+4))]
    dsimp only [d]
    linarith only [h,le_max_right 0 (c-(v+4)),le_max_left 0 (c-(v+4)),mul_nonneg v9.le ep.le,ep]
  have gap : v+5+(v+9)*e+3/4≤(v+5)^2*g^2 := by
    have h : v+5+4/5≤(v+5)^2*g^2 := by
      apply (mul_le_mul_iff_right₀ cp).mp
      nlinarith only [mul_le_mul_of_nonneg_right near (by linarith only [vp] : 0≤v+5+4/5),congrArg (fun z:ℝ=>(v+5)^2*z) cg,vp]
    linarith only [es,h]
  have eu : e≤1 := by nlinarith only [es,mul_nonneg vp ep.le,ep]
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
  have _wake : 2/(B*θ)+n*θ≤e*m := by rw [show 2/(B*θ)=1/(B*θ)+1/(B*θ) by ring];linarith only [hτ,small,mul_nonneg ep.le mp.le]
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
  have jbound:=SeparableLogisticBinomialHitting.grow (δ:=1/(128*d)) up mp (by positivity)
  change U<(1+1/(128*d))^J*m at jbound
  have wb:=SeparableLogisticBinomialHitting.grow (δ:=1/(16*d)-1) up mp
    (sub_pos.mpr ((one_lt_div (by positivity)).mpr (by linarith only [ds])))
  rw [show 1+(1/(16*d)-1)=1/(16*d) by ring] at wb
  change U<(1/(16*d))^W*m at wb
  have kbound:=SeparableLogisticBinomialHitting.grow (δ:=1) up mp zero_lt_one
  norm_num only [show (1:ℝ)+1=2 by norm_num] at kbound
  change U<(2:ℝ)^K*m at kbound
  have ibound:=SeparableLogisticBinomialHitting.grow (u:=4*(c+1)) (m:=1) (δ:=1) (by positivity) zero_lt_one zero_lt_one
  norm_num only [show (1:ℝ)+1=2 by norm_num,div_one,mul_one] at ibound
  change 4*(c+1)<(2:ℝ)^I at ibound
  have scales : U<(2:ℝ)^I*(p.n:ℝ)/2 := by
    change U<(2:ℝ)^I*n/2
    dsimp only [U];nlinarith only [mul_lt_mul_of_pos_right ibound np]
  have time : 2*U+(3+I*N:ℕ)<T := by
    rw [tm];push_cast
    linarith only [Nat.le_ceil (2*U)]
  obtain ⟨σ,order,start,late,feasible,slow⟩:=SeparableLogisticGrowingStopping.select x bp.le N I T cap' time (by linarith only [scales])
  let S:=total x B (σ 0)
  have ms : m≤S := by
    have z:=SeparableLogisticChainRoot.first_mass x B start
    rw [Fintype.card_fin] at z
    change n/2≤S at z;linarith only [mu,n1,z]
  have sp : 0<S := mp.trans_le ms
  obtain ⟨vec,sm,norm,_,scale⟩:=SeparableLogisticFourthInterval.scaled x hx u hs
      (coeff x B (σ 0)) (coeff_nonneg x B (σ 0)) sp rfl (point x B (σ 0)) (point_eq x B (σ 0)).symm
  let root : SeparableLogisticReferenceChain.Chain x B m 0 e (σ 0) 1 := by
    refine ⟨S,ms,fun k=>coeff x B (σ 0) k/S,fun k=>div_nonneg (coeff_nonneg _ _ _ _) sp.le,by simpa only [Nat.cast_one] using sm,?_,?_⟩
    · rw [←vec,Nat.cast_one,sub_zero,one_mul]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) norm 2,ep]
    · intro k
      rw [←vec,←real_inner_smul_left,scale]
  obtain ⟨u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12⟩:=tuned K r
  have bound:=SeparableLogisticChargedLevelWindow.length D hR hγ bp tp ep ed ds mp small hτ J K T work jbound kbound mass
    r 1 σ order N (Nat.succ_le_succ (Nat.zero_le _)) late
    (by simp only [Nat.cast_one];change 1+v+3-0+(1+v+7)*e-(1+v+3)^2*g^2≤8*d;nlinarith only [geom])
    (by simp only [Nat.cast_one];change 1+v+4-0+(1+v+8)*e+3/4≤(1+v+4)^2*g^2;nlinarith only [gap])
    ((total_mono x B (by omega : σ N≤T)).trans cap') feasible root slow W (by
      have s0 : 0≤total x B (σ 0) := Finset.sum_nonneg fun k _=>coeff_nonneg _ _ _ _
      have h:=(total_mono x B (by omega : σ N≤T)).trans cap'
      change total x B (σ N)-total x B (σ 0)<_
      linarith only [s0,h,wb])
    (depth K r) (2^(depth K r+1)) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (by
      change c≤v+4+1/256 at near
      change v+3≤c at low
      change 5≤c at five
      push_cast
      change (2*(1+v)+9)*g^2≤3
      nlinarith only [cg,low,five,sq_nonneg g,mul_le_mul_of_nonneg_right low (sq_nonneg g),
        mul_le_mul_of_nonneg_right five (sq_nonneg g)])
  let C:=LongTails.Algorithms.SeparableLogisticChargedLevelRate.cost (flat K r) J (Y/Real.log (3/2)) (Y/Real.log (1/(16*d))) r W
  change (N:ℝ)≤C at bound
  have nn : N=⌈C⌉₊+1 := rfl
  rw [nn,Nat.cast_succ] at bound
  linarith only [bound,Nat.le_ceil C]

end LongTails.Proofs.SeparableLogisticChargedLevelHitting
