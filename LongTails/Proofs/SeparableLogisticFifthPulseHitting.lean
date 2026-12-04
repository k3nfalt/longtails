import LongTails.Algorithms.SeparableLogisticFifthPulseRate
import LongTails.Proofs.SeparableLogisticCubicWindow
import LongTails.Proofs.SeparableLogisticFourthCriticalInterval
import LongTails.Algorithms.SeparableLogisticFourthRate
import LongTails.Proofs.SeparableLogisticFourthCount
import LongTails.Proofs.SeparableLogisticBinomialHitting

namespace LongTails.Proofs.SeparableLogisticFifthPulseHitting

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticFifthPulseRate
open SeparableLogisticTrajectory SeparableLogisticNormalization SeparableLogisticExecution
open scoped RealInnerProductSpace

lemma hit {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (near : (p.R/p.γ)^2≤5+1/256) :
    0<rate p ∧ loss D.val ((stoppedStep D.val (rate p))^[count p] 0)≤p.ε := by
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
  let e:=m/(4096*n)
  let d:=max 0 (c-5)+16*m/(4096*n)
  let Y:=Real.log (10*n/m)
  let K:=⌊Y/Real.log (3/2)⌋₊+1
  let J:=⌊Y/Real.log (1+1/(128*d))⌋₊+1
  let N:=32*((K+5)^2+(J+5)^3)
  let T:=count p
  let θ:=e*m/(8*n*(T:ℝ))
  let B:=max (4*n/m) (4/(θ*e*m))
  have n1 : 1≤n := by dsimp only [n];exact_mod_cast p.n.pos
  have np : 0<n := zero_lt_one.trans_le n1
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have mu : m≤1/2 := min_le_left _ _
  have ep : 0<e := by dsimp only [e];positivity
  have dvalue : d=max 0 (c-5)+16*e := by dsimp only [d,e];ring
  have ed : e≤d := by rw [dvalue];linarith only [le_max_left 0 (c-5),ep]
  have dp:=ep.trans_le ed
  have es : e≤1/4096 := (div_le_iff₀ (by positivity)).mpr (by linarith only [n1,mu])
  change c≤5+1/256 at near
  have ds : d≤1/128 := by
    have pos : max 0 (c-5)≤1/256 := max_le (by norm_num) (by linarith only [near])
    rw [dvalue];linarith only [es,pos]
  have gp : 0<g := by dsimp only [g];positivity
  have cp : 0<c := by dsimp only [c];positivity
  have cg : c*g^2=1 := by dsimp only [c,g];field_simp
  have cu : c≤6 := by linarith only [near]
  have gap : 6+10*e+3/4≤36*g^2 := by
    have z : 7≤36*g^2 := by apply (mul_le_mul_iff_right₀ cp).mp;nlinarith only [cg,near]
    linarith only [z,es]
  have geom : 5+9*e-25*g^2≤8*d := by
    have h : 5-25*g^2≤c-5 := by apply (mul_le_mul_iff_right₀ cp).mp;nlinarith only [cg,sq_nonneg (c-5)]
    rw [dvalue];linarith only [h,le_max_right 0 (c-5),le_max_left 0 (c-5),ep]
  have eu : e≤1 := by linarith only [es]
  have tm : T=20*(p.n:ℕ)+8*(K+(N+1)+1)+2 := by
    dsimp only [T,count,K,N,Y,J,d,e,m,n,c]
    omega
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
  have kbound := SeparableLogisticBinomialHitting.grow (δ:=1/2) (show 0<10*n by positivity) mp (by norm_num)
  rw [show (1:ℝ)+1/2=3/2 by norm_num] at kbound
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
  have cap' : total x B T≤10*n := by
    nlinarith only [mul_le_mul_of_nonneg_right cap cp.le,congrArg (fun z:ℝ=>total x B T*z) cg,
      mul_le_mul_of_nonneg_left cu np.le]
  have jbound:=SeparableLogisticBinomialHitting.grow (δ:=1/(128*d)) (show 0<10*n by positivity) mp (by positivity)
  change 10*n<(1+1/(128*d))^J*m at jbound
  have grown : 1<1+1/(128*d) := by linarith only [show 0<1/(128*d) by positivity]
  have logr:=Real.log_pos grown
  have comp : 1+1/(128*d)≤1/(16*d) := by
    rw [le_div_iff₀ (by positivity)]
    have exact' : (1+1/(128*d))*(16*d)=16*d+1/8 := by field_simp;ring
    linarith only [ds,exact']
  have smallLog : Y/Real.log (1/(16*d))≤Y/Real.log (1+1/(128*d)) :=
    div_le_div_of_nonneg_left (Real.log_nonneg ((le_div_iff₀ mp).mpr (by linarith only [n1,mu]))) logr
      (Real.log_le_log (zero_lt_one.trans grown) comp)
  have Jlt : Y/Real.log (1+1/(128*d))<(J:ℝ) := by
    simpa only [J,Nat.cast_succ] using Nat.lt_floor_add_one (Y/Real.log (1+1/(128*d)))
  have Klt : Y/Real.log (3/2)<(K:ℝ) := by
    simpa only [K,Nat.cast_succ] using Nat.lt_floor_add_one (Y/Real.log (3/2))
  have dyadic : 10*n<(2:ℝ)^K*m := by
    exact kbound.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num : (3/2:ℝ)≤2) K) mp.le)
  apply SeparableLogisticFourthCount.delayed x bp (by omega : 1≤N+1) tm cap' np kbound mass
  intro σ t order start last feasible late fs ft amount slow
  exfalso
  have endN := (order.monotone (Nat.le_succ N)).trans last
  let S:=total x B (σ 0)
  have ms : m≤S := by change m≤total x B (σ 0);linarith only [amount,slow,mp]
  have sp : 0<S := mp.trans_le ms
  obtain ⟨vec,sm,norm,_,scale⟩:=SeparableLogisticFourthInterval.scaled x hx u hs
      (coeff x B (σ 0)) (coeff_nonneg x B (σ 0)) sp rfl (point x B (σ 0)) (point_eq x B (σ 0)).symm
  let root : SeparableLogisticReferenceChain.Chain x B m 0 e (σ 0) 1 := by
    refine ⟨S,ms,fun k=>coeff x B (σ 0) k/S,fun k=>div_nonneg (coeff_nonneg _ _ _ _) sp.le,by simpa only [Nat.cast_one] using sm,?_,?_⟩
    · rw [←vec,Nat.cast_one,sub_zero,one_mul]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) norm 2,ep]
    · intro k
      rw [←vec,←real_inner_smul_left,scale]
  have bound:=SeparableLogisticCubicWindow.length D hR hγ bp tp ep ed ds mp (by norm_num;dsimp only [g] at geom;linarith only [geom]) (by norm_num;exact gap) small hτ
    σ order N J K T (by change 0<N;dsimp only [N];positivity) (by omega) work jbound dyadic
    ((total_mono x B (endN.trans (by omega))).trans cap') mass (fun i hi=>feasible i (by omega)) root
    (by have z:=total_mono x B endN;change _≤S;dsimp only [S] at *;linarith only [slow,z,sp])
  have vol : SeparableLogisticBinomialCount.volume K 1=K+1 := by
    simp [SeparableLogisticBinomialCount.volume,Finset.sum_range_succ,Nat.add_comm]
  rw [vol] at bound
  let a:ℝ:=2*((K:ℝ)+1)
  let b:ℝ:=(J:ℝ)+4+2+Y/Real.log (3/2)+((J:ℝ)+4)*(Y/Real.log (1/(16*d)))
  push_cast at bound
  change (N:ℝ)≤1+max a b+a*(Y/Real.log (3/2))+b*(Y/Real.log (1/(16*d))) at bound
  have Yp : 0≤Y := Real.log_nonneg ((le_div_iff₀ mp).mpr (by linarith only [n1,mu]))
  have den : 0<Real.log (1/(16*d)) := Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith only [ds]))
  have w:=smallLog.trans Jlt.le
  have bpos : 0≤b := by dsimp only [b];positivity
  have apos : 0≤a := by dsimp only [a];positivity
  have bnd : b≤(K:ℝ)+((J:ℝ)+6)^2 := by
    have z:=mul_le_mul_of_nonneg_left w (by positivity : 0≤(J:ℝ)+4)
    dsimp only [b];nlinarith only [z,Klt,Nat.cast_nonneg (α:=ℝ) J]
  have mnd : max a b≤a+b := max_le (by linarith only [bpos]) (by linarith only [apos])
  have la:=mul_le_mul_of_nonneg_left Klt.le apos
  have lb:=mul_le_mul bnd w (div_nonneg Yp den.le) (by positivity)
  dsimp only [a] at la mnd bound
  dsimp only [N] at bound
  push_cast at bound
  nlinarith only [bound,mnd,la,lb,bnd,sq_nonneg ((K:ℝ)-J),Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) J,
    sq_nonneg (K:ℝ),sq_nonneg (J:ℝ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) J) 3]

end LongTails.Proofs.SeparableLogisticFifthPulseHitting
