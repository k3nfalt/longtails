import LongTails.Algorithms.SeparableLogisticFourthPulseRate
import LongTails.Proofs.SeparableLogisticFourthPulseChronology
import LongTails.Proofs.SeparableLogisticFourthCriticalInterval
import LongTails.Algorithms.SeparableLogisticFourthRate
import LongTails.Proofs.SeparableLogisticFourthCount
import LongTails.Proofs.SeparableLogisticBinomialHitting

namespace LongTails.Proofs.SeparableLogisticFourthPulseHitting

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticFourthPulseRate
open SeparableLogisticTrajectory SeparableLogisticNormalization SeparableLogisticExecution
open scoped RealInnerProductSpace

lemma hit {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (near : (p.R/p.γ)^2≤4+1/256) :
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
  let e:=m/(1024*n)
  let d:=max 0 (c-4)+e
  let Y:=Real.log (10*n/m)
  let K:=⌊Y/Real.log (3/2)⌋₊+1
  let J:=⌊Y/Real.log (1+1/(128*d))⌋₊+1
  let N:=K+(J+5)^2+3
  let T:=count p
  let θ:=e*m/(8*n*(T:ℝ))
  let B:=max (2*n/m) (4/(θ*e*m))
  have n1 : 1≤n := by dsimp only [n];exact_mod_cast p.n.pos
  have np : 0<n := zero_lt_one.trans_le n1
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have mu : m≤1/2 := min_le_left _ _
  have ep : 0<e := by dsimp only [e];positivity
  have ed : e≤d := by dsimp only [d];linarith only [le_max_left 0 (c-4)]
  have dp:=ep.trans_le ed
  have es : e≤1/1024 := (div_le_iff₀ (by positivity)).mpr (by linarith only [n1,mu])
  change c≤4+1/256 at near
  have ds : d≤1/128 := by
    have pos : max 0 (c-4)≤1/256 := max_le (by norm_num) (by linarith only [near])
    dsimp only [d];linarith only [es,pos]
  have gp : 0<g := by dsimp only [g];positivity
  have cp : 0<c := by dsimp only [c];positivity
  have cg : c*g^2=1 := by dsimp only [c,g];field_simp
  have cu : c≤5 := by linarith only [near]
  have gap : 6≤25*g^2 := by apply (mul_le_mul_iff_right₀ cp).mp;nlinarith only [cg,near]
  have geom : 4-16*g^2≤d := by
    have h : 4-16*g^2≤c-4 := by apply (mul_le_mul_iff_right₀ cp).mp;nlinarith only [cg,sq_nonneg (c-4)]
    dsimp only [d];linarith only [h,le_max_right 0 (c-4),ep]
  have eu : e≤1 := by linarith only [es]
  have tm : T=20*(p.n:ℕ)+8*(K+N+1)+2 := by
    dsimp only [T,count,K,N,Y,J,d,e,m,n,c]
    omega
  have tr : 1≤(T:ℝ) := by exact_mod_cast (show 1≤T by omega)
  have timePos : 0<(T:ℝ) := by linarith only [tr]
  have tp : 0<θ := by dsimp only [θ];positivity
  have bp : 0<B := (div_pos (mul_pos (by norm_num) np) mp).trans_le (le_max_left _ _)
  have bounded : 2*n≤B*m := (div_le_iff₀ mp).mp (le_max_left _ _)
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
  have cap:=total_bound x u B gp hu hs hx mp (by linarith only [bounded,n1]) T mass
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
  apply SeparableLogisticFourthCount.delayed x bp (by dsimp only [N];omega : 1≤N) tm cap' np kbound mass
  intro σ t order start last feasible late fs ft amount slow
  exfalso
  have bound:=SeparableLogisticFourthPulseChronology.length D hR hγ bp tp ep ed ds mp geom gap small hτ wake
    σ order N J T (by dsimp only [N];omega) (by omega) work jbound ((total_mono x B (last.trans (by omega))).trans cap') mass feasible
    (by have z:=total_mono x B last;change 2*(total x B (σ N)-total x B (σ 0))≤_;linarith only [slow,z])
  change (N:ℝ)≤(J+4:ℕ)+1+Y/Real.log (3/2)+(J+4:ℕ)*(Y/Real.log (1/(16*d))) at bound
  have prod:=mul_le_mul_of_nonneg_left (smallLog.trans Jlt.le) (Nat.cast_nonneg (α:=ℝ) (J+4))
  dsimp only [N] at bound
  push_cast at bound prod
  nlinarith only [bound,prod,Klt,Nat.cast_nonneg (α:=ℝ) J]

end LongTails.Proofs.SeparableLogisticFourthPulseHitting
