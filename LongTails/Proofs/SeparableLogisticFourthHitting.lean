import LongTails.Algorithms.SeparableLogisticFourthRate
import LongTails.Proofs.SeparableLogisticFourthCount
import LongTails.Proofs.SeparableLogisticBinomialHitting

namespace LongTails.Proofs.SeparableLogisticFourthHitting

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticFourthRate
open SeparableLogisticTrajectory SeparableLogisticNormalization SeparableLogisticExecution
open scoped RealInnerProductSpace

lemma hit {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (large : (10:ℝ)^6≤p.n) (range : (p.n:ℝ)*((p.R/p.γ)^2-4)≤11/2) :
    0<rate p ∧ loss D.val ((stoppedStep D.val (rate p))^[count p] 0)≤p.ε := by
  obtain ⟨hR,x,_,_,hx,_,hr⟩:=rows_scaled D hγ
  obtain ⟨u,hu,sep⟩:=SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  let e:=1/(16000*n)
  let κ:=1/(1000*n)
  let K:=⌊Real.log (10*n/m)/Real.log (3/2)⌋₊+1
  let T:=count p
  let θ:=e*m/(8*n*(T:ℝ))
  let B:=max (2*n/m) (4/(θ*e*m))
  have np : 0<n := by linarith only [large]
  have gp : 0<g := by dsimp only [g];positivity
  have cp : 0<c := by dsimp only [c];positivity
  have cg : c*g^2=1 := by dsimp only [c,g];field_simp
  have cu : c≤5 := by
    by_contra! more
    nlinarith only [mul_lt_mul_of_pos_left more np,range,large]
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have ep : 0<e := by dsimp only [e];positivity
  have kp : 0<κ := by dsimp only [κ];positivity
  have ku : κ≤1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith only [large])
  have scale : κ=16*e := by dsimp only [κ,e];ring
  have eu : e≤1 := by linarith only [ku,scale]
  have thermal : n*(3*e+2*κ)≤1/10 := by dsimp only [e,κ];field_simp;linarith only [np]
  have tm : T=20*(p.n:ℕ)+8*(K+3)+2 := by dsimp only [T,count,K,n,m];omega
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
  have size : n*θ≤κ*m/8 := by nlinarith only [small,scale,mul_nonneg ep.le mp.le,congrArg (fun z:ℝ=>z*m) scale]
  have coal : 1/(B*θ)≤κ*m/4 := by nlinarith only [hτ,mul_nonneg ep.le mp.le,congrArg (fun z:ℝ=>z*m) scale]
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
  have cap:=total_bound x u B gp hu hs hx mp (by linarith only [bounded,large]) T mass
  rw [Fintype.card_fin,le_div_iff₀ (sq_pos_of_pos gp)] at cap
  have cap' : total x B T≤10*n := by
    nlinarith only [mul_le_mul_of_nonneg_right cap cp.le,congrArg (fun z:ℝ=>total x B T*z) cg,
      mul_le_mul_of_nonneg_left cu np.le]
  apply SeparableLogisticFourthCount.window x bp tm cap' np kbound mass
  intro s t start st late fs ft amount slow
  exact SeparableLogisticFourthInterval.growth x hx u hu gp cp cg hs large range cu bp tp mp kp ku ep.le thermal
    size coal wake bounded start st late work mass fs ft amount slow

end LongTails.Proofs.SeparableLogisticFourthHitting
