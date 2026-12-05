import LongTails.Algorithms.SeparableLogisticFifthInnerRate
import LongTails.Proofs.SeparableLogisticTouchWindows
import LongTails.Proofs.SeparableLogisticFifthInterval
import LongTails.Proofs.SeparableLogisticNestedStretches
import LongTails.Proofs.SeparableLogisticActiveWindows
import LongTails.Algorithms.SeparableLogisticFourthRate
import LongTails.Proofs.SeparableLogisticFourthCount
import LongTails.Proofs.SeparableLogisticBinomialHitting

namespace LongTails.Proofs.SeparableLogisticFifthInnerHitting

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticFifthInnerRate
open SeparableLogisticTrajectory SeparableLogisticNormalization SeparableLogisticExecution
open scoped RealInnerProductSpace

lemma hit {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (large : (10:ℝ)^6≤p.n) (near : (p.R/p.γ)^2≤4+(p.n:ℝ)^2/(((p.n:ℝ)-4)^2-4)+1/(100*(p.n:ℝ))) :
    0<rate p ∧ loss D.val ((stoppedStep D.val (rate p))^[count p] 0)≤p.ε := by
  obtain ⟨hR,x,_,_,hx,_,hr⟩:=rows_scaled D hγ
  obtain ⟨u,hu,sep⟩:=SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  let C:=4+n^2/((n-4)^2-4)
  let τ:=m/(2^26*n)
  let d:=max 0 (c-C)
  let δ:=2^18*(d+τ)
  let b:=1/(20*δ)
  let J:=⌊Real.log (10*n/m)/Real.log b⌋₊+1
  let e:=τ/(16000*n)
  let κ:=τ/(1000*n)
  let K:=⌊Real.log (10*n/m)/Real.log (3/2)⌋₊+1
  let T:=count p
  let θ:=e*m/(8*n*(T:ℝ))
  let B:=max (4*n/m) (4/(θ*e*m))
  change (10:ℝ)^6≤n at large
  have np : 0<n := by linarith only [large]
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have mu : m≤1/2 := min_le_left _ _
  have tpos : 0<τ := by dsimp only [τ];positivity
  have tt : τ≤1/(2^26*n) := div_le_div_of_nonneg_right (by linarith only [mu]) (by positivity)
  have tu : τ≤1/1000 := tt.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [large]))
  change c≤C+1/(100*n) at near
  have dn : 0≤d := le_max_left _ _
  have du : d≤1/(100*n) := max_le (by positivity) (by linarith only [near])
  have dp : 0<δ := by dsimp only [δ];linarith only [dn,tpos]
  have dsmall : 20*δ≤1/2 := by
    have dt:=(le_div_iff₀ (by positivity)).mp du
    have st:=(le_div_iff₀ (by positivity)).mp tt
    apply (mul_le_mul_iff_right₀ np).mp
    dsimp only [δ]
    nlinarith only [dt,st,large]
  have b2 : 2≤b := (le_div_iff₀ (by positivity)).mpr (by linarith only [dsmall])
  have big:=SeparableLogisticBinomialHitting.grow (u:=10*n) (m:=m) (δ:=b-1) (by positivity) mp (by linarith only [b2])
  rw [show 1+(b-1)=b by ring] at big
  change 10*n<b^J*m at big
  have kd : 0<(n-4)^2-4 := by nlinarith only [sq_nonneg (n-5),large]
  have prior : n*(C-5)≤201/25 := by
    have h:=div_mul_cancel₀ (n^2) kd.ne'
    apply (mul_le_mul_iff_left₀ kd).mp
    dsimp only [C]
    nlinarith only [congrArg (fun z:ℝ=>n*z) h,sq_nonneg (n-10000),large]
  have range : n*(c-5)≤161/20 := by
    have bound:=(le_div_iff₀ (by positivity : 0<100*n)).mp (show c-C≤1/(100*n) by linarith only [near])
    nlinarith only [prior,bound]
  have gp : 0<g := by dsimp only [g];positivity
  have cp : 0<c := by dsimp only [c];positivity
  have cg : c*g^2=1 := by dsimp only [c,g];field_simp
  have cu : c≤6 := by
    by_contra! more
    nlinarith only [mul_lt_mul_of_pos_left more np,range,large]
  have ep : 0<e := by dsimp only [e];positivity
  have kp : 0<κ := by dsimp only [κ];positivity
  have ku : κ≤1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith only [large,tu])
  have scale : κ=16*e := by dsimp only [κ,e];ring
  have eu : e≤1 := by linarith only [ku,scale]
  have thermal : n*(4*e+2*κ)≤1/10 := by dsimp only [e,κ];field_simp;nlinarith only [mul_le_mul_of_nonneg_left tu np.le,np]
  have tm : T=20*(p.n:ℕ)+8*(K+((K+1)*(K+2)+2*(J+1)^3)+1)+2 := by
    rfl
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
  have cap:=total_bound_factor x u B gp hu hs hx mp bp (by norm_num : (0:ℝ)≤1/2) (by linarith only [bounded,large]) T mass
  rw [Fintype.card_fin,le_div_iff₀ (sq_pos_of_pos gp)] at cap
  have cap' : total x B T≤10*n := by
    nlinarith only [mul_le_mul_of_nonneg_right cap cp.le,congrArg (fun z:ℝ=>total x B T*z) cg,
      mul_le_mul_of_nonneg_left cu np.le]
  have c1 : 1≤c := by
    let i:Fin p.n:=0
    have h:=real_inner_le_norm u (x i)
    rw [hu,one_mul] at h
    have g1:=(hs i).trans (h.trans (hx i))
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ gp.le g1 2) cp.le,cg]
  have δτ : τ≤δ := by dsimp only [δ];linarith only [dn,tpos]
  have eτ : e≤τ := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right large tpos.le,tpos])
  have loop : 1/(B*θ)+n*T*θ≤δ*m := by
    nlinarith only [hτ,toll,mul_le_mul_of_nonneg_right (eτ.trans δτ) mp.le,mul_nonneg dp.le mp.le]
  let N:=(K+1)*(K+2)
  let I:=N+2*(J+1)^3
  have ip : 1≤I := Nat.succ_le_of_lt (by dsimp only [I,N];positivity)
  apply SeparableLogisticFourthCount.delayed x bp ip tm cap' np kbound mass
  intro σ t order start last feasible late fs _ _ slow
  apply False.elim
  let A:=fun i:ℕ=>total x B (σ i)-total x B (σ 0)
  let M:=fun i:ℕ=>∑ a,weight x B (σ i) a
  have mono : Monotone A := fun i j h=>sub_le_sub_right (total_mono x B (order.monotone h)) _
  have nn : 0≤total x B (σ 0) := Finset.sum_nonneg fun i _=>coeff_nonneg _ _ _ _
  have bound i (hi : i≤I) : A i≤10*n := by
    have bound:=total_mono x B ((order.monotone hi).trans (last.trans (by omega : t≤T)))
    dsimp only [A];linarith only [nn,bound,cap']
  have ni : N≤I := Nat.le_add_right _ _
  have step i : A i+M i≤A (i+1) := by
    have h:=total_mono x B (Nat.succ_le_of_lt (order (Nat.lt_succ_self i)))
    rw [total_succ] at h
    dsimp only [A,M];linarith only [h]
  obtain ⟨i,j,_,ij,jN,ai,adj,half,jm⟩:=SeparableLogisticNestedStretches.choose A M K mp (by simp [A]) mono step
    (fun i hi=>mass _ (by have z:=order.monotone (hi.le.trans ni);omega))
    ((bound N ni).trans_lt kbound)
  have ji : j<I := jN.trans_le ni
  have ii:=ij.trans ji
  have jt:= (order.monotone ji.le).trans last
  have kτ : κ≤τ := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right large tpos.le,tpos])
  have drift : n*T*θ≤m*τ := by nlinarith only [toll,mul_le_mul_of_nonneg_right eτ mp.le,mul_nonneg mp.le tpos.le]
  have af : m≤total x B (σ j)-total x B (σ i) := by dsimp only [A] at adj;linarith only [adj]
  have cut : 2*(total x B (σ j)-total x B (σ i))≤total x B (σ i)-total x B (σ 0) := by dsimp only [A] at half;linarith only [half]
  have endmass : 2*(∑ a,weight x B (σ j) a)≤total x B (σ j)-total x B (σ i) := by dsimp only [A,M] at jm;linarith only [jm]
  obtain ⟨G,card,norm,dots,cold⟩:=SeparableLogisticFifthInterval.stable x hx u hu gp c1 cg hs large range cu bp tp mp
    (by linarith only [mu]) kp (by linarith only [ku]) ep.le eτ kτ (by linarith only [tu]) thermal size coal wake
    (by linarith only [bounded,large]) start (order.monotone (Nat.zero_le i)) (order.monotone ij.le) jt late work drift mass
    fs (feasible i ii) (feasible j ji) ai af slow cut endmass
  have range' : total x B (σ I)-total x B (σ 0)<b^J*m := (bound I le_rfl).trans_lt big
  have inside : SeparableLogisticCounting.confined (SeparableLogisticTouchWindows.block x B θ σ) G 0 I := by
    intro j ji a ha
    obtain ⟨v,win,touch⟩:=Finset.mem_biUnion.mp ha
    obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp win
    exact cold v ((order.monotone (Nat.zero_le _)).trans lo)
      (hi.trans_le ((order.monotone (by omega : 0+j+1≤I)).trans last)) touch
  have tiny : κ≤g^2 := by nlinarith only [ku,cg,mul_le_mul_of_nonneg_right cu (sq_nonneg g)]
  have g1 : g≤1 := by
    let i:Fin p.n:=0
    have h:=real_inner_le_norm u (x i)
    rw [hu,one_mul] at h
    exact (hs i).trans (h.trans (hx i))
  have fail:=SeparableLogisticActiveWindows.count x hx bp tp dp mp σ order I J T G (r:=3) card dots norm
    (last.trans (by omega)) feasible inside (fun v _ h=>mass v (by omega)) loop (by convert range' using 1; norm_num [b]) (by
      intro j ji a
      have h1:=order (show j<j+1 by omega)
      have h2:=order (show j+1<j+2 by omega)
      have end':=order.monotone ji
      apply SeparableLogisticCoverage.no_singleton x u a (σ j) hx hu (hs a) gp g1 mp bp tp
      · rw [Fintype.card_fin];change n*θ≤_;nlinarith only [size,mul_le_mul_of_nonneg_right tiny mp.le]
      · nlinarith only [coal,mul_le_mul_of_nonneg_right tiny mp.le]
      · exact feasible j (by omega) a
      · exact mass _ (by omega)
      · exact mass _ (by omega))
  change I<2*(J+1)^3 at fail
  dsimp only [I] at fail
  omega

end LongTails.Proofs.SeparableLogisticFifthInnerHitting
