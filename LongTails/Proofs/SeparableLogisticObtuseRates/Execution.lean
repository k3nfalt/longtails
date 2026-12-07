import LongTails.Proofs.SeparableLogisticObtuseRates.Order
import LongTails.Proofs.SeparableLogisticMarked.Execution

namespace LongTails.Proofs.SeparableLogisticObtuseRates

section
open Real Matrix
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticMarked
namespace AdaptiveData
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def size (n:ℕ)(g m:ℝ):ℝ:=
  let C:=1/g^2
  let S:=2*(n:ℝ)/g^2
  let L:=CreditDyadicTree.logMass S m
  (16*(levels C:ℝ)*(exp 2*sqrt (C/n)))^n*((n:ℝ)+L)^n/n.factorial+2*S
lemma lowerMass {n:ℕ}(np:0<n)(x:Fin n→E)(u:E){g m:ℝ}(gp:0<g)(gu:g ≤ 1)(mp:0 < m)(mu:m ≤ 1)
    (un:‖u‖=1)(sep:∀i,g ≤ ⟪u,x i⟫)(rad:∀i,‖x i‖ ≤ 1)(off:∀i j,i≠j→⟪x i,x j⟫ ≤ 0)
    {T:ℕ}(tt:T ≤ RankThermal.clock n g (RankThermal.logQ n g m))
    (live:∀t<T,m ≤ ∑i,weight x (RankThermal.stepB n g m) t i) : (T:ℝ) ≤  size n g m:=by
  classical
  let C:=1/g^2
  let B:=RankThermal.stepB n g m
  let q:=RankThermal.logQ n g m
  let θ:=1/B^3
  let S:=2*(n:ℝ)/g^2
  have nn : 0<(n:ℝ):=by exact_mod_cast np
  have C1 : 1 ≤ C:=(le_div_iff₀ (sq_pos_of_pos gp)).2 (by rw [one_mul];exact pow_le_one₀ gp.le gu)
  have Cp:=zero_lt_one.trans_le C1
  let W:=sqrt (C/n)
  have Wp:0<W:=sqrt_pos.mpr (div_pos Cp nn)
  have cW:C=(n:ℝ)*W^2:=by dsimp only [W];rw [sq_sqrt (div_nonneg Cp.le nn.le)];field_simp
  let a:=fun F=>Classical.choose (solver x off u un.le gp sep F)
  have sol (F):Solver x C F (a F):=Classical.choose_spec (solver x off u un.le gp sep F)
  let f:=fun F i=>16*(levels C:ℝ)*scalarCharge x a F i
  let Q:=FaceWords.charge f
  have qp F:1 ≤ Q F:=FaceWords.one f (fun F i _=>by
    have Ji : 1 ≤ (levels C:ℝ):=by exact_mod_cast (by unfold levels;omega : 1 ≤ levels C)
    have ci:1 ≤ scalarCharge x a F i:=le_max_left ..
    dsimp only [f];nlinarith only [mul_le_mul Ji ci zero_le_one (zero_le_one.trans Ji)]) F
  have pay F i (fi:i∈F): f F i*Q (F.erase i) ≤ Q F:=FaceWords.insertPrice f fi
  have Quniv : Q Finset.univ ≤ (16*(levels C:ℝ)*(exp 2*W))^n:=by
    obtain ⟨v,nd,dom,eq⟩:=FaceWords.exactWord f (Finset.univ:Finset (Fin n))
    let l:=v.reverse
    have len:l.length=n:=by simp only [l,List.length_reverse,←List.toFinset_card_of_nodup nd,dom,Finset.card_univ,Fintype.card_fin]
    have budget:1/g^2 ≤ (l.length:ℝ)*W^2:=by rw [len];exact cW.le
    have ndl : l.Nodup := List.nodup_reverse.mpr nd
    have due:=wordPrice l.get ndl.injective_get x rad off u un.le gp Wp sep budget a sol
    rw [List.ofFn_get] at due
    change FaceWords.bill f v.reverse.reverse ≤ _ at due
    rw [List.reverse_reverse] at due
    change FaceWords.charge f Finset.univ ≤ _
    rw [eq]
    simpa only [len] using due
  obtain ⟨cluster,cap,δ,plan,dp,du,cn,share,paid⟩:=family x rad off C1 a sol
  obtain ⟨bp,qh,temp,pulse,heat,_,dust,_⟩:=RankThermal.tune n gp gu mp mu
  change 0<B at bp
  change 1 ≤ q at qh
  change (n:ℝ)*(RankThermal.clock n g q:ℝ)*θ ≤ q/B at dust
  have dn:0 ≤ θ:=by dsimp only [θ];positivity
  have db:(n:ℝ)*((T:ℝ)*θ) ≤ q/B:=by
    rw [←mul_assoc];apply le_trans _ dust;gcongr
  have capS:=total_bound x u B gp un sep rad mp pulse T live
  rw [Fintype.card_fin] at capS
  change total x B T ≤ S at capS
  have cost:=dates x B (q/B) C T cluster cap δ Q (fun F=>(plan F).some) Cp.le
    (div_nonneg (zero_le_one.trans qh) bp.le) dp du cn share qp (fun F i fi=>by
      have a1:=mul_le_mul_of_nonneg_right (paid F i) (zero_le_one.trans (qp (F.erase i)))
      have a2:=mul_le_mul_of_nonneg_left (pay F i fi) (dp (cluster F i)).le
      change 2*Q (F.erase i) ≤ _
      apply a1.trans
      simpa only [mul_assoc,f] using a2) mp
    (show 0 ≤ (T:ℝ)*θ by positivity) bp (by
       have tm:(q/B)*C ≤ m/64:=by
         dsimp only [C];rw [div_mul_div_comm,mul_one,div_le_div_iff₀ (mul_pos bp (sq_pos_of_pos gp)) (by norm_num)]
         change 64*q ≤ B*m*g^2 at temp;nlinarith only [temp]
       rw [Fintype.card_fin]
       have ext:=mul_le_mul_of_nonneg_left db (show 0 ≤ 1+C by linarith only [C1])
       have frac:=mul_le_mul_of_nonneg_left C1 (show 0 ≤ q/B by positivity)
       nlinarith only [tm,ext,frac,mp]) (by
       intro s e se eT j no
       apply (coeff_interval_le x B θ s e se j (fun k sk ke=>?w)).trans
       · apply mul_le_mul_of_nonneg_right _ dn;exact_mod_cast (show e-s ≤ T by omega)
       case w=>
         by_contra! large
         have h:=LocalFaceMass.hot_score x bp (show 0<θ by dsimp only [θ];positivity) large.le
         exact (not_le_of_gt (no k sk ke)) (h.trans (div_le_div_of_nonneg_right heat bp.le))) live
  have ml:=CreditDyadicTree.massMono mp capS
  have h:=AdaptiveClock.monoBound (F:=Finset.univ) (Q:=Q) (qp _) (add_nonneg nn.le (le_max_left ..))
    (add_le_add_right ml (n:ℝ))
  rw [Fintype.card_fin] at cost
  have ht:=h.trans (show AdaptiveClock.bound Finset.univ Q (n+CreditDyadicTree.logMass S m) ≤
      (16*(levels C:ℝ)*(exp 2*W))^n*(n+CreditDyadicTree.logMass S m)^n/(n.factorial:ℝ) by
    rw [AdaptiveClock.bound,Finset.card_univ,Fintype.card_fin]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Quniv (pow_nonneg (add_nonneg nn.le (le_max_left ..)) n)) (Nat.cast_nonneg _))
  change (T:ℝ) ≤ _+2*S
  exact cost.trans (add_le_add ht (mul_le_mul_of_nonneg_left capS (by norm_num)))
end
end AdaptiveData
end

section
open scoped RealInnerProductSpace
open OracleTemplate LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticMarked
namespace AdaptiveData
noncomputable section
def calls (n:ℕ)(g m:ℝ):ℕ:=min (RankThermal.clock n g (RankThermal.logQ n g m)) (⌊size n g m⌋₊+1)

lemma normalized {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    {n:ℕ}(np:0<n)(x:Fin n→E)(u:E){g m:ℝ}(gp:0<g)(gu:g≤1)(mp:0 < m)(mu:m≤1)
    (un:‖u‖=1)(sep:∀i,g≤⟪u,x i⟫)(rad:∀i,‖x i‖≤1)(off:∀i j,i≠j→⟪x i,x j⟫≤0):
    ∃t<calls n g m,(∑i,weight x (RankThermal.stepB n g m) t i)< m:=by
  let k:=RankThermal.clock n g (RankThermal.logQ n g m)
  rcases le_total k (⌊size n g m⌋₊+1) with short|long
  · rw [calls,min_eq_left short]
    exact RankThermal.normalized np x u gp gu mp mu un sep rad (fun i j ne=>(off i j ne).trans (by positivity))
  · rw [calls,min_eq_right long]
    by_contra! live
    have h:=lowerMass np x u gp gu mp mu un sep rad off long live
    push_cast at h
    exact (not_le_of_gt (Nat.lt_floor_add_one _)) h

lemma stopped (p:Params)(D:Instance p)(yp:0<p.γ)(ep:0<p.ε)
    (off:∀i j,i≠j→⟪signed D.val i,signed D.val j⟫≤0)
    (O:Oracle (Point p) (Point p×Bool))(ad:spec.admissible p D O):
    let g:=p.γ/(2*p.R)
    let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
    let η:=RankThermal.stepB p.n g m*(p.n:ℝ)/p.R^2
    let T:=calls p.n g m
    0<η ∧ ∀(seed:(gd p η).Seed)(ξ:(t:ℕ)→O.Seed t),
      loss D.val (execute O (gd p η) (fun _=>T) seed ξ)≤p.ε:=by
  intro g m η T
  obtain ⟨rp,x,u,un,rad,sep,sc⟩:=rows_scaled D yp
  have gp:0<g:=div_pos yp (by positivity)
  have gu:g≤1:=(sep 0).trans ((real_inner_le_norm ..).trans (by rw [un,one_mul];exact rad 0))
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have mp:0 < m:=lt_min (by norm_num) (by positivity)
  have mu:m≤1:=(min_le_left ..).trans (by norm_num)
  have bp:0<RankThermal.stepB p.n g m:=(RankThermal.tune p.n gp gu mp mu).1
  have neg(i j)(ne:i≠j):⟪x i,x j⟫≤0:=by
    have h:=off i j ne
    rw [sc i,sc j,real_inner_smul_left,real_inner_smul_right] at h
    exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right h rp) rp
  obtain ⟨t,ht,low⟩:=normalized p.n.pos x u gp gu mp mu un sep rad neg
  refine ⟨div_pos (mul_pos bp np) (sq_pos_of_pos rp),?_⟩
  intro seed ξ
  rw [execute_stopped p D η O ad]
  apply stopped_reaches _ _ ht.le
  by_contra! bad
  change p.ε<loss D.val ((step D.val (RankThermal.stepB p.n g m*(p.n:ℝ)/p.R^2))^[t] 0) at bad
  rw [path_scaled D.val x rp.ne' sc] at bad
  unfold loss at bad;simp_rw [score_scaled D.val x rp.ne' sc] at bad
  rw [lt_div_iff₀ np] at bad
  have high:=mass_of_failure x (RankThermal.stepB p.n g m) p.ε t (by simpa only [Fintype.card_fin,mul_comm] using bad)
  exact (not_le_of_gt low) (by simpa only [Fintype.card_fin] using high)
end
end AdaptiveData
end

end LongTails.Proofs.SeparableLogisticObtuseRates
