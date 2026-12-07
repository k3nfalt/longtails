import LongTails.Proofs.SeparableLogisticPositiveSupport.Calendar
import LongTails.Proofs.SeparableLogisticMarked.Execution

open Real
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticObtuseRates
open LongTails.Proofs.SeparableLogisticObtuseRates.AdaptiveData
open LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticMarked
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
def logDepth (n:ℕ):ℕ:=n.log2+1
def sectorWidth (n k:ℕ)(g:ℝ):ℝ:=sqrt ((3+2*((logDepth n:ℝ)+1)^2)*(1/g^2)/((n-k:ℕ):ℝ))
def sectorPrice (n k:ℕ)(g:ℝ):ℝ:=
  let J:ℝ:=levels (((k:ℝ)+1)*(2/g^2))
  (32*J)^n*((2*exp 3*sectorWidth n k g)^(n-k)*(4/g)^(2*k)*(2*((k:ℝ)+1)/g^2)^k)
def sectorCount (n k:ℕ)(g m:ℝ):ℝ:=
  let S:=2*(n:ℝ)/g^2
  sectorPrice n k g*((n:ℝ)+CreditDyadicTree.logMass S m)^n/n.factorial+2*S
def heatHorizon (n:ℕ)(g m:ℝ):ℕ:=(Finset.range (n+1)).sup (fun k=>⌊sectorCount n k g m⌋₊+1)
lemma sectorTime {n:ℕ}(x:Fin n→E)(u:E){g m:ℝ}(gp:0<g)(gu:g ≤ 1)(mp:0 < m)(mu:m ≤ 1)
    (un:‖u‖=1)(sep:∀i,g ≤ ⟪u,x i⟫)(rad:∀i,‖x i‖ ≤ 1)(P:Finset (Fin n))(kp:P.card<n)
    (off:∀i,i∉P→∀j,j≠i→⟪x j,x i⟫ ≤ 0)
    (T N:ℕ)(big:n+T ≤ N)(live:∀t<T,m ≤ ∑i,weight x (RankThermal.stepB N g m) t i):
    (T:ℝ) ≤ sectorCount n P.card g m:=by
  classical
  let C:=1/g^2
  let B:=RankThermal.stepB N g m
  let q:=RankThermal.logQ N g m
  let θ:=1/B^3
  let S:=2*(n:ℝ)/g^2
  have nn : 0<(n:ℝ):=by exact_mod_cast (by omega :0<n)
  have C1 : 1 ≤ C:=(one_le_div (sq_pos_of_pos gp)).mpr (pow_le_one₀ gp.le gu)
  have Cp:=zero_lt_one.trans_le C1
  let k:=P.card
  let J:ℝ:=levels (((k:ℝ)+1)*(2/g^2))
  let W:=sectorWidth n k g
  have km:0<((n-k:ℕ):ℝ):=by exact_mod_cast (show 0<n-k by dsimp only [k];omega)
  have Wp:0<W:=sqrt_pos.mpr (div_pos (mul_pos (by positivity) Cp) km)
  have cW:(3+2*((logDepth n:ℝ)+1)^2)*C ≤ ((n-k:ℕ):ℝ)*W^2:=by
    dsimp only [W,sectorWidth];rw [sq_sqrt (div_nonneg (mul_nonneg (by positivity) Cp.le) km.le)]
    dsimp only [C];rw [mul_div_cancel₀ _ km.ne']
  let A:=fun F=>Classical.choose (allFaces x P u un.le gp sep F)
  have sol F:Dual (tagged x P (g/2)) (1/g^2) F (A F):=(Classical.choose_spec (allFaces x P u un.le gp sep F)).1
  have raw F:RawDual x (2/g^2) F (fun i=>2*A F i):=(Classical.choose_spec (allFaces x P u un.le gp sep F)).2
  let f:=fun F i=>32*J*supportFee x P (fun F i=>2*A F i) F i
  let Q:=FaceWords.charge f
  let D:=sectorPrice n k g
  have Ji:1 ≤ J:=by dsimp only [J];exact Nat.one_le_cast.mpr (by unfold levels;omega)
  have qp F:1 ≤ Q F:=FaceWords.one f (fun F i _=>by
    have ci:1 ≤ supportFee x P (fun F i=>2*A F i) F i:=le_max_left ..
    dsimp only [f];nlinarith only [mul_le_mul Ji ci zero_le_one (zero_le_one.trans Ji)]) F
  have pay F i (fi:i∈F): f F i*Q (F.erase i) ≤ Q F:=FaceWords.insertPrice f fi
  have Quniv : Q Finset.univ ≤ D:=by
    obtain ⟨v,nd,dom,hit⟩:=FaceWords.exactWord f (Finset.univ:Finset (Fin n))
    let l:=v.reverse
    have len:l.length=n:=by simp only [l,List.length_reverse,←List.toFinset_card_of_nodup nd,dom,Finset.card_univ,Fintype.card_fin]
    have ndl:l.Nodup:=List.nodup_reverse.mpr nd
    have bij:Function.Bijective l.get:=(Fintype.bijective_iff_injective_and_card _).mpr ⟨ndl.injective_get,by simp [len]⟩
    let e:=Equiv.ofBijective l.get bij
    have depth:l.length-k ≤ 2^logDepth n:=by rw [len];apply (Nat.sub_le ..).trans;dsimp only [logDepth];rw [Nat.log2_eq_log_two];exact (Nat.lt_pow_succ_log_self (by decide :1<2) n).le
    have bound:=orderedTariffs x P u un.le gp gu Wp sep rad off A sol e (logDepth n) depth (by simpa only [len] using cW)
    have eq:(∏i,f (FaceWords.pre e i) (e i))=(32*J)^l.length*(∏i,supportFee x P (fun F i=>2*A F i) (FaceWords.pre e i) (e i)):=by
      simp only [f,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
    have tr:=mul_le_mul_of_nonneg_left bound (by positivity :0 ≤ (32*J)^l.length)
    rw [←eq,←FaceWords.foldAll] at tr
    have fn:List.ofFn (fun i=>e i)=l:=List.ofFn_get l
    rw [fn] at tr
    dsimp only [l] at tr
    rw [List.reverse_reverse,←hit] at tr
    simpa only [List.length_reverse,show v.length=n by simpa [l] using len,sectorPrice,D,J,C,W,k] using tr
  have cap1:1 ≤ 2/g^2:=C1.trans (by dsimp only [C];exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  obtain ⟨cluster,cap,δ,plan,dp,du,cn,share,paid⟩:=sectorFamily x rad P (fun j i ij no=>off i no j ij.symm) cap1 (fun F i=>2*A F i) raw
  obtain ⟨bp,qh,temp,pulse,heat,_,dust,_⟩:=RankThermal.tune N gp gu mp mu
  change 0<B at bp
  change 1 ≤ q at qh
  change (N:ℝ)*(RankThermal.clock N g q:ℝ)*θ ≤ q/B at dust
  have dn:0 ≤ θ:=by dsimp only [θ];positivity
  have nr:(n:ℝ) ≤ N:=by exact_mod_cast (show n ≤ N by omega)
  have rt:T ≤ RankThermal.clock N g q:=by
    have qn:((T:ℕ):ℝ) ≤ 4*(N:ℝ)/g^2:=(le_div_iff₀ (sq_pos_of_pos gp)).mpr (by
      have gt: g^2 ≤ 1:=pow_le_one₀ gp.le gu
      have tn:(T:ℝ) ≤ N:=by exact_mod_cast (show T ≤ N by omega)
      nlinarith only [mul_le_mul_of_nonneg_left gt (Nat.cast_nonneg T (α:=ℝ)),tn,Nat.cast_nonneg N (α:=ℝ)])
    have cast:(T:ℝ) ≤ (⌈4*(N:ℝ)/g^2⌉₊:ℝ):=qn.trans (Nat.le_ceil _)
    have ht:T ≤ ⌈4*(N:ℝ)/g^2⌉₊:=by exact_mod_cast cast
    dsimp only [RankThermal.clock];omega
  have db:(n:ℝ)*((T:ℝ)*θ) ≤ q/B:=by rw [←mul_assoc];apply le_trans _ dust;gcongr
  have capS:=total_bound x u B gp un sep rad mp pulse T live
  rw [Fintype.card_fin] at capS
  change total x B T ≤ S at capS
  have cost:=dates x B (q/B) (2/g^2) T cluster cap δ Q (fun F=>(plan F).some) (by positivity)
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
       have ext:=mul_le_mul_of_nonneg_left db (show 0 ≤ 1+2/g^2 by positivity)
       have frac:=mul_le_mul_of_nonneg_left C1 (show 0 ≤ q/B by positivity)
       rw [show 2/g^2=2*C by dsimp [C];ring] at *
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
  have ht:=h.trans (show AdaptiveClock.bound Finset.univ Q (n+CreditDyadicTree.logMass S m)  ≤
      D*(n+CreditDyadicTree.logMass S m)^n/(n.factorial:ℝ) by
    rw [AdaptiveClock.bound,Finset.card_univ,Fintype.card_fin]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Quniv (pow_nonneg (add_nonneg nn.le (le_max_left ..)) n)) (Nat.cast_nonneg _))
  change (T:ℝ) ≤ _+2*S
  exact cost.trans (add_le_add ht (mul_le_mul_of_nonneg_left capS (by norm_num)))
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open scoped RealInnerProductSpace
open OracleTemplate LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticMarked
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
lemma sectorStoppedAt (p:Params)(D:Instance p)(yp:0 < p.γ)(ep:0 < p.ε)
    (F:Finset (Fin p.n))(kp:F.card < p.n)(off:∀i,i∉F → ∀j,j≠i → ⟪signed D.val j,signed D.val i⟫ ≤ 0)
    (N:ℕ)(big:(p.n:ℕ)+heatHorizon p.n (p.γ/(2*p.R)) (min (1/2) ((p.n:ℝ)*p.ε/2)) ≤ N)
    (O:Oracle (Point p) (Point p×Bool))(ad:spec.admissible p D O):
    let g:=p.γ/(2*p.R)
    let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
    let T:=⌊sectorCount p.n F.card g m⌋₊+1
    let η:=RankThermal.stepB N g m*(p.n:ℝ)/p.R^2
    0 < η ∧ ∀(seed:(gd p η).Seed)(ξ:(t:ℕ) → O.Seed t),
      loss D.val (execute O (gd p η) (fun _=>T) seed ξ) ≤ p.ε:=by
  intro g m T η
  obtain ⟨rp,x,u,un,rad,sep,sc⟩:=rows_scaled D yp
  have gp:0 < g:=div_pos yp (by positivity)
  have gu:g ≤ 1:=(sep 0).trans ((real_inner_le_norm ..).trans (by rw [un,one_mul];exact rad 0))
  have np:0 < (p.n:ℝ):=by exact_mod_cast p.n.pos
  have mp:0  <  m:=lt_min (by norm_num) (by positivity)
  have mu:m ≤ 1:=(min_le_left ..).trans (by norm_num)
  have bp:0 < RankThermal.stepB N g m:=(RankThermal.tune N gp gu mp mu).1
  have maxT:T ≤ heatHorizon p.n g m:=Finset.le_sup (f:=fun k=>⌊sectorCount p.n k g m⌋₊+1) (Finset.mem_range.mpr (kp.trans (Nat.lt_succ_self _)))
  have neg (i) (good:i∉F) (j) (ji:j≠i):⟪x j,x i⟫ ≤ 0:=by
    have h:=off i good j ji
    rw [sc j,sc i,real_inner_smul_left,real_inner_smul_right] at h
    exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right h rp) rp
  obtain ⟨t,ht,low⟩:∃t < T, (∑i,weight x (RankThermal.stepB N g m) t i)  <  m := by
    by_contra! live
    have result:=sectorTime x u gp gu mp mu un sep rad F kp neg T _ ((Nat.add_le_add_left maxT _).trans big) live
    change (((⌊sectorCount p.n F.card g m⌋₊+1:ℕ):ℝ)) ≤ _ at result
    push_cast at result;exact (not_le_of_gt (Nat.lt_floor_add_one _)) result
  refine ⟨div_pos (mul_pos bp np) (sq_pos_of_pos rp),?_⟩
  intro seed ξ
  rw [execute_stopped p D η O ad]
  apply stopped_reaches _ _ ht.le
  by_contra! bad
  change p.ε < loss D.val ((step D.val (RankThermal.stepB N g m*(p.n:ℝ)/p.R^2))^[t] 0) at bad
  rw [path_scaled D.val x rp.ne' sc] at bad
  unfold loss at bad;simp_rw [score_scaled D.val x rp.ne' sc] at bad
  rw [lt_div_iff₀ np] at bad
  have high:=mass_of_failure x (RankThermal.stepB N g m) p.ε t (by simpa only [Fintype.card_fin,mul_comm] using bad)
  exact (not_le_of_gt low) (by simpa only [Fintype.card_fin] using high)
lemma commonHeat {g m:ℝ}(gp:0 < g)(gu:g ≤ 1)(mp:0 < m)(mu:m ≤ 1)(B₀:ℝ)(N:ℕ)(large:⌈B₀⌉₊ ≤ N):
    B₀ ≤ RankThermal.stepB N g m:=by
  have nr:0 ≤ (N:ℝ):=Nat.cast_nonneg _
  have bound:(N:ℝ)+1 ≤ RankThermal.scale N g m:=by
    dsimp only [RankThermal.scale];apply (le_div_iff₀ (mul_pos (sq_pos_of_pos gp) mp)).mpr
    have gg:g^2*m ≤ 1:=(mul_le_of_le_one_right (sq_nonneg _) mu).trans (pow_le_one₀ gp.le gu)
    nlinarith only [mul_le_mul_of_nonneg_left gg (add_nonneg nr zero_le_one),nr]
  have one:1 ≤ RankThermal.scale N g m:=by linarith only [nr,bound]
  have hot:RankThermal.scale N g m ≤ RankThermal.stepB N g m:=by
    change _ ≤ (RankThermal.scale N g m)^(32*(N+1))
    simpa using pow_le_pow_right₀ one (show 1 ≤ 32*(N+1) by omega)
  exact (Nat.le_ceil B₀).trans ((show (⌈B₀⌉₊:ℝ) ≤ (N:ℝ) by exact_mod_cast large).trans ((show (N:ℝ) ≤ (N:ℝ)+1 by linarith).trans (bound.trans hot)))
end
end LongTails.Proofs.SeparableLogisticPositiveSupport
