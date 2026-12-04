import LongTails.Proofs.SeparableLogisticFourContactTuning
import LongTails.Proofs.SeparableLogisticFourContactHorizon
import LongTails.Proofs.SeparableLogisticFirstFaceSeparator
import LongTails.Proofs.SeparableLogisticBinomialHitting

namespace LongTails.Proofs.SeparableLogisticFourContactExecution

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate SeparableLogisticExecution
open SeparableLogisticTrajectory SeparableLogisticNormalization LongTails.Algorithms.SeparableLogisticFourContactRate
open scoped RealInnerProductSpace

lemma success {p:Params} (D:Instance p) (hγ:0<p.γ) (hε:0<p.ε) (he:p.ε<Real.log 2)
    (hn:(p.n:ℕ)=4) (cu:(p.R/p.γ)^2≤9+1/2^32) (O:Oracle (Point p) (Point p × Bool)) (hO:spec.admissible p D O) :
    let η:=rate p
    let L:=Real.log (2/p.ε)
    let X:=L/Real.log (4/max p.ε ((p.R/p.γ)^2-9))
    0<η ∧ ∀ (s:(gd p η).Seed) (ξ:(j:ℕ) → O.Seed j),
      loss D.val (execute O (gd p η) (fun _=>⌈2^54*(L+X^2)⌉₊) s ξ)≤p.ε := by
  intro η L X
  obtain ⟨hR,x,_,_,hx,_,hr⟩:=rows_scaled D hγ
  obtain ⟨u,hu,sep⟩:=SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  let δ:ℝ:=1/2^32
  let q:=max 0 (c-9)
  let e:=m/2^48
  let d:=16*(q+64*e)
  let J:ℕ:=80*2^32+1
  let K:=⌊Real.log (80/m)/Real.log (21/20)⌋₊+1
  let I:=⌊Real.log (80/m)/Real.log (1/(16*d))⌋₊+1
  let T:=count p
  let B:=2^20*(T:ℝ)/(e^2*m^3)
  let θ:=e*m^2/(2^18*(T:ℝ))
  have n4 : n=4 := by dsimp only [n];exact_mod_cast hn
  have np : 0<n:=by linarith only [n4]
  have gp:0<g:=div_pos hγ hR
  have mp:0<m:=lt_min (by norm_num) (by positivity)
  have mu:m≤1/2:=min_le_left _ _
  have me:m≤2*p.ε := by dsimp only [m];rw [n4];exact (min_le_right _ _).trans_eq (by ring)
  have dp:0<δ:=by norm_num [δ]
  have du:δ≤1/10^8:=by norm_num [δ]
  have ep:0<e:=by dsimp only [e];positivity
  have eu:e≤δ:=by dsimp only [e,δ];linarith only [mu]
  have qn:0≤q:=le_max_left _ _
  have qu:q≤δ:=max_le dp.le (by change c≤9+1/2^32 at cu;dsimp only [δ];linarith only [cu])
  have near:c-9≤q:=le_max_right _ _
  have acc:p.ε≤1:=by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]
  have cg:c*g^2=1:=by dsimp only [c,g];field_simp
  have tm:T=1+J*max (2*(K+2)) (2*(I+1)^2):=rfl
  have t1 : (1:ℝ)≤T:=by exact_mod_cast (show 1≤T by omega)
  obtain ⟨tp,bp,size,coal,ledger,_,_,burn⟩:=SeparableLogisticSingleHelperTuning.amounts mp mu ep (eu.trans (du.trans (by norm_num))) t1
  change 0<θ at tp
  change 0<B at bp
  have pay:80<(J:ℝ)*δ := by norm_num [J,δ]
  have growth:=SeparableLogisticBinomialHitting.grow (u:=80) (δ:=1/20) (by norm_num) mp (by norm_num)
  rw [show 1+1/20=(21/20:ℝ) by norm_num] at growth
  have db:= (SeparableLogisticFourContactTuning.denominator hε acc qn qu mp mu me).1
  change 1<1/(16*d) at db
  have rise:=SeparableLogisticBinomialHitting.grow (u:=80) (δ:=1/(16*d)-1) (by norm_num) mp (sub_pos.mpr db)
  rw [show 1+(1/(16*d)-1)=1/(16*d) by ring] at rise
  have id:(T:ℝ)*θ=e*m^2/2^18 := by dsimp only [θ];field_simp [show (T:ℝ)≠0 by linarith only [t1]]
  have age:(T:ℝ)*θ≤e*m := by rw [id];nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mu mp.le) ep.le,mul_pos ep mp]
  have fee:80*(n*T*θ)≤m^2/40 := by rw [n4];nlinarith only [id,mul_le_mul_of_nonneg_right (eu.trans du) (sq_nonneg m),sq_nonneg m]
  have eq : η=B*n/p.R^2:=rfl
  have gs (i:Fin p.n) : g≤⟪u,x i⟫ := by
    have z:=sep i;rw [hr i,real_inner_smul_right] at z
    exact (div_le_iff₀ hR).mpr (by linarith only [z])
  have gu : g≤1 := (gs 0).trans ((real_inner_le_norm _ _).trans (by simpa only [hu,one_mul] using (show ‖u‖*‖x 0‖≤1 by rw [hu,one_mul];exact hx 0)))
  have cost:=SeparableLogisticFourContactTuning.cost hn hε acc cu
  refine ⟨by rw [eq];positivity,fun s ξ=>?_⟩
  rw [execute_stopped p D η O hO]
  by_contra! miss
  have mass t (ht:t<T) : m≤∑ i,weight x B t i := by
    have fail : p.ε<loss D.val ((step D.val η)^[t] 0) := by
      by_contra! stop
      exact miss.not_ge (stopped_reaches D.val η (ht.le.trans cost) stop)
    rw [eq,path_scaled D.val x hR.ne' hr B t] at fail
    unfold loss at fail;simp_rw [score_scaled D.val x hR.ne' hr B] at fail
    rw [lt_div_iff₀ np] at fail
    simpa only [m,n,Fintype.card_fin] using mass_of_failure x B p.ε t (by simpa only [Fintype.card_fin,mul_comm] using fail)
  apply SeparableLogisticFourContactHorizon.horizon x hn u hu hx gp gu cg gs bp tp mp mu dp du near qn (qu.trans du) ep eu (rfl:d=_) J K I T tm pay growth rise
    (by change n*θ≤_;rw [n4];exact size) coal (by change 2*n*T/B≤_;rw [n4,show (2:ℝ)*4=8 by norm_num];exact ledger) fee age burn mass

end LongTails.Proofs.SeparableLogisticFourContactExecution
