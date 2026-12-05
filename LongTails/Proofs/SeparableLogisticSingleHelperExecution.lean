import LongTails.Proofs.SeparableLogisticSingleHelperTuning
import LongTails.Proofs.SeparableLogisticFirstFaceSeparator
import LongTails.Proofs.SeparableLogisticBinomialHitting

namespace LongTails.Proofs.SeparableLogisticSingleHelperExecution

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate SeparableLogisticExecution
open SeparableLogisticTrajectory SeparableLogisticNormalization LongTails.Algorithms.SeparableLogisticSingleHelperRate
open scoped RealInnerProductSpace

lemma success {p:Params} (D:Instance p) (hγ:0<p.γ) (hε:0<p.ε) (he:p.ε<Real.log 2)
    (hn:(p.n:ℕ)=4) (cu:(p.R/p.γ)^2<9) (O:Oracle (Point p) (Point p × Bool)) (hO:spec.admissible p D O) :
    let η:=rate p
    0<η ∧ ∀ (s:(gd p η).Seed) (ξ:(j:ℕ) → O.Seed j),
      loss D.val (execute O (gd p η) (fun _=>⌈2^44*Real.log (2/p.ε)/(9-(p.R/p.γ)^2)⌉₊) s ξ)≤p.ε := by
  intro η
  obtain ⟨hR,x,_,_,hx,_,hr⟩:=rows_scaled D hγ
  obtain ⟨u,hu,sep⟩:=SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  let δ:=(9-c)/2^26
  let J:=⌊80/δ⌋₊+1
  let K:=⌊Real.log (80/m)/Real.log (19/18)⌋₊+1
  let T:=count p
  let B:=2^20*(T:ℝ)/(δ^2*m^3)
  let θ:=δ*m^2/(2^18*(T:ℝ))
  have n4 : n=4 := by dsimp only [n];exact_mod_cast hn
  have np : 0<n:=by linarith only [n4]
  have gp:0<g:=div_pos hγ hR
  have mp:0<m:=lt_min (by norm_num) (by positivity)
  have mu:m≤1/2:=min_le_left _ _
  have dp:0<δ:=div_pos (sub_pos.mpr cu) (by positivity)
  have du:δ≤1/10^6 := by dsimp only [δ,c];nlinarith only [sq_nonneg (p.R/p.γ)]
  have gap:10^5*δ≤9-c := by dsimp only [δ];linarith only [cu]
  have cg:c*g^2=1:=by dsimp only [c,g];field_simp
  have tm:T=1+J*(2*(K+2)):=rfl
  have t1 : (1:ℝ)≤T:=by exact_mod_cast (show 1≤T by omega)
  obtain ⟨tp,bp,size,coal,ledger,fee,age,burn⟩:=SeparableLogisticSingleHelperTuning.amounts mp mu dp du t1
  change 0<θ at tp
  change 0<B at bp
  have pay:80<(J:ℝ)*δ := (div_lt_iff₀ dp).mp (by dsimp only [J];push_cast;exact Nat.lt_floor_add_one _)
  have growth:=SeparableLogisticBinomialHitting.grow (u:=80) (δ:=1/18) (by norm_num) mp (by norm_num)
  rw [show 1+1/18=(19/18:ℝ) by norm_num] at growth
  have eq : η=B*n/p.R^2:=rfl
  have gs (i:Fin p.n) : g≤⟪u,x i⟫ := by
    have z:=sep i;rw [hr i,real_inner_smul_right] at z
    exact (div_le_iff₀ hR).mpr (by linarith only [z])
  have gu : g≤1 := (gs 0).trans ((real_inner_le_norm _ _).trans (by simpa only [hu,one_mul] using (show ‖u‖*‖x 0‖≤1 by rw [hu,one_mul];exact hx 0)))
  have cost:=SeparableLogisticSingleHelperTuning.cost hn hε (by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]) cu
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
  apply SeparableLogisticSingleHelperHorizon.horizon x hn u hu hx gp gu cg gs bp tp mp mu dp du gap J K T tm pay growth
    (by change n*θ≤_;rw [n4];exact size) coal (by change 2*n*T/B≤_;rw [n4,show (2:ℝ)*4=8 by norm_num];exact ledger)
    (by change 80*(n*T*θ)≤_;rw [n4];exact fee) age burn mass

end LongTails.Proofs.SeparableLogisticSingleHelperExecution
