import LongTails.Algorithms.SeparableLogisticFiniteFace
import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Fee
import LongTails.Proofs.SeparableLogisticModerateFaceFormula
import LongTails.Proofs.SeparableLogisticFiniteFace.Horizon
import LongTails.Proofs.SeparableLogisticModerateFaceJoint

section
open LongTails.Algorithms.SeparableLogisticFiniteFace (count scale)
open LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD OracleTemplate
namespace LongTails.Proofs.SeparableLogisticFiniteFace
open SeparableLogisticExecution
lemma cost (p:Params)(ep:0<p.ε)(nr:5≤(p.n:ℕ))(acc:(p.n:ℝ)*p.ε≤1)
    (band:(p.R/p.γ)^2-(2+(p.n:ℝ)^2/(((p.n:ℝ)-2)^2-2))≤1/10^15):
    let n:ℝ:=p.n
    let C:=2+n^2/((n-2)^2-2)
    let q:=max p.ε ((p.R/p.γ)^2-C)
    (count p:ℝ)≤10^18*(n+Real.log (2/p.ε)/Real.log (4/q)) := by
  intro n C q
  let m:=min (1/2:ℝ) (n*p.ε/2)
  let Z:=10*n/m
  let d:=max 0 ((p.R/p.γ)^2-C)
  let e:=20000*d+1/(10^16*Z)
  have ns:5≤n:=by dsimp only [n];exact_mod_cast nr
  have np:0<n:=by linarith only [ns]
  have mp:0<m:=lt_min (by norm_num) (by positivity)
  have eu:p.ε≤1:=by nlinarith only [acc,mul_le_mul_of_nonneg_right ns ep.le,ep.le]
  have zu:Z=20/p.ε:=by
    dsimp only [Z,m];rw [min_eq_right (by linarith only [acc])];field_simp;ring
  have zp:0<Z:=by dsimp only [Z];positivity
  have z1:1≤Z:=by rw [zu];apply (le_div_iff₀ ep).mpr;linarith only [eu]
  have qp:0<q:=ep.trans_le (le_max_left ..)
  have q1:q≤1:=max_le eu (by linarith only [band])
  have dq:d≤q:=max_le qp.le (le_max_right ..)
  have ee:0<e:=by
    have dn:0≤d:=le_max_left _ _
    dsimp only [e];positivity
  have inv:1/((10:ℝ)^16*Z)≤q:=by
    rw [zu];field_simp
    linarith only [le_max_left p.ε ((p.R/p.γ)^2-C),qp]
  have vu:64*e≤8388608*q:=by dsimp only [e];linarith only [dq,inv,qp]
  have rate:=SeparableLogisticModerateFaceFormula.scale ep eu qp q1 (show 0<64*e by positivity) vu zp
    (zu.trans_le (div_le_div_of_nonneg_right (by norm_num) ep.le))
  have iv:0<1/(64*e):=by positivity
  have den:=Real.log_pos (show 1<1+1/(64*e) by linarith only [iv])
  have floor:=Nat.floor_le (div_nonneg (Real.log_nonneg z1) den.le)
  have positive:=div_nonneg (Real.log_nonneg ((le_div_iff₀ ep).mpr (by linarith only [eu])))
    (Real.log_nonneg ((le_div_iff₀ qp).mpr (by linarith only [q1])))
  change (((10^17+20)*(p.n:ℕ)+⌊Real.log Z/Real.log (1+1/(64*e))⌋₊+9:ℕ):ℝ)≤_
  push_cast
  change 100000000000000020*n+_+9≤_
  linarith only [floor,rate,positive,ns]
end LongTails.Proofs.SeparableLogisticFiniteFace
end

section
open LongTails.Algorithms.SeparableLogisticFiniteFace (count scale)
open LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticFiniteFace
lemma lift {p:Params}(D:Instance p)(x: Fin (p.n:ℕ)→Point p)(hR:0<p.R)
    (hr:∀i,signed D.val i=p.R • x i)(B:ℝ)(T:ℕ)(bp:0<B)(np:0<(p.n:ℝ))
    (impossible:(∀t<T,min (1/2) ((p.n:ℝ)*p.ε/2)≤∑i,weight x B t i)→False)
    (O:Oracle (Point p) (Point p × Bool))(hO:spec.admissible p D O):
    let η:=B*(p.n:ℝ)/p.R^2
    0<η ∧ ∀ (s:(gd p η).Seed)(ξ:(k:ℕ)→O.Seed k),
      loss D.val (execute O (gd p η) (fun _=>T) s ξ)≤p.ε := by
  intro η
  refine ⟨by dsimp only [η];exact div_pos (mul_pos bp np) (sq_pos_of_pos hR),fun s ξ=>?_⟩
  rw [execute_stopped p D η O hO]
  suffices hit : ∃ j<T,loss D.val ((SeparableLogisticExecution.step D.val η)^[j] 0) ≤ p.ε by
    obtain ⟨j,hj,hs⟩ := hit
    exact stopped_reaches _ _ hj.le hs
  by_contra! miss
  apply impossible
  intro t ht
  have h:=miss t ht
  rw [path_scaled D.val x hR.ne' hr B t] at h
  unfold loss at h
  simp_rw [score_scaled D.val x hR.ne' hr B] at h
  rw [lt_div_iff₀ np] at h
  simpa [Fintype.card_fin] using mass_of_failure x B p.ε t (by simpa [mul_comm] using h)
set_option maxHeartbeats 400000 in
lemma success {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (nr:5≤(p.n:ℕ))(nu:(p.n:ℕ)≤24)(base:1≤(p.R/p.γ)^2)
    (band:(p.R/p.γ)^2-(2+(p.n:ℝ)^2/(((p.n:ℝ)-2)^2-2))≤1/10^15)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let η := scale p*(p.n:ℝ)/p.R^2
    0<η ∧ ∀ (s : (gd p η).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p η) (fun _=>count p) s ξ) ≤ p.ε := by
  obtain ⟨hR,x,_,_,hx,_,hr⟩ := rows_scaled D hγ
  obtain ⟨u,hu,sep⟩ := SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let C:=2+n^2/((n-2)^2-2)
  let m:=min (1/2) (n*p.ε/2)
  let Z:=10*n/m
  let d:=max 0 (c-C)
  let e:=20000*d+1/(10^16*Z)
  let K:=⌊Real.log Z/Real.log (1+1/(64*e))⌋₊+1
  let T:=count p
  let τ:=m/(10^21*Z)
  let κ:=min τ (1/(1000*n))
  let θ:=min (κ*(m/500)/(8*n)) (τ/(4*n*((T:ℝ)+1)))
  let B:=scale p
  have np : 0<n := by dsimp [n];exact_mod_cast p.n.pos
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have mu : m≤1/2 := min_le_left _ _
  have zp : 0<Z := by dsimp only [Z];positivity
  have large:5≤n:=by dsimp only [n];exact_mod_cast nr
  have zl : 1≤Z := (le_div_iff₀ mp).mpr (by linarith only [mu,large])
  have tiny:0<τ:=by dsimp only [τ];positivity
  have smallTau:τ≤1/10^15:=by
    dsimp only [τ];apply (div_le_iff₀ (by positivity)).mpr;nlinarith only [mu,zl]
  have small:τ≤1/128:=by linarith only [smallTau]
  have dn:0≤d:=le_max_left _ _
  have upperD:d≤1/10^15:=max_le (by norm_num) band
  have ep:0<e:=by dsimp only [e];positivity
  have fine:1/((10:ℝ)^16*Z)≤1/10^16:=(div_le_iff₀ (by positivity)).mpr (by linarith only [zl])
  have eu:e≤1/64:=by dsimp only [e];linarith only [upperD,fine]
  have reserve:10000*(d+τ)≤e:=by
    dsimp only [e,τ];field_simp;nlinarith only [mu,mul_nonneg dn zp.le]
  have fee:τ≤e*m:=by
    have lo:1/((10:ℝ)^16*Z)≤e:=by dsimp only [e];linarith only [dn]
    apply le_trans _ (mul_le_mul_of_nonneg_right lo mp.le)
    dsimp only [τ];field_simp;linarith only [mp]
  have tuned:=SeparableLogisticModerateFaceTuning.tune (by linarith only [large]:1≤n)
    (show (0:ℝ)<10^5*τ by positivity) (show 0<m/500 by positivity) (Nat.cast_nonneg T : 0≤(T:ℝ))
  have normalize : min (1/128) (((10:ℝ)^5*τ-0)/10^5)=τ:=by
    rw [sub_zero,show (10:ℝ)^5*τ/10^5=τ by ring,min_eq_right small]
  dsimp only at tuned;rw [normalize] at tuned
  obtain ⟨bp,tp,_,tau1,_,kp,ku,smallK,kt,heat,window,therm,size,coal,paid⟩:=tuned
  change 0<B at bp
  change 200*n≤B*(m/500) at heat
  change n*θ≤κ*(m/500)/8 at size
  change 1/(B*θ)≤κ*(m/500)/4 at coal
  change 0<θ at tp
  change 0<κ at kp
  change κ≤1 at ku
  change n*κ≤1/1000 at smallK
  change κ≤τ at kt
  change 1/(B*θ)≤1/2048 at window
  change n*θ+1/(B*θ)≤τ at therm
  change n*(T:ℝ)*θ≤τ at paid
  have kn:0≤κ*m:=mul_nonneg kp.le mp.le
  have length:T=(10^17+20)*(p.n:ℕ)+K+8:=by dsimp only [T,count,K,e,d,Z,C,c,n,m];omega
  have kbound:=SeparableLogisticBinomialHitting.grow (δ:=1/(64*e)) (show 0<10*n by positivity) mp (by positivity)
  change c-C≤1/10^15 at band
  have older (hn : 6≤(p.n:ℕ)) : c≤23/5 := by
    have nn : 6≤n := by dsimp only [n];exact_mod_cast hn
    have den:0<(n-2)^2-2:=by nlinarith only [nn,sq_nonneg (n-6)]
    have face:C≤32/7:=by
      dsimp only [C];have h:n^2/((n-2)^2-2)≤18/7:=(div_le_iff₀ den).mpr
        (by nlinarith only [mul_nonneg (show 0≤n-6 by linarith only [nn]) (show 0≤11*n-6 by linarith only [nn])])
      linarith only [h]
    linarith only [face,band]
  have cu:c≤6:=by
    rcases Nat.eq_or_lt_of_le nr with five|six
    · have v:n=5:=by dsimp only [n];exact_mod_cast five.symm
      dsimp only [C] at band;rw [v] at band;norm_num at band;linarith only [band]
    · linarith only [older (by omega)]
  have sep' (i) : p.γ/p.R≤⟪u,x i⟫ := by
    have h := sep i
    rw [hr i,real_inner_smul_right] at h
    exact (div_le_iff₀ hR).mpr (by linarith only [h])
  apply lift D x hR hr B T bp np ?_ O hO
  intro mass
  exact horizon FiveBounds.exactFee x u hu hx (div_pos hγ hR) base (by field_simp) sep' nr nu cu older bp tp mp tiny tau1
    band smallTau reserve eu fee kp ku (by linarith only [smallK]) kt (by linarith only [heat])
    (by linarith only [mu]) (by linarith only [window]) therm (by linarith only [size,kn])
    (by linarith only [coal,kn]) length paid kbound mass
end LongTails.Proofs.SeparableLogisticFiniteFace
end
