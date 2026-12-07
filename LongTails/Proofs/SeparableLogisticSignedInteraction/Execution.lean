import LongTails.Proofs.SeparableLogisticSignedInteraction.Trace
import LongTails.Proofs.SeparableLogisticIntervals.Execution

open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticCoverage LongTails.Proofs.SeparableLogisticIntervals
open scoped RealInnerProductSpace Classical
namespace LongTails.Proofs.SeparableLogisticSignedInteraction
noncomputable section
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I][DecidableEq I]
def meter (R:Run E I){μ:ℝ}(mn:0≤μ)(lb:∀i j,-μ≤⟪R.x i,R.x j⟫):DateCount where
  n:=Fintype.card I
  T:=R.T
  C:=priceCap (Fintype.card I) R.g μ
  m:=R.m
  total:=total R.x R.B
  price:=tariff R μ
  dates:=R.dates
  rank:=fun A=>(touchedRows (touch R.x R.B R.θ) A).card
  mp:=R.mp
  nonneg:=fun t=>Finset.sum_nonneg fun i _=>coeff_nonneg R.x R.B t i
  mono:=total_mono R.x R.B
  member:=fun h=>(R.member h).1.le
  live:=R.dose_min
  price_one:=costOne R mn
  rankCap:=fun _=>Finset.card_le_univ _
  skip:=fun sub mem st=>dropRows _ (code R μ) R.dates
    (fun F _ sm _ _ _ vm st tv key=>apart R mn lb F st tv (R.member vm).1.le (R.member sm).2 key) sub mem st
  trace:=fun a k t tm kn early fa=>trace R mn a k t (R.member tm).1.le kn early (fun i ik=>(R.member (fa i ik)).2)
lemma count (R:Run E I){μ:ℝ}(mn:0≤μ)(lb:∀i j,-μ≤⟪R.x i,R.x j⟫):
    let n:=Fintype.card I
    let S:=total R.x R.B R.T
    R.T≤⌈2*S⌉₊+(n+level R.m S).choose n*(n+64*⌈2*priceCap n R.g μ⌉₊).choose n:=by
  intro n S
  exact (physical R).trans (Nat.add_le_add_left ((meter R mn lb).horizon) _)
def calls (n:ℕ)(g m μ:ℝ):ℕ:=
  let U:=2*(n:ℝ)/g^2
  ⌈2*U⌉₊+(n+level m U).choose n*(n+64*⌈2*priceCap n g μ⌉₊).choose n+1
def heat (n:ℕ)(g m:ℝ):ℝ:=max (LongTails.Algorithms.SeparableLogisticLossGD.scale g m n (calls n g m 1)) ((n:ℝ)/m^2)
lemma callsMono (n:ℕ)(g m:ℝ){μ:ℝ}(mu:μ≤1):calls n g m μ≤calls n g m 1:=by
  dsimp only [calls];gcongr
  dsimp only [priceCap];gcongr
  · linarith only [Real.log_nonneg (show (1:ℝ)≤max 1 (n:ℝ) from le_max_left ..)]
end
end LongTails.Proofs.SeparableLogisticSignedInteraction

open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticIntervals
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution SeparableLogisticNormalization
open scoped RealInnerProductSpace Classical
namespace LongTails.Proofs.SeparableLogisticSignedInteraction
noncomputable section

lemma stoppedAt {p:Params}(D:Instance p)(hγ:0<p.γ)(hε:0<p.ε)
    (B:ℝ)(hot:heat p.n (p.γ/(2*p.R)) (min (1/2) ((p.n:ℝ)*p.ε/2))≤B)
    {μ:ℝ}(mn:0≤μ)(mu:μ≤1)(signedLower:∀i j,-μ*p.R^2≤⟪signed D.val i,signed D.val j⟫)
    (O:Oracle (Point p) (Point p × Bool))(hO:spec.admissible p D O):
    let n:ℕ:=p.n
    let g:=p.γ/(2*p.R)
    let m:=min (1/2) ((n:ℝ)*p.ε/2)
    let η:=B*(n:ℝ)/p.R^2
    0<η ∧ ∀ (s:(gd p η).Seed)(ξ:(k:ℕ)→O.Seed k),
      loss D.val (execute O (gd p η) (fun _=>calls n g m μ) s ξ)≤p.ε:=by
  obtain ⟨hr,x,u,un,hx,sep,rowEq⟩:=rows_scaled D hγ
  intro n g m η
  let U:=2*(n:ℝ)/g^2
  let T:=calls n g m μ
  let V:=calls n g m 1
  let θ:=min (g^2*m/(8*(n:ℝ))) (g^2*m^2/(4*U*(n:ℝ)*V))
  have np:0<(n:ℝ):=by dsimp only [n];exact_mod_cast p.n.pos
  have gp:0<g:=by dsimp only [g];positivity
  have mp:0<m:=lt_min (by norm_num) (by positivity)
  have Up:0<U:=by dsimp only [U];positivity
  have Tp:0<(T:ℝ):=by exact_mod_cast (by dsimp only [T,calls];omega:0<T)
  have tv:T≤V:=callsMono n g m mu
  have vp:0<(V:ℝ):=Tp.trans_le (by exact_mod_cast tv)
  have tp:0<θ:=lt_min (by positivity) (by positivity)
  have b1:2/m≤B:=(le_max_left ..).trans ((le_max_left ..).trans hot)
  have b2:4/(θ*g^2*m)≤B:=(le_max_right ..).trans ((le_max_left ..).trans hot)
  have b3:(n:ℝ)/m^2≤B:=(le_max_right ..).trans hot
  have bp:0<B:=(div_pos (by norm_num) mp).trans_le b1
  have ghost : (n:ℝ)*T*θ*U≤g^2*m^2/4:=by
    have b:=(le_div_iff₀ (show 0<4*U*(n:ℝ)*V by positivity)).mp (show θ≤_ from min_le_right _ _)
    have z:=mul_le_mul_of_nonneg_left (by exact_mod_cast tv : (T:ℝ)≤V) (mul_nonneg (mul_nonneg np.le tp.le) Up.le)
    nlinarith only [z,b]
  have thermal:1/(B*θ)≤g^2*m/4:=(div_le_iff₀ (mul_pos bp tp)).mpr (by
    linarith only [(div_le_iff₀ (mul_pos (mul_pos tp (sq_pos_of_pos gp)) mp)).mp b2])
  refine ⟨by change 0<B*(n:ℝ)/p.R^2;positivity,fun s ξ=>?_⟩
  rw [execute_stopped p D η O hO]
  suffices hit:∃j<T,loss D.val ((step D.val η)^[j] 0)≤p.ε by
    obtain ⟨j,lo,ok⟩:=hit;exact stopped_reaches _ _ lo.le ok
  by_contra! fail
  have live (j:ℕ)(jt:j<T):m≤∑i,weight x B j i:=by
    have f:=fail j jt
    rw [path_scaled D.val x hr.ne' rowEq B j] at f
    unfold loss at f
    simp_rw [score_scaled D.val x hr.ne' rowEq B] at f
    rw [lt_div_iff₀ np] at f
    simpa [m,n,Fintype.card_fin] using mass_of_failure x B p.ε j (by simpa [mul_comm] using f)
  have cap:total x B T≤U:=by
    simpa [U,n] using total_bound x u B gp un sep hx mp ((div_le_iff₀ mp).mp b1) T live
  let R:Run (Point p) (Fin p.n):=⟨x,u,B,θ,m,g,T,bp,tp,mp,gp,un,hx,sep,live,
    fun j jt=>by
      rw [Fintype.card_fin]
      exact ((div_le_iff₀ (sq_pos_of_pos mp)).mp b3).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp.le (live j jt) 2) bp.le),
    thermal,by
      rw [Fintype.card_fin]
      have v:=mul_le_mul_of_nonneg_right cap (show 0≤(n:ℝ)*T*θ by positivity)
      nlinarith only [v,ghost]⟩
  have low (i j:Fin p.n):-μ≤⟪x i,x j⟫:=by
    have h:=signedLower i j
    rw [rowEq i,rowEq j,real_inner_smul_left,real_inner_smul_right] at h
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hr)).mp
    nlinarith only [h]
  have certificate:=count R mn low
  simp only [Fintype.card_fin] at certificate
  have bins:level m (total x B T)≤level m U:=level_mono mp cap
  have comb:=Nat.choose_le_choose n (Nat.add_le_add_left bins n)
  have lhs:=Nat.ceil_mono (mul_le_mul_of_nonneg_left cap (show (0:ℝ)≤2 by norm_num))
  have bound:=certificate.trans (Nat.add_le_add lhs (Nat.mul_le_mul_right _ comb))
  exact (Nat.not_succ_le_self _) bound
end
end LongTails.Proofs.SeparableLogisticSignedInteraction
