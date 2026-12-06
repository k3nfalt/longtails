import LongTails.Proofs.SeparableLogisticIntervals.Horizon
import LongTails.Proofs.SeparableLogisticFiniteMass
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution SeparableLogisticNormalization
open scoped RealInnerProductSpace Classical
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section

open LongTails.Algorithms.SeparableLogisticIntervalChoice (limit stepScale)

lemma physical {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I](R:Run E I):
    R.T≤⌈2*total R.x R.B R.T⌉₊+R.dates.card:=by
  let A:=(Finset.range R.T).filter (fun j=>¬R.feasible j)
  have half j (mem:j∈A):1/2≤∑i,weight R.x R.B j i:=by
    have bad:= (Finset.mem_filter.mp mem).2
    change ¬∀i,0≤⟪point R.x R.B j,R.x i⟫ at bad
    push Not at bad
    obtain ⟨i,neg⟩:=bad
    have w:=Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos R.bp.le neg.le))
    apply le_trans _ (Finset.single_le_sum (s:=Finset.univ) (f:=weight R.x R.B j) (fun k _=>Real.sigmoid_nonneg _) (Finset.mem_univ i))
    simpa only [weight,Real.sigmoid_zero,one_div] using w
  have alltime:(∑j∈Finset.range R.T,∑i,weight R.x R.B j i)=total R.x R.B R.T:=by
    unfold total coeff;rw [Finset.sum_comm]
  have part:=(Finset.sum_le_sum half).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun j _ _=>Finset.sum_nonneg (fun i _=>show 0≤weight R.x R.B j i from Real.sigmoid_nonneg _)))
  rw [Finset.sum_const,nsmul_eq_mul,alltime] at part
  have ac:A.card≤⌈2*total R.x R.B R.T⌉₊:=by
    exact_mod_cast (show (A.card:ℝ)≤2*total R.x R.B R.T by linarith only [part]).trans (Nat.le_ceil _)
  have eq:R.dates.card+A.card=R.T:=by simpa [Run.dates,A] using Finset.card_filter_add_card_filter_not (s:=Finset.range R.T) R.feasible
  omega

lemma executed {p:Params}(D:Instance p)(hγ:0<p.γ)(hε:0<p.ε)
    (O:Oracle (Point p) (Point p × Bool))(hO:spec.admissible p D O):
    let n:ℕ:=p.n
    let g:=p.γ/(2*p.R)
    let m:=min (1/2) ((n:ℝ)*p.ε/2)
    let η:=stepScale n g m*(n:ℝ)/p.R^2
    0<η ∧ ∀ (s:(gd p η).Seed)(ξ:(k:ℕ)→O.Seed k),
      loss D.val (execute O (gd p η) (fun _=>limit n g m) s ξ)≤p.ε:=by
  obtain ⟨hr,x,u,un,hx,sep,rowEq⟩:=rows_scaled D hγ
  intro n g m η
  let U:=2*(n:ℝ)/g^2
  let T:=limit n g m
  let B:=stepScale n g m
  let θ:=min (g^2*m/(8*(n:ℝ))) (g^2*m^2/(4*U*(n:ℝ)*T))
  have np:0<(n:ℝ):=by dsimp only [n];exact_mod_cast p.n.pos
  have gp:0<g:=by dsimp only [g];positivity
  have mp:0<m:=lt_min (by norm_num) (by positivity)
  have Up:0<U:=by dsimp only [U];positivity
  have Tp:0<(T:ℝ):=by exact_mod_cast (by dsimp only [T,limit];omega:0<T)
  have tp:0<θ:=lt_min (by positivity) (by positivity)
  have b1:2/m≤B:=(le_max_left ..).trans (le_max_left ..)
  have b2:4/(θ*g^2*m)≤B:=(le_max_right ..).trans (le_max_left ..)
  have b3:(n:ℝ)/m^2≤B:=le_max_right ..
  have bp:0<B:=(div_pos (by norm_num) mp).trans_le b1
  have ghost : (n:ℝ)*T*θ*U≤g^2*m^2/4:=by
    have b:=(le_div_iff₀ (show 0<4*U*(n:ℝ)*T by positivity)).mp (show θ≤_ from min_le_right _ _)
    linarith only [b]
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
  have days:=physical R
  have dates:=R.horizon
  change T≤⌈2*total x B T⌉₊+R.dates.card at days
  rw [Fintype.card_fin] at dates
  have bins: R.K≤level m U:=level_mono mp cap
  have comb:=Nat.choose_le_choose n (Nat.add_le_add_left bins n)
  have lhs:=Nat.ceil_mono (mul_le_mul_of_nonneg_left cap (show (0:ℝ)≤2 by norm_num))
  have bound:=days.trans (Nat.add_le_add lhs (dates.trans (Nat.mul_le_mul_right _ comb)))
  exact (Nat.not_succ_le_self _) bound
end
end LongTails.Proofs.SeparableLogisticIntervals
