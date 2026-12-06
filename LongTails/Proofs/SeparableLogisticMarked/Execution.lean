import LongTails.Proofs.SeparableLogisticMarked.Tuning
import LongTails.Proofs.SeparableLogisticMarked.Comparison
import LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace Classical
open OracleTemplate LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticMarked
namespace RankThermal
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma normalized {N:ℕ}(np:0<N)(x:Fin N→E)(u:E){g m:ℝ}(gp:0<g)(gu:g≤1)(mp:0<m)(mu:m≤1)
    (un:‖u‖=1)(sep:∀i,g≤⟪u,x i⟫)(rad:∀i,‖x i‖≤1)(off:∀i j,i≠j→⟪x i,x j⟫≤g^2/2):
    let B:=stepB N g m
    let q:=logQ N g m
    let T:=clock N g q
    ∃t<T,(∑i,weight x B t i)<m:=by
  intro B q T
  let θ:=1/B^3
  let S:=2*(N:ℝ)/g^2
  obtain ⟨bp,qh,temp,mass,heat,logs,dust,tiny⟩:=tune N gp gu mp mu
  have tr:=ObtuseClock.tightSignedData np x u un.le g q B m gp gu sep rad off qh bp mp temp
  by_contra! live
  have bound:=total_bound x u B gp un sep rad mp mass T live
  have cap:total x B T≤S:=by simpa only [Fintype.card_fin] using bound
  have limit:=WeightedReturn.fullTree x bp qh (show 0<θ by dsimp only [θ];positivity) mp rad T live cap heat
    (by simpa only [Fintype.card_fin] using dust) logs (by simpa only [Fintype.card_fin] using tiny) tr
  have v:=Nat.le_ceil (4*(N:ℝ)/g^2)
  dsimp only [T,clock,S] at limit;rw [Nat.cast_add] at limit
  simp only [div_eq_mul_inv] at limit v
  linarith only [v,limit]

lemma stopped {p:Params}(D:Instance p)(yp:0<p.γ)(ep:0<p.ε)
    (off:∀i j,i≠j→⟪signed D.val i,signed D.val j⟫≤p.γ^2/8)
    (O:Oracle (Point p) (Point p×Bool))(ad:spec.admissible p D O):
    let g:=p.γ/(2*p.R)
    let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
    let η:=stepB p.n g m*(p.n:ℝ)/p.R^2
    let T:=clock p.n g (logQ p.n g m)
    0<η ∧ ∀(seed:(gd p η).Seed)(ξ:(t:ℕ)→O.Seed t),
      loss D.val (execute O (gd p η) (fun _=>T) seed ξ)≤p.ε:=by
  intro g m η T
  obtain ⟨rp,x,u,un,rad,sep,sc⟩:=rows_scaled D yp
  have gp:0<g:=div_pos yp (by positivity)
  have gu:g≤1:=(sep 0).trans ((real_inner_le_norm ..).trans (by rw [un,one_mul];exact rad 0))
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have mp:0<m:=lt_min (by norm_num) (by positivity)
  have mu:m≤1:=(min_le_left ..).trans (by norm_num)
  have bp:0<stepB p.n g m:=(tune p.n gp gu mp mu).1
  have neg(i j)(ne:i≠j):⟪x i,x j⟫≤g^2/2:=by
    have h:=off i j ne
    rw [sc i,sc j,real_inner_smul_left,real_inner_smul_right] at h
    have eq : g^2/2=(p.γ^2/8)/p.R^2 := by
      dsimp only [g]
      field_simp
      ring
    rw [eq, le_div_iff₀ (sq_pos_of_pos rp)]
    linarith only [h, show ⟪x i,x j⟫ * p.R^2 = p.R*(p.R*⟪x i,x j⟫) by ring]
  obtain ⟨t,ht,low⟩:=normalized p.n.pos x u gp gu mp mu un sep rad neg
  refine ⟨div_pos (mul_pos bp np) (sq_pos_of_pos rp),?_⟩
  intro seed ξ
  rw [execute_stopped p D η O ad]
  apply stopped_reaches _ _ ht.le
  by_contra! bad
  change p.ε<loss D.val ((step D.val (stepB p.n g m*(p.n:ℝ)/p.R^2))^[t] 0) at bad
  rw [path_scaled D.val x rp.ne' sc] at bad
  unfold loss at bad;simp_rw [score_scaled D.val x rp.ne' sc] at bad
  rw [lt_div_iff₀ np] at bad
  have high:=mass_of_failure x (stepB p.n g m) p.ε t (by simpa only [Fintype.card_fin,mul_comm] using bad)
  exact (not_le_of_gt low) (by simpa only [Fintype.card_fin] using high)
end
end RankThermal
end LongTails.Proofs.SeparableLogisticMarked
