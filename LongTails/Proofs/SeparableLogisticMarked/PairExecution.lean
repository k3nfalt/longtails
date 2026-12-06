import LongTails.Proofs.SeparableLogisticMarked.PairCertificate
import LongTails.Proofs.SeparableLogisticStableTail
import LongTails.Proofs.SeparableLogisticNormalization

open scoped RealInnerProductSpace Classical
open LongTails.Proofs.SeparableLogisticTrajectory

namespace LongTails.Proofs.SeparableLogisticMarked.PairCertificate

noncomputable section

open OracleTemplate LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticNormalization


lemma finish {p:Params} (D:Instance p) (x:Fin p.n→Point p) {B:ℝ} (b1:1≤B)
    (Rpos:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (scale:∀i,signed D.val i=p.R • x i)
    (t:ℕ) (small:(∑i,weight x B t i)<1/(100*B)):
    let h:=B*(p.n:ℝ)
    let η:=h/p.R^2
    let K:=⌈32*(p.R/p.γ)^2/(h*p.ε)⌉₊
    loss D.val ((step D.val η)^[K+t] 0)≤p.ε:=by
  intro h η K
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have bp:0<B:=by linarith only [b1]
  have hp:0<h:=mul_pos bp np
  have stable:h*loss D.val ((step D.val η)^[t] 0)≤1/8:=by
    by_contra! miss
    change 1/8<h*loss D.val ((step D.val (B*(p.n:ℝ)/p.R^2))^[t] 0) at miss
    rw [path_scaled D.val x Rpos.ne' scale] at miss
    unfold loss at miss
    simp_rw [score_scaled D.val x Rpos.ne' scale] at miss
    have hf:(Fintype.card (Fin p.n):ℝ)*(1/(8*h))<∑i,Real.log (1+Real.exp (-(B*⟪point x B t,x i⟫))):=by
      rw [Fintype.card_fin,←mul_div_assoc] at *
      rw [lt_div_iff₀ np] at miss
      rw [mul_one,div_lt_iff₀ (by positivity)]
      linarith
    have live:=mass_of_failure x B (1/(8*h)) t hf
    rw [Fintype.card_fin] at live
    have price:(p.n:ℝ)*(1/(8*h))/2=1/(16*B):=by dsimp [h];field_simp;ring
    rw [price] at live
    have upper:1/(100*B)≤min (1/2) (1/(16*B)):=by
      apply le_min
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith only [b1]
      · apply one_div_le_one_div_of_le (by positivity);linarith only [bp]
    exact (not_le_of_gt small) (upper.trans live)
  have result:=LongTails.Proofs.SeparableLogisticStableTail.after D Rpos gp ep hp
    (show (p.n:ℝ)≤h from le_mul_of_one_le_left np.le b1) stable
  simpa only [K,η,Function.iterate_add_apply] using result

lemma edgeGD {p:Params}(D:Instance p){B a r A:ℝ}(bp:1≤B)(an:0≤a)(rr:0<r)(ap:0≤A)(gp:0<p.γ)(ep:0<p.ε)
    (norms:∀i,p.R^2/4≤⟪signed D.val i,signed D.val i⟫)
    (edges:∀i j,⟪signed D.val j,signed D.val i⟫ < -(a*p.R^2)→∃l:ℝ,0≤l ∧ l≤A ∧
      ∀k,r*p.R^2≤⟪signed D.val k,signed D.val j⟫+l*⟪signed D.val k,signed D.val i⟫)
    (O:Oracle (Point p) (Point p×Bool))(ad:spec.admissible p D O):
    let n:ℝ:=p.n
    let S:=201*n/(p.γ/(2*p.R))^2
    let q:=Real.log (3200*B*n^3)
    let N:=1+⌊4*S+3200*n^2*(2+100*n*(Real.sqrt B+(1+A)*q)/r+(Real.sqrt B+B*a)*S)⌋₊
    let K:=⌈32*(p.R/p.γ)^2/(B*n*p.ε)⌉₊
    let η:=B*n/p.R^2
    0<η ∧ ∀(seed:(gd p η).Seed)(ξ:(k:ℕ)→O.Seed k),loss D.val (execute O (gd p η) (fun _=>N+K) seed ξ)≤p.ε:=by
  intro n S q N K η
  obtain ⟨rp,x,u,un,rad,sep,rows⟩:=rows_scaled D gp
  have np:0<n:=by dsimp only [n];exact_mod_cast p.n.pos
  have gp':0<p.γ/(2*p.R):=by positivity
  have r2:0<p.R^2:=sq_pos_of_pos rp
  have gram(i j):⟪signed D.val i,signed D.val j⟫=p.R^2*⟪x i,x j⟫:=by rw [rows,rows,real_inner_smul_left,real_inner_smul_right];ring
  have self(i):1/4≤⟪x i,x i⟫:=by
    have pos:=norms i;rw [gram] at pos
    apply le_of_mul_le_mul_left (a:=p.R^2) _ r2;linarith only [pos]
  have pairs(i j)(neg':a<neg x j i):∃l:ℝ,0≤l ∧ l≤A ∧ ∀k,r≤⟪x k,x j⟫+l*⟪x k,x i⟫:=by
    have bad:⟪x j,x i⟫ < -a:=by
      change a<max 0 (-⟪x j,x i⟫) at neg'
      rcases lt_max_iff.mp neg' with z|z <;> linarith only [an,z]
    have dup:⟪signed D.val j,signed D.val i⟫ < -(a*p.R^2):=by
      rw [gram];linarith only [mul_lt_mul_of_pos_left bad r2]
    obtain ⟨l,lp,lu,ok⟩:=edges i j dup
    refine ⟨l,lp,lu,fun k=>?_⟩
    have z:=ok k;rw [gram,gram] at z
    apply le_of_mul_le_mul_left (a:=p.R^2) _ r2;nlinarith only [z]
  refine ⟨by dsimp only [η];positivity [zero_lt_one.trans_le bp],?_⟩
  intro seed ξ;rw [execute_stopped p D η O ad]
  by_contra! miss
  have live(t)(ht:t<N):1/(100*B)≤∑i,weight x B t i:=by
    by_contra! small
    have fin:=finish D x bp rp gp ep rows t small
    exact miss.not_ge (stopped_reaches D.val η (show K+t≤N+K by omega) fin)
  have bound:=horizon x u bp gp' an rr ap un sep rad self pairs N live
  simp only [Fintype.card_fin] at bound
  change (N:ℝ)≤4*S+3200*n^2*(2+100*n*(Real.sqrt B+(1+A)*q)/r+(Real.sqrt B+B*a)*S) at bound
  have lim:=Nat.lt_floor_add_one (4*S+3200*n^2*(2+100*n*(Real.sqrt B+(1+A)*q)/r+(Real.sqrt B+B*a)*S))
  dsimp only [N] at bound;push_cast at bound;linarith only [bound,lim]

end

end LongTails.Proofs.SeparableLogisticMarked.PairCertificate
