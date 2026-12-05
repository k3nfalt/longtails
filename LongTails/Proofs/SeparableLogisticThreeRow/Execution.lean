import LongTails.Proofs.SeparableLogisticThreeRow.Pricing
import LongTails.Proofs.SeparableLogisticThreeRow.Extraction
import LongTails.Proofs.SeparableLogisticNormalization
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LogisticThreeRow.Cost
open LongTails.Algorithms.SeparableLogisticThreeRowRate
open LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace
noncomputable section
variable {E ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] [Nonempty ι]
lemma normalized (x:ι→E) (u:E) {g m:ℝ} (gp:0<g) (gu:g≤1) (mp:0<m) (mu':m≤1)
    (un:‖u‖=1) (sep:∀i,g≤⟪u,x i⟫) (rad:∀i,‖x i‖≤1) (n4:4≤Fintype.card ι):
    let n:=Fintype.card ι
    let T:=steps g m n
    let θ:=dust g m n T
    let B:=scale g m θ
    ¬∀j<T,m≤∑i,weight x B j i:=by
  intro n T θ B
  have nl:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by dsimp [n];omega)
  have tl:(1:ℝ)≤T:=by exact_mod_cast (show 1≤T by dsimp [T,steps];omega)
  have hot:=heat gp gu mp mu' nl tl
  have ct:=counts gp gu mp mu' nl tl
  let U:=cap g n+2*((n:ℝ)*T*θ)
  let τ:=2*((n:ℝ)*T*θ)+1/(g*B*θ)
  have lg:Real.log (1+2*U/(g*m/2))≤L g m n:=by
    have q:=ct.logCap;change 1+Real.log (1+2*U/(g*m/2))≤L g m n at q;linarith only [q]
  apply LogisticThreeRow.Cover.bound x u (n4:=show Fintype.card ι=4+(n-4) by dsimp [n];omega) gp gu un sep rad hot.beta hot.theta mp ct.duration
    hot.mass hot.initial hot.touch ct.cover ct.growth hot.kept hot.small (τ:=τ) hot.noise ct.logOne (U:=U) lg ct.bands hot.ghost le_rfl
  change 1/(g*(B*θ))+2*((n:ℝ)*T*θ)≤2*((n:ℝ)*T*θ)+1/(g*B*θ)
  rw [mul_assoc g B θ,add_comm]
lemma hit {p:Params} (D:Instance p) (yp:0<p.γ) (ep:0<p.ε) (e2:p.ε<Real.log 2) (n4:4≤(p.n:ℕ)):
    let g:=p.γ/(2*p.R)
    let m:=p.ε/4
    let T:=steps g m p.n
    let B:=scale g m (dust g m p.n T)
    let η:=B*(p.n:ℝ)/p.R^2
    0<η ∧ loss D.val ((stoppedStep D.val η)^[T] 0)≤p.ε:=by
  intro g m T B η
  obtain ⟨rp,x,u,un,rad,sep,sc⟩:=rows_scaled D yp
  have gp:0<g:=div_pos yp (by positivity)
  have gu:g≤1:=(sep 0).trans ((real_inner_le_norm ..).trans (by rw [un,one_mul];exact rad 0))
  have mp:0<m:=by dsimp [m];positivity
  have ml:m≤1:=by dsimp [m];linarith only [e2,Real.log_two_lt_d9]
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have nl:(1:ℝ)≤p.n:=by exact_mod_cast p.n.pos
  have tl:(1:ℝ)≤T:=by exact_mod_cast (show 1≤T by dsimp [T,steps];omega)
  have bp:0<B:=(heat gp gu mp ml nl tl).beta
  have hn:4≤Fintype.card (Fin p.n):=by simpa using n4
  have miss:=normalized x u gp gu mp ml un sep rad hn
  simp only [Fintype.card_fin] at miss
  change ¬∀j<T,m≤∑i,weight x B j i at miss
  push Not at miss
  obtain ⟨t,ht,fail⟩:=miss
  refine ⟨div_pos (mul_pos bp np) (sq_pos_of_pos rp),stopped_reaches _ _ ht.le ?_⟩
  by_contra! bad
  change p.ε<loss D.val ((step D.val (B*(p.n:ℝ)/p.R^2))^[t] 0) at bad
  rw [path_scaled D.val x rp.ne' sc] at bad
  unfold loss at bad;simp_rw [score_scaled D.val x rp.ne' sc] at bad
  rw [lt_div_iff₀ np] at bad
  have low:=mass_of_failure x B p.ε t (by simpa only [Fintype.card_fin,mul_comm] using bad)
  simp only [Fintype.card_fin] at low
  have mm:m≤min (1/2) ((p.n:ℝ)*p.ε/2):=by
    dsimp [m];apply le_min <;> nlinarith only [e2,Real.log_two_lt_d9,ep,mul_le_mul_of_nonneg_right nl ep.le]
  exact (not_le_of_gt fail) (mm.trans low)
end
end LogisticThreeRow.Cost

namespace LogisticThreeRow.Cost
open LongTails.Algorithms.SeparableLogisticThreeRowRate
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution OracleTemplate
open scoped RealInnerProductSpace
noncomputable section
lemma explicitBound (p:Params) (rp:0<p.R) (yp:0<p.γ) (ep:0<p.ε) (e2:p.ε<Real.log 2) (gu:p.γ/(2*p.R)≤1):
    steps (p.γ/(2*p.R)) (p.ε/4) p.n≤proposed p:=by
  let g:=p.γ/(2*p.R)
  let c:=(p.R/p.γ)^2
  let m:=p.ε/4
  let ell:=1+Real.log (8192*(p.n:ℝ)*c^3/p.ε)
  have gp:0<g:=div_pos yp (by positivity)
  have mp:0<m:=div_pos ep (by norm_num)
  have mu':m≤1:=by dsimp only [m];linarith only [e2,Real.log_two_lt_d9]
  have D:=display (n:=p.n) p.n.pos gp gu mp mu'
  have ce:C g=4*c:=by dsimp [C,g,c];field_simp;ring
  have le:L g m p.n=ell:=by dsimp [L,A,ell,g,m,c];congr 2;field_simp;ring
  rw [ce,le,show 4*(4*c)=16*c by ring,show 2^16*(4*c)^2=2^20*c^2 by ring] at D
  exact D
lemma sufficient {p:Params} (D:Instance p) (ep:0<p.ε) (yp:0<p.γ) (el:p.ε<Real.log 2) (n4:4≤(p.n:ℕ))
    (O:Oracle (Point p) (Point p×Bool)) (ad:spec.admissible p D O):
    0<stepSize p ∧ ∀(s:(gd p (stepSize p)).Seed) (ξ:(t:ℕ)→O.Seed t),
      loss D.val (execute O (gd p (stepSize p)) (fun _=>proposed p) s ξ)≤p.ε:=by
  obtain ⟨rp,x,u,un,rad,sep,_⟩:=rows_scaled D yp
  have gu:p.γ/(2*p.R)≤1:=(sep 0).trans ((real_inner_le_norm ..).trans (by rw [un,one_mul];exact rad 0))
  have h:=hit D yp ep el n4
  have cost:=explicitBound p rp yp ep el gu
  refine ⟨h.1,fun s ξ=>?_⟩
  rw [execute_stopped p D _ O ad]
  exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost h.2
end
end LogisticThreeRow.Cost
