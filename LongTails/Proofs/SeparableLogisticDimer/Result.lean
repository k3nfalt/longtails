import LongTails.Proofs.SeparableLogisticDimer.Physical
import LongTails.Proofs.SeparableLogisticDimer.Gain
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open Real
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section

lemma calibrated (p:Params) (rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(eu:p.ε<log 2)
    {u c S:ℝ}(cval:c=(p.R/p.γ)^2)(Sval:S=log (1/((p.n:ℝ)*p.ε))/12)
    (uu:1024≤u)(uc:u≤c)(un:u≤p.n)(warm:2048*(1+log (256*c))≤S)
    (η:ℝ)(pos:0<η):
    ∃D:Instance p,∀j≤horizon u c S,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0):=by
  let k:=rank u c S
  let j:=clock c S k
  let N:ℕ:=p.n.val-2*k
  let Q:=exp S
  have cp:0<c:=by linarith
  have cc:64≤c:=by linarith only [uu,uc]
  have npos:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have sg:log (256*c)≥0:=log_nonneg (by linarith only [uu,uc])
  have sBig:1024≤S:=by linarith only [warm,sg]
  have hQ:1024≤Q:=by linarith only [sBig,add_one_le_exp S]
  have cQ:c≤Q:=by
    rw [←exp_log cp]
    exact exp_monotone ((log_le_log cp (by linarith only [cp]:c≤256*c)).trans (by linarith only [warm,sg]))
  obtain ⟨_,ab,_,low,ret,_,cash,burn,_⟩:=choose uu uc warm
  change 128*(k:ℝ)≤u at ret
  have kpos:1≤(k:ℝ):=by change _≤256*(k:ℝ) at low;linarith only [ab,low]
  have kp:0<k:=by exact_mod_cast kpos
  have known:4*k≤p.n.val:=by exact_mod_cast (by linarith only [ret,un,kpos]:4*(k:ℝ)≤(p.n:ℝ))
  have sum:2*k+N=p.n.val:=by dsimp only [N];omega
  have left:2*k≤N:=by omega
  have space:16*(k:ℝ)≤c:=by linarith only [ret,kpos,uc]
  let B:=η*p.R^2/(p.n:ℝ)
  let g:=p.γ/p.R
  have price:c*g^2=1:=by rw [cval];dsimp only [g];field_simp
  have marg:p.R*g=p.γ:=by dsimp only [g];field_simp
  have risk:(p.n:ℝ)*p.ε*Q^12≤1:=by
    dsimp only [Q];rw [←exp_nat_mul];rw [Sval]
    rw [show ((12:ℕ):ℝ)*(log (1/((p.n:ℝ)*p.ε))/12)=log (1/((p.n:ℝ)*p.ε)) by push_cast;ring,exp_log (by positivity)]
    exact le_of_eq (by field_simp)
  have lo:horizon u c S≤⌊Q⌋₊-4:=min_le_left ..
  have floor:4≤⌊Q⌋₊:=Nat.le_floor (by exact_mod_cast (show 4≤Q by linarith only [hQ]))
  have past:(horizon u c S:ℝ)+4≤Q:=((by exact_mod_cast (show horizon u c S+4≤⌊Q⌋₊ by omega)) : _≤(⌊Q⌋₊:ℝ)).trans (Nat.floor_le (by linarith only [hQ]))
  have f:=paid kpos space cash (by linarith only [warm,sg]) burn
  have z:=physical kp sum left cc space (div_pos gp rp) price marg rp ep eu hQ cQ risk past (min_le_right ..) f B (by dsimp only [B];positivity)
  have identity:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];field_simp
  simpa only [identity] using z
end
end LongTails.Proofs.SeparableLogisticDimer

namespace LongTails.Proofs.SeparableLogisticDimer

open scoped Classical

noncomputable def allowance (p:Params):ℕ:=
  let c:=(p.R/p.γ)^2
  let u:=min (p.n:ℝ) c
  let S:=Real.log (1/((p.n:ℝ)*p.ε))/12
  if 1024≤u ∧ 2048*(1+Real.log (256*c))≤S then horizon u c S else 0

lemma selected {p:Params}(I:Instance p)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(eu:p.ε<Real.log 2)
    (η:ℝ)(pos:0<η){T:ℕ}(cap:T≤allowance p):
    ∃D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0):=by
  dsimp only [allowance] at cap
  split at cap
  next active=>
    obtain ⟨D,hard⟩:=calibrated p rp gp ep eu rfl rfl active.1 (min_le_right ..) (min_le_left ..) active.2 η pos
    exact ⟨D,hard T cap⟩
  next _=>
    refine ⟨I,?_⟩
    rw [Nat.eq_zero_of_le_zero cap,Function.iterate_zero_apply,loss_zero (p:=p) I.val];exact eu

end LongTails.Proofs.SeparableLogisticDimer
