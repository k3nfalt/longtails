import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousSelect
noncomputable section
namespace LogisticRenewal.Simultaneous
open LongTails.Proofs SeparableLogisticScalarPlan SeparableLogisticScalarReceipt SeparableLogisticScalarChunks SeparableLogisticScalarSelection
def fac {N J:ℕ} (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (s:Policy J N) (i:ℕ):ℝ:=
  if s.1 then coeff a cap Q s.2 i else 1
lemma fac_ge {N J:ℕ} (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (s:Policy J N) (i:ℕ):1≤fac a cap Q s i:=by
  unfold fac;split
  · apply coeff_ge
  · rfl
lemma discountAll {N J:ℕ} (jp:0<J) (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (O:∀t:Fin N,Optimizer a t.val) (s:Policy J N)
    (t:Fin N) {C:ℝ} (cp:0<C) (old:fee a t (O t).v≤C) (sel:keep a cap Q O C s t) (u:ℕ→ℝ) (un:∀i,0≤u i) (um:Monotone u):
    adjusted (raw a J s.1) (fac a cap Q s) t u≤C-C/(64*J):=by
  rcases s with ⟨b,s⟩
  cases b with
  | false=>exact discount jp (fun i h=>(cap i h).1) t (O t) cp old sel u un um
  | true=>
    let F:=coeff a cap Q s
    have d:=discounted (O t) F (fun i=>zero_lt_one.trans_le (coeff_ge a cap Q s i)) u un um
    have c':=actual_gain a (O t).v cap Q s t t.isLt.le
    let g:=gain 0 (weight a (O t).v cap Q t) s
    have credit:C≤48*(J:ℝ)*g:=sel.2
    have jp':0<(J:ℝ):=by exact_mod_cast jp
    have gp:0≤g:=Finset.sum_nonneg (fun i _=>ite_nonneg (Finset.sum_nonneg (fun i _=>sq_nonneg _)) le_rfl)
    have tar:C/(64*(J:ℝ))≤3/4*g:=by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [credit,mul_nonneg jp'.le gp]
    change 3/4*g≤_ at c'
    change adjusted a F t u≤_
    linarith only [old,c',d,tar]
end LogisticRenewal.Simultaneous
end
