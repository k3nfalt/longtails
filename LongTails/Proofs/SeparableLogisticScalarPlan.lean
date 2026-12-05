import LongTails.Proofs.SeparableLogisticScalarSelection

namespace LongTails.Proofs.SeparableLogisticScalarPlan

open SeparableLogisticScalarReceipt SeparableLogisticScalarChunks SeparableLogisticScalarCoverage
open SeparableLogisticScalarLottery SeparableLogisticScalarEnergy SeparableLogisticScalarSelection
open LogisticRenewal.Isotonic

noncomputable def raw (a:ℕ→ℝ) (J:ℕ) (b:Bool) (i:ℕ) : ℝ :=
  if b then a i else a i^(1+1/(J:ℝ))

lemma raw_size {a:ℕ→ℝ} {J i:ℕ} (b:Bool) (jp:0<J) (lo:1≤a i) (cap:a i<(2:ℝ)^J) :
    1≤raw a J b i ∧ raw a J b i≤2*a i := by
  have jr:0<(J:ℝ):=by exact_mod_cast jp
  have ap:0<a i:=lt_of_lt_of_le zero_lt_one lo
  unfold raw;split
  next _=>exact ⟨lo,by linarith⟩
  next _=>
    rw [Real.rpow_add ap,Real.rpow_one]
    have non:0≤1/(J:ℝ):=by positivity
    have less:=Real.rpow_le_rpow ap.le cap.le non
    have pow:((2:ℝ)^J)^(1/(J:ℝ))=2 := by
      rw [←Real.rpow_natCast (2:ℝ) J,←Real.rpow_mul (by norm_num),mul_one_div_cancel jr.ne',Real.rpow_one]
    rw [pow] at less
    have lower:=Real.one_le_rpow lo non
    exact ⟨by nlinarith only [mul_le_mul lo lower zero_le_one ap.le],by nlinarith only [mul_le_mul_of_nonneg_left less ap.le]⟩

lemma discount {a:ℕ→ℝ} {J N:ℕ} (jp:0<J) (cap:∀i<N,1≤a i) (t:Fin N)
    (opt:Optimizer a t.val) {C:ℝ} (cp:0<C)
    (old:fee a t opt.v≤C) (sel:easy opt C) (u:ℕ→ℝ) (un:∀i,0≤u i) (um:Monotone u) :
    adjusted (raw a J false) (fun _=>1) t u≤C-C/(64*J) := by
  have jr:0<(J:ℝ):=by exact_mod_cast jp
  have jm:1≤(J:ℝ):=by exact_mod_cast jp
  let w:=fun i=>(a i*opt.v i)^2
  let X:=∑i∈(Finset.range t.val).filter (fun i=>4≤a i*opt.v i),w i
  have xn:0≤X:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have pu:1+1/(J:ℝ)≤2:=by have z:1/(J:ℝ)≤1:=(div_le_one jr).mpr jm;linarith
  have d:=stretched opt (fun i h=>zero_le_one.trans (cap _ (h.trans t.isLt))) u un um
    (p:=1+1/(J:ℝ)) (by linarith only [one_div_pos.mpr jr]) pu
  change fee _ t u+_ * X≤_ at d
  simp only [adjusted,raw,Bool.false_eq_true,ite_false,sub_self,zero_mul,sub_zero]
  change fee _ t u≤_
  have disc:0≤(1+1/(J:ℝ)-1)/16*X:=by have pp:=one_div_pos.mpr jr;nlinarith only [mul_nonneg pp.le xn]
  rcases sel with cheap|high
  · have q:C/(64*(J:ℝ))≤C/4:=by rw [div_le_iff₀ (by positivity)];nlinarith only [mul_le_mul_of_nonneg_right jm cp.le,cp]
    linarith only [cheap,q,d,disc]
  · change C≤4*X at high
    have q:C/(64*(J:ℝ))≤(1+1/(J:ℝ)-1)/16*X:=by field_simp;linarith
    linarith only [old,q,d]

lemma one_more {a F:ℕ→ℝ} {t:ℕ} {C:ℝ} (fr:1≤F t) (v:ℕ→ℝ) (ok:adjusted a F t v≤C) :
    adjusted a F (t+1) v≤C+1 := by
  unfold adjusted at *
  rw [Finset.sum_range_succ]
  dsimp only [contact] at ok ⊢
  nlinarith only [ok,mul_nonneg (sub_nonneg.mpr fr) (sq_nonneg (a t*v t)),sq_nonneg (v t*a t-1)]

end LongTails.Proofs.SeparableLogisticScalarPlan
