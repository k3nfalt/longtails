import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.BudgetGates
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.RepeatedRows
import LongTails.Theorems.SeparableLogisticLossGD
import LongTails.Theorems.SeparableLogisticLossGDLowerBound

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs OracleTemplate
open LongTails.Algorithms.SeparableLogisticContactStep

lemma geometricLower {p:Params} (h:Geometry p.n ((p.R/p.γ)^2) p.ε) (rp:0<p.R) (yp:0<p.γ) :
    lower p.n ((p.R/p.γ)^2) p.ε≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) := by
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let Y:=1/Real.sqrt p.ε
  let Y₀:=max n Y
  let Z:=Y₀/(128*Real.log (16*Y₀))
  let X:=max 1 Z
  let g₀:=p.γ/(2*p.R)
  let G:=X^(min 1 (g₀*Real.sqrt (Real.log X))/2^30)
  let s:=level c
  let M:=unitPrice n c p.ε
  obtain ⟨nn,hp,hn,_,eps,delta,small,cold,nle⟩:=geometricGates h
  have cm:128≤c:=h.margin
  obtain ⟨np,cp,ep,lp,big⟩:=h.facts
  have n512:512≤(p.n:ℕ):=by exact_mod_cast nn
  have n512':512≤n:=nn
  have n3:(p.n:ℕ)≠3:=by omega
  have n2:(p.n:ℕ)≠2:=by omega
  have large:8≤p.R/p.γ:=by
    have rr:=div_pos rp yp
    by_contra! no
    nlinarith only [mul_self_lt_mul_self rr.le no,cm]
  have large':8*p.γ≤p.R:=(le_div_iff₀ yp).mp large
  have noAngle:¬7*p.R≤10*p.γ:=by linarith only [large',yp]
  have gr:p.γ/p.R≤7/10:=by apply (div_le_iff₀ rp).mpr;linarith only [large',yp]
  have maxTarget: n≤max 1 (max 0 (1-2/c)*Real.log (2/p.ε))/p.ε:=by
    apply (le_div_iff₀ ep).mpr
    exact small.trans (le_max_left ..)
  have d: c/4≤max 0 (c-2)*(Real.log 2-p.ε):=by
    have v:=le_max_right 0 (c-2)
    nlinarith only [mul_le_mul_of_nonneg_left delta (le_max_left 0 (c-2)),v,cm]
  unfold SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  rw [ite_eq_right (fun ht=>n3 ht.1),ite_eq_right (fun ht=>not_le_of_gt cold ht.2.2)]
  by_cases practical:Y₀≤n*G
  · rw [ite_eq_left practical,min_eq_left maxTarget]
    have both:=geometricSample (g:=g₀) h practical
    change M^s≤n/2^42 at both
    apply max_le <;> apply Nat.floor_le_floor
    · change n*c/2^143≤max 0 (c-2)*(Real.log 2-p.ε)*n/2^40
      nlinarith only [mul_le_mul_of_nonneg_right d np.le,mul_nonneg np.le cp.le]
    · nlinarith only [both,mul_le_mul_of_nonneg_right d np.le,mul_le_mul_of_nonneg_right cm np.le]
  · rw [ite_eq_right practical,ite_eq_right (fun ht=>n3 ht.1),ite_eq_right n2,ite_eq_right noAngle]
    apply le_trans _ (le_max_right ..)
    apply le_trans _ (le_max_right ..)
    apply le_trans _ (le_max_right ..)
    apply max_le
    · apply le_trans _ (le_max_left ..)
      rw [ite_eq_left (show 512≤(p.n:ℕ) ∧ p.ε≤1/512 ∧ p.γ/p.R≤7/10 from ⟨n512,eps,gr⟩),min_eq_left nle]
      apply Nat.floor_le_floor
      change n*c/2^143 ≤ c*n/2^35
      nlinarith only [mul_nonneg np.le cp.le]
    · apply le_trans _ (le_max_right ..)
      let r:=s+1
      have sc:=(rankFacts h.margin).2.1
      have s125:125≤s:=(rankFacts h.margin).1
      have rn:(r:ℝ)=(s:ℝ)+1:=by dsimp only [r];push_cast;rfl
      have ns:10*c≤n:=h.samples
      have rlt:(r:ℝ)<(p.n:ℝ):=by linarith only [sc,rn,ns,cm]
      have rltN:r<(p.n:ℕ):=by exact_mod_cast rlt
      have r2:2≤r:=by dsimp only [r];omega
      have mem:r-2∈Finset.range ((p.n:ℕ)-2):=Finset.mem_range.mpr (by omega)
      apply le_trans _ (Finset.le_sup (b:=r-2) mem)
      rw [Nat.sub_add_cancel r2]
      apply le_trans _ (le_max_right ..)
      apply le_trans _ (le_max_left ..)
      have gate:=repeatedLower h.margin h.samples ep lp h.room rp yp
      exact (Nat.floor_le_floor gate).trans (by rw [Nat.floor_natCast];rfl)

lemma publicLower {p:Params} (h:Inputs p.n ((p.R/p.γ)^2) p.ε) (rp:0<p.R) (yp:0<p.γ) :
    lower p.n ((p.R/p.γ)^2) p.ε≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) := geometricLower h.geometry rp yp

lemma publicUpper (p:Params) :
    SeparableLogisticLossGD.budget p (0:Fin 1)≤count p := by
  unfold SeparableLogisticLossGD.budget
  rw [show (2:ℝ)^35=34359738368 by norm_num]
  exact (min_le_right ..).trans (min_le_left ..)

lemma publicRatio {p:Params} (h:Inputs p.n ((p.R/p.γ)^2) p.ε) (rp:0<p.R) (yp:0<p.γ) :
    let L:=Real.log (1/(2*(p.n:ℝ)*p.ε))
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^180*L^33*((SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1) :=
  (Nat.cast_le.mpr (publicUpper p)).trans ((ratio h).trans
    (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (publicLower h rp yp)) le_rfl)
      (by obtain ⟨_,_,_,lp,_⟩:=accuracy h;positivity)))

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

lemma profile {n c ε:ℝ} (h:Inputs n c ε) :
    let L:=span n ε
    let V:=L/(c*Real.log c)
    let M:=unitPrice n c ε
    let s:=level c
    M^s≤V^c ∧ V^c≤L^21*M^s := by
  intro L V M s
  let q:=bits c
  let r:=(s:ℝ)+1
  have cm:=h.margin
  obtain ⟨_,cp,_,lp,l1,_,_,_⟩:=accuracy h
  obtain ⟨s125,sc,cs,q6,qc,logc⟩:=rankFacts cm
  have qr:(1:ℝ)≤q:=by exact_mod_cast (show 1≤q by dsimp only [q];omega)
  have r1:1≤r:=by dsimp only [r];linarith only [Nat.cast_nonneg (α:=ℝ) s]
  have rr:=zero_lt_one.trans_le r1
  have qp:=zero_lt_one.trans_le qr
  have rc:r≤c:=by dsimp only [r,s];linarith only [sc]
  have c2:c≤2*r:=by
    dsimp only [r,s]
    have ss:(125:ℝ)≤level c:=by exact_mod_cast s125
    linarith only [ss,cs]
  have logp:0<Real.log c:=Real.log_pos (by linarith only [cm])
  have lq:Real.log c≤3*(q:ℝ):=by
    have z:=Real.log_le_log cp (show c≤96*c by linarith)
    exact z.trans logc
  have pow:(2:ℝ)^q≤r:=by dsimp only [r];exact_mod_cast (show 2^q≤s+1 from Nat.pow_log_le_self 2 (by omega : s+1≠0))
  have ql:(q:ℝ)≤2*Real.log c:=by
    have z:=Real.log_le_log (by positivity) (pow.trans rc)
    rw [Real.log_pow] at z
    nlinarith only [z,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le qp.le]
  have Mpos:0<M:=div_pos lp (by positivity)
  have Vpos:0<V:=div_pos lp (by positivity)
  have MId:M*(2^16*r*q)=L:=div_mul_cancel₀ _ (by positivity)
  have big:2^18*c^2≤L:=(bigCosts cm lp h.growing).2
  have M1:1≤M:=by
    have bound:=mul_le_mul rc qc qp.le cp.le
    by_contra! bad
    nlinarith only [mul_lt_mul_of_pos_right bad (show 0<2^16*r*(q:ℝ) by positivity),MId,big,bound,sq_nonneg c]
  have ML:M≤L:=by nlinarith only [MId,mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le r1 qr) Mpos.le,Mpos.le]
  have mv:M≤V:=by
    change L/(2^16*r*q)≤L/(c*Real.log c)
    apply div_le_div_of_nonneg_left lp.le (mul_pos cp logp)
    nlinarith only [mul_le_mul c2 lq logp.le (show 0≤2*r by positivity),mul_nonneg rr.le qp.le]
  have vm:V≤2^17*M:=by
    apply (div_le_iff₀ (mul_pos cp logp)).mpr
    nlinarith only [MId,mul_le_mul_of_nonneg_left (mul_le_mul rc ql qp.le cp.le) Mpos.le]
  refine ⟨?_,?_⟩
  · rw [←Real.rpow_natCast]
    exact (Real.rpow_le_rpow Mpos.le mv (Nat.cast_nonneg _)).trans (Real.rpow_le_rpow_of_exponent_le (M1.trans mv) (by linarith only [sc]))
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos Vpos _) (by positivity)).mp
  rw [Real.log_rpow Vpos,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have z:=Real.log_le_log Vpos vm
  rw [Real.log_mul (by norm_num) Mpos.ne',Real.log_pow] at z
  have LM:=Real.log_le_log Mpos ML
  have one:=Real.log_nonneg M1
  have grow:c≤Real.log L:=h.growing
  push_cast at *
  nlinarith only [mul_le_mul_of_nonneg_left z cp.le,mul_le_mul_of_nonneg_right cs.le one,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le cp.le,LM,grow]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
