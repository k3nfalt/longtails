import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.IntermediateComparison

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs OracleTemplate

lemma adjustedPublicLower {p:Params} {L:ℝ} (ell:L=Real.log (1/(2*(p.n:ℝ)*p.ε)))
    (h:ThermalInputs L ((p.R/p.γ)^2)) (samples:max (10*(p.R/p.γ)^2) (20*Real.log L)≤(p.n:ℝ)) :
    max ⌊(p.n:ℝ)*((p.R/p.γ)^2)/2^143⌋₊ (adjusted L ((p.R/p.γ)^2))≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) := by
  have l1:1<L:=by
    apply (Real.log_lt_log_iff zero_lt_one h.positive).mp
    simpa only [Real.log_one] using h.logPos
  subst L
  unfold SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  rw [ite_eq_left (And.intro l1 (And.intro h.deep (And.intro h.margin (And.intro h.room samples))))]
  exact le_rfl

lemma publicLower {p:Params} {L:ℝ} (ell:L=Real.log (1/(2*(p.n:ℝ)*p.ε)))
    (h:Inputs L ((p.R/p.γ)^2)) (samples:max (10*(p.R/p.γ)^2) (20*Real.log L)≤(p.n:ℝ)) :
    max ⌊(p.n:ℝ)*((p.R/p.γ)^2)/2^143⌋₊ (closed L ((p.R/p.γ)^2))≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) := by
  exact (max_le_max_left _ (preserves h)).trans (adjustedPublicLower ell h.toThermal samples)

lemma clockCap {p:Params} {L:ℝ} (ell:L=Real.log (1/(2*(p.n:ℝ)*p.ε)))
    (h:Inputs L ((p.R/p.γ)^2)) (samples:max (10*(p.R/p.γ)^2) (20*Real.log L)≤(p.n:ℝ)) :
    let c:=(p.R/p.γ)^2
    max ⌊(p.n:ℝ)*c/2^143⌋₊ (horizon L c)+1≤8*(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)+1) := by
  intro c
  have old:=TournamentEstimate.publicLower ell h samples
  have s:⌊(p.n:ℝ)*c/2^143⌋₊≤_ := (le_max_left ..).trans old
  have d:closed L c≤_ := (le_max_right ..).trans old
  have r:=(comparisonClock h).2
  change horizon L c+1≤8*(closed L c+1) at r
  omega

lemma publicRatio {p:Params} {L:ℝ} (ell:L=Real.log (1/(2*(p.n:ℝ)*p.ε))) (ep:0<p.ε)
    (h:Inputs L ((p.R/p.γ)^2)) (samples:max (10*(p.R/p.γ)^2) (20*Real.log L)≤(p.n:ℝ)) :
    let c:=(p.R/p.γ)^2
    let Q:=Real.log (Real.log L)
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^185*(L^10*Real.exp (24*c/Q))*((SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1) := by
  intro c Q
  let K:=L^10*Real.exp (24*c/Q)
  have ub:=TournamentEstimate.compare ell ep h
  have cap:=(clockCap ell h samples)
  have rr:(max ⌊(p.n:ℝ)*c/2^143⌋₊ (horizon L c):ℝ)+1≤8*((SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1):=by exact_mod_cast cap
  rw [←Nat.cast_max (α:=ℝ)] at rr
  have ku:0≤2^182*K:=by have :=h.positive;positivity
  change _≤2^182*K*_ at ub
  change _≤2^185*K*_
  exact ub.trans ((mul_le_mul_of_nonneg_left rr ku).trans_eq (by ring))

lemma profile {p:Params} {L:ℝ} (ell:L=Real.log (1/(2*(p.n:ℝ)*p.ε))) (ep:0<p.ε)
    (h:Inputs L ((p.R/p.γ)^2)) (samples:max (10*(p.R/p.γ)^2) (20*Real.log L)≤(p.n:ℝ)) :
    let n:=(p.n:ℝ)
    let c:=(p.R/p.γ)^2
    let Q:=Real.log (Real.log L)
    let Y:=L/(c*(Q+Real.log Q+1))
    let P:=1+n*c+(Real.exp 1*Y)^c
    let B:=(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1
    P≤2^145*L^9*Real.exp (20*c/Q)*B ∧
      (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^45*Real.exp (2*c/Q)*P := by
  intro n c Q Y P B
  let z:=Real.log L
  let t:=horizon L c
  have lp:=h.positive
  have qp:0<Q:=by linarith only [h.deep]
  have cm:128≤c:=h.margin
  have cp:0<c:=by linarith
  have fp:0<Q+Real.log Q+1:=by linarith only [h.deep,Real.log_nonneg (show 1≤Q by linarith only [h.deep])]
  have yp:0<Y:=div_pos lp (mul_pos cp fp)
  have l1:1≤L:=by apply (Real.log_le_log_iff zero_lt_one lp).mp;rw [Real.log_one];exact h.logPos.le
  have gate:=TournamentEstimate.publicLower ell h samples
  have sample:⌊n*c/2^143⌋₊≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=(le_max_left ..).trans gate
  have fit:(t:ℝ)+1≤8*B:=by
    have cap:=(clockCap ell h samples)
    have a:horizon L c+1≤max ⌊n*c/2^143⌋₊ (horizon L c)+1:=Nat.succ_le_succ (le_max_right ..)
    dsimp only [B,t];exact_mod_cast a.trans cap
  have v:n*c/2^143<B:=(Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr sample) le_rfl)
  rw [div_lt_iff₀ (by norm_num)] at v
  have one:1≤B:=by dsimp only [B];linarith only [Nat.cast_nonneg (α:=ℝ) (SeparableLogisticLossGDLowerBound.budget p (0:Fin 1))]
  have logT:c*(Real.log Y+1)-9*z-20*c/Q≤Real.log ((t:ℝ)+1):=(count h).1
  have lower:(Real.exp 1*Y)^c≤L^9*Real.exp (20*c/Q)*((t:ℝ)+1):=by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) yp) _) (by positivity)).mp
    rw [Real.log_rpow (mul_pos (Real.exp_pos _) yp),Real.log_mul (Real.exp_pos _).ne' yp.ne',Real.log_exp,
      Real.log_mul (by positivity : L^9*Real.exp (20*c/Q)≠0) (by positivity : (t:ℝ)+1≠0),
      Real.log_mul (pow_pos lp 9).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_pow]
    push_cast;nlinarith only [logT]
  have pay:1≤L^9*Real.exp (20*c/Q):=one_le_mul_of_one_le_of_one_le (one_le_pow₀ l1) (Real.one_le_exp (by positivity))
  have np:0≤n:=Nat.cast_nonneg _
  have nc:=mul_nonneg np cp.le
  have lift:1≤Real.exp (2*c/Q):=Real.one_le_exp (by positivity)
  constructor
  · have cash:=lower.trans (mul_le_mul_of_nonneg_left fit (by positivity))
    change (Real.exp 1*Y)^c≤L^9*Real.exp (20*c/Q)*(8*B) at cash
    change 1+n*c+(Real.exp 1*Y)^c≤_
    nlinarith only [one,v,cash,mul_le_mul_of_nonneg_right pay (zero_le_one.trans one)]
  · obtain ⟨large,small⟩:=upper ell ep h
    have part:=mul_le_mul_of_nonneg_right lift (show 0≤1+n*c by linarith)
    have xp:=Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 1) yp) c
    dsimp only [P]
    by_cases test:Real.log n≤2*c*z
    · nlinarith only [(small test).2,part]
    · nlinarith only [large (lt_of_not_ge test),part,nc,mul_nonneg (zero_le_one.trans lift) xp.le]

lemma sampleRate {p:Params} {L:ℝ} (ell:L=Real.log (1/(2*(p.n:ℝ)*p.ε))) (ep:0<p.ε)
    (h:Inputs L ((p.R/p.γ)^2)) (samples:max (10*(p.R/p.γ)^2) (20*Real.log L)≤(p.n:ℝ))
    (large:2*((p.R/p.γ)^2)*Real.log L<Real.log (p.n:ℝ)) :
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^182*((SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1) := by
  let n:=(p.n:ℝ)
  let c:=(p.R/p.γ)^2
  let B:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
  have ub:=(upper ell ep h).1 large
  have gate:=TournamentEstimate.publicLower ell h samples
  have lb:⌊n*c/2^143⌋₊≤B:=(le_max_left ..).trans gate
  have v:n*c/2^143<(B:ℝ)+1:=(Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr lb) le_rfl)
  rw [div_lt_iff₀ (by norm_num)] at v
  nlinarith only [ub,v,Nat.cast_nonneg (α:=ℝ) B]

lemma uniform {p:Params} (rp:0<p.R) (yp:0<p.γ) (ep:0<p.ε) :
    let n:=(p.n:ℝ)
    let c:=(p.R/p.γ)^2
    let L:=Real.log (1/(2*n*p.ε))
    let z:=Real.log L
    let Q:=Real.log z
    1<L → 64≤Q → 128≤c → 10*c≤n → c≤z*Q →
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^185*L^48*((SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1) := by
  intro n c L z Q one deep cm samples right
  let B:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
  have bp:0≤B:=Nat.cast_nonneg _
  have lp:=zero_lt_one.trans one
  have zp:0<z:=Real.log_pos one
  have qp:0<Q:=by linarith
  have cp:0<c:=by linarith
  have promote (j:ℕ) (low:j≤48) (K:ℝ) (ks:K≤2^185) :
      K*L^j*(B+1)≤2^185*L^48*(B+1):=
    mul_le_mul_of_nonneg_right (mul_le_mul ks (pow_le_pow_right₀ one.le low) (pow_nonneg lp.le _) (by norm_num)) (by linarith)
  by_cases many:20*z≤n
  · have adm:Inputs L c:=⟨lp,zp,deep,cm,enough lp zp deep cp.le right⟩
    have ub:=TournamentEstimate.publicRatio (L:=L) (p:=p) rfl ep adm (max_le samples many)
    have e:Real.exp (24*c/Q)≤L^24:=by
      apply (Real.log_le_log_iff (Real.exp_pos _) (pow_pos lp _)).mp
      rw [Real.log_exp,Real.log_pow];push_cast
      apply (div_le_iff₀ qp).mpr
      linarith only [mul_le_mul_of_nonneg_left right (by norm_num : (0:ℝ)≤24),show 24*(z*Q)=(24*z)*Q by ring]
    have b:L^10*Real.exp (24*c/Q)≤L^34:=(mul_le_mul_of_nonneg_left e (pow_nonneg lp.le 10)).trans_eq (by ring)
    exact ub.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤2^185)) (by linarith : 0≤B+1)).trans
      (promote 34 (by decide) _ le_rfl))
  have few:n<20*z:=lt_of_not_ge many
  have np:0<n:=by linarith
  have fine:p.ε*n^2<1:=by
    have eq:L= -Real.log 2-Real.log n-Real.log p.ε:=by
      dsimp only [L];rw [one_div,Real.log_inv,Real.log_mul (by positivity) ep.ne',Real.log_mul (by norm_num) np.ne'];ring
    have size:20*z≤L:=by
      obtain ⟨zz,_,big⟩:=scales lp zp deep
      have zz':1024≤z:=zz
      have pz:z≤z^8:=by simpa only [pow_one] using pow_le_pow_right₀ (show 1≤z by linarith only [zz']) (by decide : 1≤8)
      nlinarith only [big,pz,zp]
    apply (Real.log_lt_log_iff (mul_pos ep (sq_pos_of_pos np)) zero_lt_one).mp
    rw [Real.log_mul ep.ne' (sq_pos_of_pos np).ne',Real.log_one,Real.log_pow];push_cast
    linarith only [eq,few,size,Real.log_le_sub_one_of_pos np,Real.log_two_gt_d9]
  by_cases left:c≤z
  · exact (HighPrecision.publicRatio ⟨cm,samples,ep,fine,left⟩ rp yp).trans (promote 33 (by decide) _ (by norm_num))
  · exact (Intermediate.comparison ⟨ep,fine,samples,lp,zp,deep,le_of_not_ge left,by change c≤2*z;linarith only [samples,few]⟩ rp yp).trans
      (promote 48 le_rfl _ (by norm_num))

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
