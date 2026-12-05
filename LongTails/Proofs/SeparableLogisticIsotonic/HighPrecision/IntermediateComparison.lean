import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentRate
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.Comparison

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.Intermediate
open LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
open LongTails.Setups.SeparableLogisticLossGD LongTails.Algorithms.SeparableLogisticContactStep

structure Middle (n c ε:ℝ):Prop where
  positive:0<ε
  precision:ε*n^2<1
  samples:10*c≤n
  spanPos:0<span n ε
  logPos:0<Real.log (span n ε)
  scale:64≤Real.log (Real.log (span n ε))
  low:Real.log (span n ε)≤c
  high:c≤2*Real.log (span n ε)

lemma numeric {n c ε:ℝ} (h:Middle n c ε) :
    let L:=span n ε
    let z:=Real.log L
    TournamentEstimate.Inputs L (2*z) ∧ Inputs n (c/2) ε ∧ 2^18*c^2≤Real.sqrt L := by
  intro L z
  let Q:=Real.log z
  have qp:64≤Q:=h.scale
  have zp:0<z:=h.logPos
  have qq:0<Q:=by linarith
  obtain ⟨z1,zq,big⟩:=TournamentEstimate.scales h.spanPos h.logPos h.scale
  change 1024≤z at z1
  change 32*Q≤z at zq
  change 2^20*z^8≤L at big
  have sufficient:=TournamentEstimate.enough h.spanPos h.logPos h.scale (c:=2*z) (by positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_left qp zp.le,zp])
  have reference:TournamentEstimate.Inputs L (2*z):=
    ⟨h.spanPos,zp,qp,by linarith only [z1],sufficient⟩
  have cp:0<c:=zp.trans_le h.low
  have half:Inputs n (c/2) ε:=
    ⟨by linarith only [h.low,z1],by linarith only [h.samples,cp],h.positive,h.precision,by change c/2≤z;linarith only [h.high]⟩
  refine ⟨reference,half,?_⟩
  have rr:=Real.sq_sqrt h.spanPos.le
  have a:c^2≤(2*z)^2:=pow_le_pow_left₀ cp.le h.high 2
  have bb:(1024:ℝ)^4≤z^4:=pow_le_pow_left₀ (by norm_num) z1 4
  have cc:c^2*c^2≤(2*z)^2*(2*z)^2:=mul_self_le_mul_self (sq_nonneg c) a
  by_contra! bad
  have zzz:=mul_self_lt_mul_self (Real.sqrt_nonneg L) bad
  nlinarith only [big,rr,zzz,cc,mul_le_mul_of_nonneg_right bb (pow_nonneg zp.le 4)]

lemma upper {p:Params} (h:Middle p.n ((p.R/p.γ)^2) p.ε) :
    let L:=span p.n p.ε
    let c:=(p.R/p.γ)^2
    let M:=unitPrice p.n c p.ε
    (count p:ℝ)≤2^35*(1+(p.n:ℝ)*c+L^48*M^(level c))+1 := by
  intro L c M
  let n:ℝ:=p.n
  let s:=level c
  let q:=bits c
  let r:=(s:ℝ)+1
  let z:=Real.log L
  let Q:=Real.log z
  let P:=L/(2*z*Q)
  let R:=1+P
  let D:=Real.log ((3/2)*Real.log R)+Real.log (Real.log ((3/2)*Real.log R))+1
  let u:=1/((R-1)*D)
  let A:=131072*max n (2*c/p.ε)*c
  have Lp:0<L:=h.spanPos
  have zp:0<z:=h.logPos
  have qp:64≤Q:=h.scale
  have ep:=h.positive
  have qpos:0<Q:=by linarith
  obtain ⟨adm,half,room⟩:=numeric h
  obtain ⟨np,_,_,_,L1,_,ln,le⟩:=accuracy half
  obtain ⟨zz,_,big⟩:=TournamentEstimate.scales h.spanPos h.logPos h.scale
  change 1024≤z at zz
  change 2^20*z^8≤L at big
  have cm:128≤c:=by linarith only [h.low,zz]
  have cmax:c≤2*z:=h.high
  have cp:0<c:=by linarith
  obtain ⟨s125,sc,cs,q6,qc,logc⟩:=rankFacts cm
  have qr:(1:ℝ)≤q:=by exact_mod_cast (show 1≤q by dsimp only [q];omega)
  have qrpos:=zero_lt_one.trans_le qr
  have rr:1≤r:=by dsimp only [r];linarith only [Nat.cast_nonneg (α:=ℝ) s]
  have rp:=zero_lt_one.trans_le rr
  have rc:r≤c:=by dsimp only [r,s];linarith only [sc]
  have qpow:(2:ℝ)^q≤r:=by dsimp only [r];exact_mod_cast (show 2^q≤s+1 from Nat.pow_log_le_self 2 (by omega : s+1≠0))
  have q3:(q:ℝ)≤3*Q:=by
    have lg:=Real.log_le_log (by positivity : 0<(2:ℝ)^q) (qpow.trans (rc.trans cmax))
    rw [Real.log_pow,Real.log_mul (by norm_num) zp.ne'] at lg
    nlinarith only [lg,Real.log_two_lt_d9,qp,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le qrpos.le]
  have lc:Real.log c≤Q+1:=by
    have lg:=Real.log_le_log cp cmax
    rw [Real.log_mul (by norm_num) zp.ne'] at lg;linarith only [lg,Real.log_two_lt_d9]
  have Mpos:0<M:=div_pos Lp (by positivity)
  have Mi:M*(2^16*r*q)=L:=div_mul_cancel₀ _ (by positivity)
  have Lroom:2^18*c^2≤L:=by
    have sq:=Real.sq_sqrt Lp.le
    have sqrt1:1≤Real.sqrt L:=by nlinarith only [room,cm,sq_nonneg (c-1)]
    nlinarith only [sq,mul_le_mul_of_nonneg_right sqrt1 (Real.sqrt_nonneg L),room]
  have M1:1≤M:=by
    by_contra! bad
    nlinarith only [mul_lt_mul_of_pos_right bad (show 0<2^16*r*(q:ℝ) by positivity),Mi,Lroom,mul_le_mul rc qc qrpos.le cp.le,sq_nonneg c]
  have ml:M≤L:=by nlinarith only [Mi,Mpos,mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le rr qr) Mpos.le]
  obtain ⟨P1,R2,u0,ul,flat,mark,_,_⟩ :=TournamentEstimate.price adm (J:=Q) le_rfl (by
    have e:1≤Real.log Q:=by apply (Real.exp_le_exp).mp;rw [Real.exp_log qpos];linarith only [qp,Real.exp_one_lt_d9]
    change Q≤Q+Real.log Q-1;linarith only [e])
  change 1≤P at P1
  change 2≤R at R2
  change 0≤u at u0
  change u*L≤2*z at ul
  have Rpos:0<R:=by linarith
  have Rprice:R≤2^19*M:=by
    have Pi:P*(2*z*Q)=L:=div_mul_cancel₀ _ (by positivity)
    apply le_trans (show R≤2*P by dsimp only [R];linarith) _
    apply (mul_le_mul_iff_left₀ (show 0<2*z*Q by positivity)).mp
    nlinarith only [Pi,Mi,mul_le_mul_of_nonneg_left (mul_le_mul (rc.trans cmax) q3 qrpos.le (show 0≤2*z by positivity)) Mpos.le,
      mul_nonneg (mul_nonneg zp.le qpos.le) Mpos.le]
  have logR:c*Real.log R≤(s:ℝ)*Real.log M+32*z:=by
    have lg:=Real.log_le_log Rpos Rprice
    rw [Real.log_mul (by norm_num) Mpos.ne',Real.log_pow] at lg
    push_cast at lg
    nlinarith only [mul_le_mul_of_nonneg_left lg cp.le,
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le cp.le,cmax,mul_le_mul_of_nonneg_right cs.le (Real.log_nonneg M1),Real.log_le_log Mpos ml,zp]
  have logn:Real.log n≤L+1:=ln
  have loge:-Real.log p.ε≤2*L+2:=le
  have cL:c≤L:=by nlinarith only [Lroom,cm,sq_nonneg (c-1)]
  have ap:0<A:=mul_pos (mul_pos (by norm_num) (np.trans_le (le_max_left ..))) cp
  have La:Real.log A≤5*L:=by
    dsimp only [A];rw [Real.log_mul (by positivity) cp.ne',Real.log_mul (by norm_num) (np.trans_le (le_max_left ..)).ne',
      show (131072:ℝ)=2^17 by norm_num,Real.log_pow];push_cast
    rcases le_total n (2*c/p.ε) with sm|lg
    · rw [max_eq_right sm, Real.log_div (by positivity) ep.ne',Real.log_mul (by norm_num) cp.ne']
      linarith only [Real.log_le_sub_one_of_pos cp,loge,cL,Lroom,cm,Real.log_two_lt_d9,sq_nonneg (c-1)]
    · rw [max_eq_left lg];linarith only [Real.log_le_sub_one_of_pos cp,logn,cL,cm,Real.log_two_lt_d9]
  have price:5*A^u*R^c≤L^48*M^s:=by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (pow_pos Lp 48).ne' (pow_pos Mpos s).ne',Real.log_pow,Real.log_pow,Real.log_rpow ap,Real.log_rpow Rpos]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left La u0,ul,logR,Real.log_le_sub_one_of_pos (by norm_num : 0<(5:ℝ)),zz]
  have n1:1≤n:=by linarith only [h.samples,cm]
  have δ:=MarkerPrice.duration n1 (by linarith only [cm] : 1≤c) ep R2 u0 flat mark
  change c/(scale n c p.ε*p.ε)≤5*A^u*R^c at δ
  have hp:0<scale n c p.ε:=by unfold scale;positivity
  have t:=Nat.ceil_lt_add_one (show 0≤34359738368*(1+n*c+c/(scale n c p.ε*p.ε)) by positivity)
  change (count p:ℝ)<_ at t
  nlinarith only [t,δ,price]
end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.Intermediate

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.Intermediate
open LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs OracleTemplate
open LongTails.Algorithms.SeparableLogisticContactStep

lemma ratio {p:Params} (h:Middle p.n ((p.R/p.γ)^2) p.ε) :
    let n:=(p.n:ℝ)
    let c:=(p.R/p.γ)^2
    let L:=span n p.ε
    (count p:ℝ) ≤ 2^180*L^48*((lower n c p.ε:ℝ)+1) := by
  intro n c L
  obtain ⟨_,half,_⟩:=numeric h
  obtain ⟨np,_,_,lp,l1,_,_,_⟩:=accuracy half
  let v:=(unitPrice n c p.ε)^(level c)
  let t:ℝ:=lower n c p.ε
  have n0:0≤t:=Nat.cast_nonneg _
  have a:⌊n*c/2^143⌋₊≤lower n c p.ε:=le_max_left ..
  have b:⌊v⌋₊≤lower n c p.ε:=le_max_right ..
  have low:n*c/2^143<t+1:=(Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr a) le_rfl)
  have rank:v<t+1:=(Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr b) le_rfl)
  rw [div_lt_iff₀ (by norm_num)] at low
  have pow1:1≤L^48:=one_le_pow₀ l1
  have hi:=Intermediate.upper h
  change (count p:ℝ)≤2^35*(1+n*c+L^48*v)+1 at hi
  nlinarith only [hi,low, mul_le_mul_of_nonneg_left rank.le (show 0≤L^48 by positivity),
    mul_le_mul_of_nonneg_right pow1 (show 0≤t+1 by linarith),n0]


lemma comparison {p:Params} (h:Middle p.n ((p.R/p.γ)^2) p.ε) (rp:0<p.R) (yp:0<p.γ) :
    let L:=span p.n p.ε
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ) ≤ 2^180*L^48*((SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)+1) := by
  obtain ⟨_,half,room⟩:=numeric h
  have cm:=half.margin
  have g:Geometry p.n ((p.R/p.γ)^2) p.ε:=⟨by linarith,h.samples,h.positive,h.precision,h.spanPos,room⟩
  exact (Nat.cast_le.mpr (publicUpper p)).trans ((Intermediate.ratio h).trans
    (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (geometricLower g rp yp)) le_rfl)
      (by have := h.spanPos;positivity)))

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.Intermediate
