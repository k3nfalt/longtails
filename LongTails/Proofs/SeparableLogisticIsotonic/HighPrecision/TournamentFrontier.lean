import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate

lemma priceFloor {L c:ℝ} (h:ThermalInputs L c) :
    let z:=Real.log L
    let Q:=Real.log z
    let J:=Q+Real.log Q+1
    let Y:=L/(c*J)
    let T:=adjusted L c
    c*(Real.log Y+1)-9*z-20*c/Q-128*c^2*z/L ≤ Real.log ((T:ℝ)+1) := by
  intro z Q J Y T
  let v:=slack L c
  let d:=degree L c
  let b:=clock L c
  let K:=weight L c
  have lp:=h.positive
  have zp:=h.logPos
  have qp:64≤Q:=h.deep
  have cm:=h.margin
  have cp:0<c:=by linarith
  have qpos:0<Q:=by linarith
  obtain ⟨zz,zq,v1,vc,d2,dl,du,k1,kb,bt,blo,lc⟩:=thermalGeometry h
  change 1024≤z at zz
  change 32*Q≤z at zq
  change 1≤v at v1
  change (d:ℝ)+4+v≤c at dl
  change c<(d:ℝ)+5+v at du
  change (K:ℝ)≤Q+Real.log Q+17 at kb
  change (b:ℝ)≤L-64*c*z at bt
  change Real.log c≤z at lc
  have dn:0<d:=by dsimp only [d];omega
  have dr:0<(d:ℝ):=by exact_mod_cast dn
  have dc:(d:ℝ)≤c:=by linarith only [dl,v1]
  have kn:0<K:=by dsimp only [K];omega
  have kr:0<(K:ℝ):=by exact_mod_cast kn
  have jp:Q≤J:=by dsimp only [J];linarith only [Real.log_nonneg (show 1≤Q by linarith)]
  have jpos:=qpos.trans_le jp
  have yp:0<Y:=div_pos lp (mul_pos cp jpos)
  have ly:Real.log Y=z-Real.log c-Real.log J:=by
    dsimp only [Y];rw [Real.log_div lp.ne' (mul_pos cp jpos).ne',Real.log_mul cp.ne' jpos.ne'];ring
  have lymax:Real.log Y+1≤z+1:=by
    linarith only [ly,Real.log_nonneg (show 1≤c by linarith),Real.log_nonneg (show 1≤J by linarith)]
  have dw:Real.log (K:ℝ)-Real.log J≤16/Q:=by
    have l:=Real.log_le_sub_one_of_pos (div_pos kr jpos)
    rw [Real.log_div kr.ne' jpos.ne'] at l
    have jet:(K:ℝ)≤J+16:=by dsimp only [J];linarith only [kb]
    have kk:(K:ℝ)/J-1≤16/J:=by
      apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ jpos).mpr
      nlinarith only [jet,div_mul_cancel₀ (16:ℝ) jpos.ne',add_mul (16/J) 1 J,one_mul J]
    exact l.trans (kk.trans (div_le_div_of_nonneg_left (by norm_num) qpos jp))
  have weight:(d:ℝ)*(Real.log (K:ℝ)-Real.log J)≤16*c/Q:=by
    have t:=mul_le_mul_of_nonneg_left dw dr.le
    have dd:=mul_le_mul_of_nonneg_right dc (show 0≤16/Q by positivity)
    linarith only [t,dd,show c*(16/Q)=16*c/Q by ring]
  let t:=64*c*z/L
  have tp:0<t:=by dsimp only [t];positivity
  have t1:t≤1/2:=by
    dsimp only [t];rw [div_le_iff₀ lp]
    nlinarith only [h.room,mul_nonneg cp.le zp.le]
  have rest:0<1-t:=by linarith
  have lr:-(2*t)≤Real.log (1-t):=by
    have le:=Real.log_le_sub_one_of_pos (inv_pos.mpr rest)
    rw [Real.log_inv] at le
    have rhs:(1-t)⁻¹≤1+2*t:=by
      rw [←one_div,div_le_iff₀ rest]
      nlinarith only [mul_le_mul_of_nonneg_right t1 tp.le]
    linarith only [le,rhs]
  have Upos:0<L-64*c*z:=by
    have tt:t*L=64*c*z:=div_mul_cancel₀ _ lp.ne'
    nlinarith only [tt,mul_le_mul_of_nonneg_right t1 lp.le,lp]
  have ueq:L-64*c*z=L*(1-t):=by dsimp only [t];field_simp
  have lu:Real.log (L-64*c*z)≥z-2*t:=by rw [ueq,Real.log_mul lp.ne' rest.ne'];linarith only [lr]
  have pay:(d:ℝ)*Real.log (L-64*c*z) ≥ (d:ℝ)*z-128*c^2*z/L :=by
    have l:=mul_le_mul_of_nonneg_left lu dr.le
    have r:=mul_le_mul_of_nonneg_right dc tp.le
    have eq:128*c^2*z/L=2*c*t:=by unfold t;ring
    linarith only [l,r,eq,show (d:ℝ)*(z-2*t)=(d:ℝ)*z-2*((d:ℝ)*t) by ring]
  have rankloss:(c-(d:ℝ))*(Real.log Y+1)≤7*z+2*c/Q:=by
    have L0:=mul_le_mul_of_nonneg_left lymax (sub_nonneg.mpr dc)
    have L1:=mul_le_mul_of_nonneg_right (show c-(d:ℝ)≤5+v by linarith only [du]) (show 0≤z+1 by linarith)
    have coeff:v*(z+1)≤z+1+2*c/Q:=by
      rcases le_total (c/(z*Q)) 1 with small|large
      · change max 1 (c/(z*Q))*(z+1)≤_;rw [max_eq_left small,one_mul];exact le_add_of_nonneg_right (by positivity)
      · change max 1 (c/(z*Q))*(z+1)≤_;rw [max_eq_right large]
        have i:c/(z*Q)*z=c/Q:=by field_simp
        rw [mul_add,i,mul_one,show 2*c/Q=2*(c/Q) by ring]
        have bound:c/(z*Q)≤c/Q:=by rw [←i];exact le_mul_of_one_le_right (by positivity) (by linarith only [zz])
        linarith only [bound,zz]
    linarith only [coeff,L0,L1,zz]
  let U:=L-64*c*z
  have fp:0<Real.exp 1*U/((d:ℝ)*K):=div_pos (mul_pos (Real.exp_pos _) Upos) (mul_pos dr kr)
  let F:=(Real.exp 1*U/((d:ℝ)*K))^d/(3*Real.sqrt (d:ℝ))
  have fpos:0<F:=by dsimp only [F];positivity
  have tlog:=Real.log_le_log fpos (Nat.lt_floor_add_one F).le
  change Real.log F≤Real.log ((T:ℝ)+1) at tlog
  have lnF:Real.log F=(d:ℝ)*(1+Real.log U-Real.log (d:ℝ)-Real.log (K:ℝ))-Real.log 3-Real.log (d:ℝ)/2:=by
    dsimp only [F]
    rw [Real.log_div (pow_pos fp _).ne' (by positivity),Real.log_pow,
      Real.log_div (mul_pos (Real.exp_pos _) Upos).ne' (mul_pos dr kr).ne',
      Real.log_mul (Real.exp_pos _).ne' Upos.ne',Real.log_exp,Real.log_mul dr.ne' kr.ne',
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr dr).ne',Real.log_sqrt dr.le]
    ring
  rw [lnF] at tlog
  have lg:=Real.log_le_log dr dc
  have lc3:Real.log 3≤2:=by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))]
  dsimp only [U] at tlog
  rw [show 16*c/Q=16*(c/Q) by ring] at weight
  rw [show 2*c/Q=2*(c/Q) by ring] at rankloss
  rw [show 20*c/Q=20*(c/Q) by ring]
  nlinarith only [tlog,pay,lg,lc,lc3,zz,mul_le_mul_of_nonneg_left lg dr.le,ly,weight,rankloss,
    congrArg (fun v:ℝ=>(d:ℝ)*v) ly,div_nonneg cp.le qpos.le]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
