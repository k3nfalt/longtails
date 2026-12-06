import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerEstimate
import LongTails.Theorems.SeparableLogisticLossGD

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
lemma price {L c J:ℝ} (h:Inputs L c)
    (jq:Real.log (Real.log L)≤J) (top:J≤Real.log (Real.log L)+Real.log (Real.log (Real.log L))-1) :
    let z:=Real.log L
    let P:=L/(c*J)
    let R:=1+P
    let a:=(3/2:ℝ)*Real.log R
    let D:=Real.log a+Real.log (Real.log a)+1
    let u:=1/((R-1)*D)
    1≤P ∧ 2≤R ∧ 0≤u ∧ u*L≤c ∧
    (2/3:ℝ)^u+(1/3:ℝ)^u*R^(-(5/4:ℝ))≤1 ∧
    (∀x:ℝ,0<x→x≤1/4→x^u+R^(-(1+2*x*(1-x)))≤1) ∧
    c*Real.log R≤c*Real.log P+1 ∧ Real.log P≤z := by
  intro z P R a D u
  let Q:=Real.log z
  obtain ⟨z1,small,_,_,_,_,_,_,_,_,_,lc⟩:=geometry h
  change 1024≤z at z1
  change 32*Q≤z at small
  change Real.log c≤z/2 at lc
  have q1:64≤Q:=h.deep
  have cp1:1≤c:=by linarith only [h.margin]
  have cp:=zero_lt_one.trans_le cp1
  have zp:=h.logPos
  have lp:=h.positive
  have qp:0<Q:=by linarith
  change Q≤J at jq
  change J≤Q+Real.log Q-1 at top
  have jp:=qp.trans_le jq
  have j2:J≤2*Q:=by linarith only [top,Real.log_le_sub_one_of_pos qp]
  have jl:Real.log J≤3*Q:=by linarith only [Real.log_le_sub_one_of_pos jp,j2,qp]
  have pp:0<P:=div_pos lp (mul_pos cp jp)
  have pl:Real.log P=z-Real.log c-Real.log J:=by dsimp only [P];rw [Real.log_div lp.ne' (mul_pos cp jp).ne',Real.log_mul cp.ne' jp.ne'];ring
  have loglow:z/3≤Real.log P:=by linarith only [pl,lc,jl,small,z1]
  have p1:1≤P:=by apply (Real.log_le_log_iff zero_lt_one pp).mp;rw [Real.log_one];linarith only [loglow,z1]
  have rp:0<R:=by dsimp only [R];positivity
  have lg:=Real.log_le_log pp (show P≤R by dsimp only [R];linarith)
  have aq:Q-Real.log 2≤Real.log a:=by
    have v:=Real.log_le_log (show 0<z/2 by positivity) (show z/2≤a by dsimp only [a];linarith only [lg,loglow])
    rw [Real.log_div zp.ne' (by norm_num)] at v;exact v
  have aq2:Real.log Q-Real.log 2≤Real.log (Real.log a):=by
    have v:=Real.log_le_log (show 0<Q/2 by positivity) (show Q/2≤Real.log a by linarith only [aq,q1,Real.log_two_lt_d9])
    rw [Real.log_div qp.ne' (by norm_num)] at v;exact v
  have dq:J≤D:=by dsimp only [D];linarith only [top,aq,aq2,Real.log_two_lt_d9]
  have dp:=jp.trans_le dq
  have rdiff:R-1=P:=by dsimp only [R];ring
  have ug:u*(P*D)=1:=by dsimp only [u];rw [rdiff,div_mul_cancel₀ _ (mul_pos pp dp).ne']
  have pid:P*(c*J)=L:=div_mul_cancel₀ _ (mul_pos cp jp).ne'
  have lo:64≤Real.log R:=by linarith only [lg,loglow,z1]
  obtain ⟨r2,up,flat,mark⟩:=MarkerPrice.logPrice rp lo
  change 0≤u at up
  have ul:u*L≤c:=by
    have b:=mul_le_mul_of_nonneg_left dq (show 0≤u*P*c by positivity)
    nlinarith only [congrArg (fun x:ℝ=>u*x) pid,congrArg (fun x:ℝ=>c*x) ug,b]
  have cP:c≤P:=by
    apply (le_div_iff₀ (mul_pos cp jp)).mpr
    have room:2^16*c^2*z≤L:=h.room
    nlinarith only [room,mul_le_mul_of_nonneg_left (show J≤z by linarith only [j2,small,qp]) (sq_nonneg c),mul_nonneg (sq_nonneg c) zp.le]
  have inv:(1/P)*P=1:=div_mul_cancel₀ _ pp.ne'
  have lR:Real.log R≤Real.log P+1/P:=by
    rw [show R=P*(1+1/P) by dsimp only [R];linarith only [inv,mul_add P 1 (1/P),mul_one P,mul_comm P (1/P)],
      Real.log_mul pp.ne' (by positivity)]
    linarith only [Real.log_le_sub_one_of_pos (show 0<1+1/P by positivity)]
  have fit:=mul_le_mul_of_nonneg_right cP (one_div_pos.mpr pp).le
  exact ⟨p1,r2,up,ul,flat,mark,by nlinarith only [inv,fit,mul_le_mul_of_nonneg_left lR cp.le],
    by linarith only [pl,Real.log_nonneg cp1,Real.log_nonneg (show 1≤J by linarith)]⟩
end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
open LongTails.Setups.SeparableLogisticLossGD LongTails.Algorithms.SeparableLogisticContactStep

lemma upper {p:Params} {L:ℝ} (Le:L=Real.log (1/(2*(p.n:ℝ)*p.ε))) (ep:0<p.ε)
    (h:Inputs L ((p.R/p.γ)^2)) :
    let c:=(p.R/p.γ)^2
    let n:=(p.n:ℝ)
    let z:=Real.log L
    let t:=horizon L c
    let Q:=Real.log z
    let Y:=L/(c*(Q+Real.log Q+1))
    let U:=(OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)
    (2*c*z<Real.log n → U≤2^37*(1+n*c)) ∧
      (Real.log n≤2*c*z → U≤2^37*(1+n*c+L^10*Real.exp (24*c/Q)*((t:ℝ)+1)) ∧
        U≤2^45*(1+n*c+Real.exp (2*c/Q)*(Real.exp 1*Y)^c)) := by
  intro c n z t Q Y U
  let J:=Q+Real.log Q-1
  let P:=L/(c*J)
  let R:=1+P
  let a:=(3/2:ℝ)*Real.log R
  let D:=Real.log a+Real.log (Real.log a)+1
  let u:=1/((R-1)*D)
  let A:=131072*max n (2*c/p.ε)*c
  let E:=5*A^u*R^c
  have lp:=h.positive
  have zp:=h.logPos
  obtain ⟨zz,size,_,_,_,_,_,_,_,_,_,lc⟩:=geometry h
  have qq:64≤Q:=h.deep
  have cm:128≤c:=h.margin
  have room:2^16*c^2*z≤L:=h.room
  change 1024≤z at zz
  change 64≤Q at qq
  change 32*Q≤z at size
  change Real.log c≤z/2 at lc
  have cp:0<c:=by linarith
  have c1:1≤c:=by linarith
  have n1:1≤n:=by dsimp only [n];exact_mod_cast p.n.pos
  have np:=zero_lt_one.trans_le n1
  have qp:0<Q:=by linarith
  have lq1:1≤Real.log Q:=by apply (Real.exp_le_exp).mp;rw [Real.exp_log qp];linarith only [qq,Real.exp_one_lt_d9]
  have jq:Q≤J:=by dsimp only [J];linarith only [lq1]
  have jp:=qp.trans_le jq
  have pp:0<P:=div_pos lp (mul_pos cp jp)
  have nz:0≤n*c:=mul_nonneg np.le cp.le
  have le: -Real.log p.ε=L+Real.log 2+Real.log n:=by
    rw [Le,one_div,Real.log_inv,Real.log_mul (by positivity) ep.ne',Real.log_mul (by norm_num) np.ne'];ring
  have ap:0<A:=mul_pos (mul_pos (by norm_num) (np.trans_le (le_max_left ..))) cp
  have la:Real.log A≤L+Real.log n+2*z+20:=by
    dsimp only [A];rw [Real.log_mul (by positivity) cp.ne',Real.log_mul (by norm_num) (np.trans_le (le_max_left ..)).ne',
      show (131072:ℝ)=2^17 by norm_num,Real.log_pow];push_cast
    rcases le_total n (2*c/p.ε) with small|large
    · rw [max_eq_right small,Real.log_div (by positivity) ep.ne',Real.log_mul (by norm_num) cp.ne']
      linarith only [le,lc,zz,Real.log_two_lt_d9]
    · rw [max_eq_left large];linarith only [lp,lc,zz,Real.log_two_lt_d9]
  obtain ⟨p1,r2,up,ul,flat,mark,cR,lP⟩:=price h jq le_rfl
  change 2≤R at r2
  change 0≤u at up
  change u*L≤c at ul
  change c*Real.log R≤c*Real.log P+1 at cR
  change Real.log P≤z at lP
  have rp:0<R:=by linarith
  have epos:0<E:=by dsimp only [E];positivity
  have l5:Real.log 5≤4:=by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(5:ℝ))]
  have ebase:Real.log E≤c*(Real.log P+1)+u*(Real.log n+2*z+20)+5:=by
    dsimp only [E];rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow ap,Real.log_rpow rp]
    nlinarith only [l5,mul_le_mul_of_nonneg_left la up,ul,cR]
  have scaleCost:=MarkerPrice.duration n1 c1 ep r2 up flat mark
  change c/(scale n c p.ε*p.ε)≤E at scaleCost
  have sp:0<scale n c p.ε:=by unfold scale;positivity
  have upper:U≤2^35*(1+n*c+E)+1:=by
    have ub:OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)≤LongTails.Algorithms.SeparableLogisticContactStep.count p:=by
      unfold OracleTemplate.SeparableLogisticLossGD.budget;rw [show (2:ℝ)^35=34359738368 by norm_num];exact (min_le_right ..).trans (min_le_left ..)
    have round:=Nat.ceil_lt_add_one (show 0≤34359738368*(1+n*c+c/(scale n c p.ε*p.ε)) by positivity)
    change (LongTails.Algorithms.SeparableLogisticContactStep.count p:ℝ)<_ at round
    nlinarith only [Nat.cast_le (α:=ℝ).mpr ub,round,scaleCost]
  have largePoly:c*(2*c*z+2*z+20)≤L:=by
    nlinarith only [room,mul_le_mul_of_nonneg_right (show c≤c^2 by nlinarith only [sq_nonneg (c-1),cm]) zp.le,
      mul_le_mul_of_nonneg_left zz cp.le,mul_nonneg (sq_nonneg c) zp.le,cp]
  have tail:u*(2*c*z+2*z+20)≤1:=by
    apply (le_of_mul_le_mul_right (a:=L) _ lp)
    nlinarith only [largePoly,mul_le_mul_of_nonneg_right ul (show 0≤2*c*z+2*z+20 by positivity)]
  have quarter:u≤1/4:=by
    by_contra! bad
    nlinarith only [mul_lt_mul_of_pos_right bad (show 0<2*c*z+2*z+20 by positivity),tail,mul_nonneg cp.le zp.le,zz]
  constructor
  · intro large
    have logn:0≤Real.log n:=Real.log_nonneg n1
    have rent:u*(2*z+20)≤1:=by nlinarith only [tail,mul_nonneg (mul_nonneg up cp.le) zp.le]
    have cZ:4*c+24≤c*z:=by nlinarith only [mul_le_mul_of_nonneg_left zz cp.le,cm,zz]
    have en:E≤n:=by
      apply (Real.log_le_log_iff epos np).mp
      change 2*c*z<Real.log n at large
      nlinarith only [ebase,mul_le_mul_of_nonneg_left lP cp.le,mul_le_mul_of_nonneg_right quarter logn,large,rent,cZ,logn]
    nlinarith only [upper,en,mul_le_mul_of_nonneg_left c1 np.le,nz]
  · intro small
    have paid:u*(Real.log n+2*z+20)≤1:=by nlinarith only [tail,mul_le_mul_of_nonneg_left small up]
    let F:=Q+Real.log Q+1
    have fp:0<F:=by dsimp only [F];linarith only [lq1,qq]
    have lP':Real.log P≤Real.log Y+2/Q:=by
      have diff:=Real.log_le_sub_one_of_pos (div_pos fp jp)
      rw [Real.log_div fp.ne' jp.ne'] at diff
      have eq:F/J-1=2/J:=by field_simp [jp.ne'];dsimp only [F,J];ring
      rw [eq] at diff
      dsimp only [P,Y];rw [Real.log_div lp.ne' (mul_pos cp jp).ne',Real.log_div lp.ne' (mul_pos cp fp).ne',
        Real.log_mul cp.ne' jp.ne',Real.log_mul cp.ne' fp.ne']
      linarith only [diff,div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) qp jq]
    have lower:c*(Real.log Y+1)-9*z-20*c/Q≤Real.log ((t:ℝ)+1):=(TournamentEstimate.count h).1
    have e:Real.log E≤c*(Real.log P+1)+6:=by linarith only [ebase,paid]
    have diff:c*(Real.log P+1)≤c*(Real.log Y+1)+2*(c/Q):=by
      have b:=mul_le_mul_of_nonneg_left lP' cp.le
      rw [mul_add,show c*(2/Q)=2*(c/Q) by ring] at b
      linarith only [b,show c*(Real.log P+1)=c*Real.log P+c by ring,show c*(Real.log Y+1)=c*Real.log Y+c by ring]
    have e0:Real.log E≤10*z+24*c/Q+Real.log ((t:ℝ)+1):=by
      rw [show 20*c/Q=20*(c/Q) by ring] at lower
      rw [show 24*c/Q=24*(c/Q) by ring]
      linarith only [lower,e,diff,zz,div_nonneg cp.le qp.le]
    have eb:E≤L^10*Real.exp (24*c/Q)*((t:ℝ)+1):=by
      apply (Real.log_le_log_iff epos (by positivity)).mp
      rw [Real.log_mul (by positivity : L^10*Real.exp (24*c/Q)≠0) (by positivity : (t:ℝ)+1≠0),Real.log_mul (pow_pos lp 10).ne' (Real.exp_pos _).ne',Real.log_pow,Real.log_exp]
      push_cast;exact e0
    constructor
    · linarith only [upper,eb,epos,nz]
    have yp:0<Y:=div_pos lp (mul_pos cp fp)
    let V:=Real.exp (2*c/Q)*(Real.exp 1*Y)^c
    have ev:E≤Real.exp 6*V:=by
      apply (Real.log_le_log_iff epos (by dsimp [V];positivity)).mp
      dsimp only [V]
      rw [Real.log_mul (Real.exp_pos 6).ne' (by positivity),Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_rpow (mul_pos (Real.exp_pos _) yp),Real.log_mul (Real.exp_pos _).ne' yp.ne',Real.log_exp,Real.log_exp,Real.log_exp]
      linarith only [e,diff,show 2*c/Q=2*(c/Q) by ring,show c*(1+Real.log Y)=c*(Real.log Y+1) by ring]
    have coeff:Real.exp 6≤2^9:=by
      rw [show Real.exp 6=(Real.exp 1)^6 by simp]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1≤(14:ℝ)/5 by linarith only [Real.exp_one_lt_d9]) 6).trans (by norm_num)
    have vp:0≤V:=by dsimp [V];positivity
    change U≤2^45*(1+n*c+V)
    nlinarith only [upper,ev,mul_le_mul_of_nonneg_right coeff vp,nz,vp]
end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs OracleTemplate

lemma compare {p:Params} {L:ℝ} (ell:L=Real.log (1/(2*(p.n:ℝ)*p.ε))) (ep:0<p.ε)
    (h:Inputs L ((p.R/p.γ)^2)) :
    let c:=(p.R/p.γ)^2
    let B:=max ⌊(p.n:ℝ)*c/2^143⌋₊ (horizon L c)
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^182*(L^10*Real.exp (24*c/Real.log (Real.log L)))*((B:ℝ)+1) := by
  intro c B
  let n:ℝ:=p.n
  let z:=Real.log L
  let t:=horizon L c
  let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
  have l1:1≤L:=by apply (Real.log_le_log_iff zero_lt_one h.positive).mp;rw [Real.log_one];exact h.logPos.le
  let F:=L^10*Real.exp (24*c/Real.log z)
  have cp:0<c:=by linarith only [h.margin]
  have qp:0<Real.log z:=by linarith only [h.deep]
  have exp1:1≤Real.exp (24*c/Real.log z):=Real.one_le_exp (by positivity)
  have l25:1≤F:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ l1) exp1
  have lower:⌊n*c/2^143⌋₊≤B:=le_max_left ..
  have a:n*c/2^143<(B:ℝ)+1:=(Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr lower) le_rfl)
  rw [div_lt_iff₀ (by norm_num)] at a
  have bp:0≤(B:ℝ):=Nat.cast_nonneg _
  have slack:=mul_le_mul_of_nonneg_right l25 (show 0≤(B:ℝ)+1 by linarith)
  obtain ⟨large,small⟩:=upper ell ep h
  by_cases test:Real.log n≤2*c*z
  · have i:t≤B:=le_max_right ..
    have v:=mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le (α:=ℝ).mpr i) (le_refl (1:ℝ))) (by positivity : 0≤F)
    have upper:=(small test).1
    change U≤2^37*(1+n*c+F*((t:ℝ)+1)) at upper
    change U≤2^182*F*((B:ℝ)+1)
    nlinarith only [upper,a,v,slack,bp,l25]
  · change U≤2^182*F*((B:ℝ)+1)
    nlinarith only [large (lt_of_not_ge test),a,slack,bp,l25]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate
