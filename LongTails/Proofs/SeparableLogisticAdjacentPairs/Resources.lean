import LongTails.Proofs.SeparableLogisticPairedClock.PowerCount

open Real
namespace LongTails.Proofs.SeparableLogisticAdjacentPairs.Tariff
noncomputable section
def reserve (n d:ℕ)(c:ℝ):ℝ:=(1-8/(n:ℝ))^(d*n)*(1/(4*(n:ℝ)))^d/(128*c)

lemma box (n d:ℕ): n^d ≤ (d*n+d).choose d :=by
  have h:=LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison.box
    (b := d*n) (d := d) (X := (n:ℝ)) (Nat.cast_nonneg _) (by push_cast;rw [mul_comm])
  exact_mod_cast h

lemma core {n:ℕ}(hn:64≤n):
    0<1-8/(n:ℝ) ∧ -(n:ℝ)*log (1-8/(n:ℝ))≤16 := by
  have nr:64≤(n:ℝ):=by exact_mod_cast hn
  have np:0<(n:ℝ):=by linarith
  have a:8/(n:ℝ)≤1/2:=(div_le_iff₀ np).mpr (by linarith)
  have ap:0≤8/(n:ℝ):=by positivity
  have q:0<1-8/(n:ℝ):=by linarith
  have inv:(1-8/(n:ℝ))⁻¹-1≤2*(8/n):=by
    rw[sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ q]
    nlinarith only [mul_nonneg ap (sub_nonneg.mpr a)]
  have price:-log (1-8/(n:ℝ))≤2*(8/n):=by linarith only [one_sub_inv_le_log_of_pos q,inv]
  have h:=mul_le_mul_of_nonneg_right price np.le
  have r:8/(n:ℝ)*n=8:=div_mul_cancel₀ _ np.ne'
  refine ⟨q, ?_⟩
  nlinarith only [h,r]

def fee (n b d:ℕ)(c:ℝ):ℝ:=(2*log b+64)*d+32*log (2*(n:ℝ)*c)

lemma generalPaid {n b d:ℕ}{c E:ℝ}(np:0<n)(hb:64≤b)(dn:d≤n)(bc:(b:ℝ)≤c)
    (ep:0<E)(prec:fee n b d c≤log (1/E)):
    let δ:=reserve b d c
    0<δ ∧ δ≤1 ∧ E≤1/8192 ∧
      (b:ℝ)^d≤δ/(32768*E*log (64*(n:ℝ)*c^2/δ)) :=by
  intro δ
  have br:64≤(b:ℝ):=by exact_mod_cast hb
  have b0:0<(b:ℝ):=by linarith
  have n1:1≤(n:ℝ):=by exact_mod_cast np
  have n0:0<(n:ℝ):=by linarith
  have d0:0≤(d:ℝ):=by positivity
  have cp:0<c:=b0.trans_le bc
  have c1:1≤c:=by linarith
  let X:=2*(n:ℝ)*c
  have cX:c≤X:=by dsimp only [X];nlinarith only [mul_le_mul_of_nonneg_right n1 cp.le,cp.le]
  have nX:(n:ℝ)≤X:=by dsimp only [X];nlinarith only [mul_le_mul_of_nonneg_left c1 n0.le,n0.le]
  have big:64≤X:=br.trans (bc.trans cX)
  have xp:0<X:=by positivity
  have dX:(d:ℝ)≤X:=(by exact_mod_cast dn :(d:ℝ)≤n).trans nX
  have S:1≤log X:=(le_log_iff_exp_le xp).mpr (exp_one_lt_three.le.trans (by linarith only [big]))
  have Xlog:log X≤X:=by linarith only [log_le_sub_one_of_pos xp]
  have bn:0≤log (b:ℝ):=log_nonneg (by linarith)
  have bx:=log_le_log b0 (bc.trans cX)
  have nx:=log_le_log n0 nX
  have cx:=log_le_log cp cX
  have q:0<1-8/(b:ℝ):=(core hb).1
  have q1:1-8/(b:ℝ)≤1:=by linarith only [div_pos (by norm_num:(0:ℝ)<8) b0]
  have w:0<1/(4*(b:ℝ)):=by positivity
  have w1:1/(4*(b:ℝ))≤1:=(div_le_one (by positivity)).mpr (by linarith)
  have dp:0<δ:=by dsimp only [δ,reserve];positivity
  have du:δ≤1:=by
    dsimp only [δ,reserve];apply (div_le_one (by positivity)).mpr
    have h:=mul_le_mul (pow_le_one₀ q.le q1 (n:=d*b)) (pow_le_one₀ w.le w1 (n:=d)) (pow_nonneg w.le _) zero_le_one
    linarith only [h,c1]
  have lg (j:ℕ) : log ((2:ℝ)^j)≤j:=by rw[log_pow];nlinarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)) (Nat.cast_nonneg j)]
  have l128:log 128≤7:=by convert lg 7 using 1;norm_num
  have l64:log 64≤6:=by convert lg 6 using 1;norm_num
  have l32768:log 32768≤15:=by convert lg 15 using 1;norm_num
  have l8192:log 8192≤13:=by convert lg 13 using 1;norm_num
  have l4:log 4≤2:=by convert lg 2 using 1;norm_num
  have save:-log δ≤(18+log b)*d+7+log X:=by
    dsimp only [δ,reserve];rw[log_div (mul_pos (pow_pos q _) (pow_pos w _)).ne' (mul_pos (by norm_num) cp).ne',
      log_mul (pow_pos q _).ne' (pow_pos w _).ne',log_pow,log_pow,one_div,log_inv,
      log_mul (by norm_num) b0.ne',log_mul (by norm_num) cp.ne']
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (core hb).2 d0,
      mul_le_mul_of_nonneg_right l4 d0,cx,l128]
  let L:=log (64*(n:ℝ)*c^2/δ)
  have lp:0<L:=by
    apply log_pos;apply (lt_div_iff₀ dp).mpr
    nlinarith only [du,mul_le_mul_of_nonneg_left (show (1:ℝ)≤c^2 by nlinarith only [c1]) (by positivity:0≤64*(n:ℝ)),n1]
  have lu:L≤X^3:=by
    dsimp only [L];rw[log_div (by positivity) dp.ne',log_mul (by positivity) (sq_pos_of_pos cp).ne',log_mul (by norm_num) n0.ne',log_pow];push_cast
    have bounds : (18+log b)*(d:ℝ) ≤ (18+X)*X := mul_le_mul (by linarith only [bx,Xlog]) dX d0 (by positivity)
    nlinarith only [cx,nx,l64,save,bounds,Xlog,big,mul_nonneg (sq_nonneg X) (show 0≤X-64 by linarith only [big]),sq_nonneg (X-32)]
  have hL:log L≤3*log X:=by simpa using log_le_log lp lu
  have eq:log (1/E)= -log E:=by rw[one_div,log_inv]
  change (2*log b+64)*d+32*log X≤log (1/E) at prec
  have e8:E≤1/8192:=by
    apply (log_le_log_iff ep (by positivity)).mp;rw[one_div,log_inv]
    nlinarith only [prec,eq,l8192,S,mul_nonneg (show 0≤2*log (b:ℝ)+64 by linarith only [bn]) d0]
  refine ⟨dp,du,e8,?_⟩
  change _≤δ/(32768*E*L)
  apply (le_div_iff₀ (by positivity)).mpr
  apply (log_le_log_iff (by positivity) dp).mp
  rw[log_mul (pow_pos b0 _).ne' (by positivity),log_pow,log_mul (by positivity) lp.ne',log_mul (by norm_num) ep.ne']
  nlinarith only [prec,eq,hL,l32768,save,S,d0]
def credit (n b:ℕ)(c E:ℝ):ℝ:=(log (1/E)-32*log (2*(n:ℝ)*c))/(2*log b+64)
def rankAt (r n b:ℕ)(c E:ℝ):ℕ:=min r ⌊credit n b c E⌋₊
lemma affordable {r n b:ℕ}{c E:ℝ}(hb:1≤b)(openRank:0<rankAt r n b c E):
    fee n b (rankAt r n b c E) c≤log (1/E):=by
  let k:=rankAt r n b c E
  have f:k≤⌊credit n b c E⌋₊:=min_le_right ..
  have low:0≤credit n b c E:=zero_le_one.trans (Nat.floor_pos.mp (openRank.trans_le f))
  have v:(k:ℝ)≤credit n b c E:=(by exact_mod_cast f:(k:ℝ)≤(⌊credit n b c E⌋₊:ℝ)).trans (Nat.floor_le low)
  have ln:0≤log (b:ℝ):=log_nonneg (by exact_mod_cast hb)
  have t:=(le_div_iff₀ (show 0<2*log (b:ℝ)+64 by linarith only [ln])).mp v
  change (2*log (b:ℝ)+64)*k+32*log (2*(n:ℝ)*c)≤_
  linarith only [t,mul_comm (k:ℝ) (2*log (b:ℝ)+64)]

lemma saturated {r n b:ℕ}{c E:ℝ}(hb:1≤b)(fund:fee n b r c≤log (1/E)):
    rankAt r n b c E=r:=by
  apply min_eq_left
  apply Nat.le_floor
  have ln:0≤log (b:ℝ):=log_nonneg (by exact_mod_cast hb)
  apply (le_div_iff₀ (show 0<2*log (b:ℝ)+64 by linarith only [ln])).mpr
  dsimp only [fee] at fund
  linarith only [fund,mul_comm (r:ℝ) (2*log (b:ℝ)+64)]

lemma revenue {r n b:ℕ}{c E:ℝ}(hb:1<b)(x:1≤2*(n:ℝ)*c)(high:0≤log (1/E)) :
    let H:=log (1/E)
    let l:=log (b:ℝ)
    min (r*l) (H/2-16*H/l-16*log (2*(n:ℝ)*c)-l) ≤ (rankAt r n b c E:ℝ)*l:=by
  intro H l
  have lp:0<l:=log_pos (by exact_mod_cast hb)
  have L:0≤log (2*(n:ℝ)*c):=log_nonneg x
  have hp:0≤H:=high
  have den:0<2*l+64:=by linarith only [lp]
  let Q:=credit n b c E
  have q:Q*(2*l+64)=H-32*log (2*(n:ℝ)*c):=div_mul_cancel₀ _ den.ne'
  have floor:Q≤(⌊Q⌋₊:ℝ)+1:=(Nat.lt_floor_add_one Q).le
  have k0:0≤16*H/l:=div_nonneg (by positivity) lp.le
  have inv:=div_mul_cancel₀ (16*H) lp.ne'
  have cash: H/2-16*H/l-16*log (2*(n:ℝ)*c)≤Q*l:=by
    apply (le_of_mul_le_mul_right (a:=2*l+64) · den)
    nlinarith only [congrArg (· * l) q,inv,k0,L]
  change _ ≤ ((min r ⌊Q⌋₊:ℕ):ℝ)*l
  rcases le_total r ⌊Q⌋₊ with h|h
  · rw[min_eq_left h];exact min_le_left ..
  · rw[min_eq_right h]
    exact (min_le_right ..).trans (by linarith only [cash,mul_le_mul_of_nonneg_right floor lp.le])
end
end LongTails.Proofs.SeparableLogisticAdjacentPairs.Tariff
