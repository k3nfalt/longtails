import LongTails.Proofs.SeparableLogisticDimer.Price
open Real
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section

def rent (c S:ℝ):ℝ:=1+max 0 (log (c/S))

def capacity (u c S:ℝ):ℝ:=min u (S/rent c S)

def rank (u c S:ℝ):ℕ:=⌊capacity u c S/128⌋₊

def clock (c S:ℝ)(k:ℕ):ℕ:=⌊c*S/(256*(k:ℝ))⌋₊

lemma choose {u c S:ℝ} (u0:1024≤u)(uc:u≤c)(S0:2048*(1+log (256*c))≤S):
    let R:=rent c S
    let A:=capacity u c S
    let k:=rank u c S
    let j:=clock c S k
    1≤R ∧ 1024≤A ∧ 128*(k:ℝ)≤A ∧ A≤256*(k:ℝ) ∧ 128*(k:ℝ)≤u ∧
      128*(k:ℝ)*R≤S ∧ (k:ℝ)*log (c/k)≤S/4 ∧ 256*(j:ℝ)*k≤c*S ∧ c*S≤512*(j:ℝ)*k:=by
  intro R A k j
  have cp:0<c:=by linarith
  have l256:0≤log (256*c):=log_nonneg (by linarith only [u0,uc])
  have sp:1≤S:=by linarith only [S0,l256]
  have sp':0<S:=zero_lt_one.trans_le sp
  have r1:1≤R:=by dsimp only [R,rent];linarith only [le_max_left 0 (log (c/S))]
  have rp:0<R:=zero_lt_one.trans_le r1
  have ru:R≤1+log (256*c):=by
    dsimp only [R,rent];apply add_le_add_right;apply max_le l256
    apply log_le_log (div_pos cp sp')
    exact (div_le_self cp.le sp).trans (by linarith only [cp])
  have slow:1024≤S/R:=(le_div_iff₀ rp).mpr (by linarith only [ru,S0,l256])
  have ab:1024≤A:=le_min u0 slow
  have up:128*(k:ℝ)≤A:=by
    have z:=Nat.floor_le (show 0≤A/128 by linarith only [ab]);change (k:ℝ)≤A/128 at z;linarith only [z]
  have low:A≤256*(k:ℝ):=by
    have z:=Nat.lt_floor_add_one (A/128);change A/128<(k:ℝ)+1 at z;linarith only [ab,z]
  have kr:1≤(k:ℝ):=by linarith only [ab,low]
  have kp:=zero_lt_one.trans_le kr
  have au:A≤u:=min_le_left ..
  have ar:A≤S/R:=min_le_right ..
  have limit:128*(k:ℝ)*R≤S:=(mul_le_mul_of_nonneg_right up rp.le).trans ((le_div_iff₀ rp).mp ar)
  have lnum:log 256≤8:=by rw [show (256:ℝ)=2^8 by norm_num,log_pow];norm_num only [Nat.cast_ofNat];linarith only [log_two_lt_d9]
  have cRent:log (c/S)≤R:=by dsimp only [R,rent];linarith only [le_max_right 0 (log (c/S))]
  have pay:(k:ℝ)*log (c/k)≤S/4:=by
    by_cases lowA:S/R≤u
    · have eqA:A=S/R:=min_eq_right lowA
      have side:c/k≤256*(c/S)*R:=by
        rw [div_le_iff₀ kp];apply (mul_le_mul_iff_right₀ sp').mp
        have z:=mul_le_mul_of_nonneg_left ((div_le_iff₀ rp).mp (eqA ▸ low : S/R≤256*(k:ℝ))) cp.le
        convert z using 1 <;> field_simp
      have z:=log_le_log (div_pos cp kp) side
      rw [log_mul (by positivity) rp.ne',log_mul (by norm_num) (div_pos cp sp').ne'] at z
      have q:log (c/k)≤10*R:=by linarith only [z,cRent,lnum,log_le_sub_one_of_pos rp,r1]
      nlinarith only [mul_le_mul_of_nonneg_left q kp.le,limit,mul_nonneg kp.le rp.le]
    · have eqA:A=u:=min_eq_left (le_of_not_ge lowA)
      have uPos:0<u:=by linarith only [u0]
      have one:u*R≤S:=(le_div_iff₀ rp).mp (eqA ▸ ar : u≤S/R)
      have ratio:log (c/u)=log (c/S)+log (S/u):=by rw [log_div cp.ne' uPos.ne',log_div cp.ne' sp'.ne',log_div sp'.ne' uPos.ne'];ring
      have cost:u*log (c/u)≤2*S:=by
        have l:log (S/u)≤S/u:=by linarith only [log_le_sub_one_of_pos (div_pos sp' uPos)]
        have z:=mul_le_mul_of_nonneg_left l uPos.le
        have eq:u*(S/u)=S:=by field_simp
        rw [ratio,mul_add];linarith only [mul_le_mul_of_nonneg_left cRent uPos.le,z,one,eq]
      have side:c/k≤256*(c/u):=by
        rw [div_le_iff₀ kp];apply (mul_le_mul_iff_right₀ uPos).mp
        have z:=mul_le_mul_of_nonneg_left (eqA ▸ low : u≤256*(k:ℝ)) cp.le
        convert z using 1 <;> field_simp
      have z:=log_le_log (div_pos cp kp) side
      rw [log_mul (by norm_num) (div_pos cp uPos).ne'] at z
      have cn:0≤log (c/u):=log_nonneg ((one_le_div uPos).mpr uc)
      have v:=mul_le_mul_of_nonneg_right (up.trans au) cn
      have uk:=mul_le_mul_of_nonneg_left r1 uPos.le
      nlinarith only [mul_le_mul_of_nonneg_left z kp.le,mul_le_mul_of_nonneg_left lnum kp.le,cost,v,up,au,uk,one]
  have jp:0≤c*S/(256*(k:ℝ)):=by positivity
  have flo:=Nat.floor_le jp
  have ceil:=Nat.lt_floor_add_one (c*S/(256*(k:ℝ)))
  change (j:ℝ)≤c*S/(256*(k:ℝ)) at flo
  change c*S/(256*(k:ℝ))<(j:ℝ)+1 at ceil
  have den:0<256*(k:ℝ):=by positivity
  have high:256*(j:ℝ)*k≤c*S:=by nlinarith only [(le_div_iff₀ den).mp flo]
  have big:512*(k:ℝ)≤c*S:=by
    have l:=up.trans au
    nlinarith only [S0,l256,l,uc,mul_le_mul_of_nonneg_left (show 4≤S by linarith only [S0,l256]) cp.le]
  have lower:c*S≤512*(j:ℝ)*k:=by nlinarith only [(div_lt_iff₀ den).mp ceil,big]
  exact ⟨r1,ab,up,low,up.trans au,limit,pay,high,lower⟩
end
end LongTails.Proofs.SeparableLogisticDimer
