import LongTails.Proofs.SeparableLogisticNestedPair.MatchedCalendar
import LongTails.Proofs.SeparableLogisticCorrectedTime

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting

open SeparableLogisticThreeSampleTime (epochs pairs tail noise depth rounds)
open SeparableLogisticMixedPivots (lower)
open SeparableLogisticShiftedShape (Scale)
open ExpandedClock (horizon)
noncomputable section

lemma tailFloor {δ : ℝ} (dp : 0<δ) (tiny : δ≤1/10^7) :
    1/(10:ℝ)^31 ≤ tail δ 16384 := by
  have d := (depth dp tiny (show (16384:ℝ)≤16384 by norm_num)).1
  have e : Real.exp 64 ≤ (10:ℝ)^31 := by
    have eq : Real.exp 64 = (Real.exp 1)^64 := by convert Real.exp_nat_mul 1 64 using 1;norm_num
    rw [eq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 64).trans (by norm_num)
  have l := one_div_le_one_div_of_le (Real.exp_pos _) e
  norm_num at d
  rw [Real.exp_neg] at d
  exact l.trans (by simpa only [one_div] using d)

def resolution (c v:ℝ):=10^150*c^2*v

lemma resource_scales {δ r N v c : ℝ} (S : Scale δ r (N/2)) (big : (10:ℝ)^100≤v)
    (phys:v≤c) (hn : 100000≤N) (nc : N≤v) (cn : v≤10^9*N) (pitch : 10^6≤v*δ) :
    Scales δ r N c (noise δ 16384) (resolution c v) (pairs δ 16384) (epochs δ) := by
  have cp : 0<v := by linarith only [big]
  have d:=depth S.pos S.tiny (show (16384:ℝ)≤16384 by norm_num)
  let ρ:=tail δ 16384
  have rp : 0<ρ := (Real.exp_pos _).trans_le d.1
  have ru : ρ≤1/2^22 := d.2.1
  have tl : 1/10^31≤ρ := tailFloor S.pos S.tiny
  let τ:=noise δ 16384
  let m:=lower δ (pairs δ 16384)
  have mEq : m=ρ*δ/3 := rfl
  have tEq : τ=ρ*δ/2^20 := rfl
  have pd : (1:ℝ)≤v*δ := by linarith only [pitch]
  have bottom : 1/(10:ℝ)^31≤ρ*(v*δ) :=
    le_trans tl (le_mul_of_one_le_right rp.le pd)
  have tm : 1/(10:ℝ)^38≤τ*v := by rw [tEq];nlinarith only [bottom]
  have mm : 1/(10:ℝ)^33≤m*v := by rw [mEq];nlinarith only [bottom]
  have nlarge : 10^90≤N := by linarith only [cn,big]
  have bound := mul_le_mul tm nlarge (by norm_num : (0:ℝ)≤10^90) (mul_nonneg (by rw [tEq];positivity [S.pos]) cp.le)
  have c2 : v≤v^2 := by nlinarith only [mul_le_mul_of_nonneg_right (show 1≤v by linarith only [big]) cp.le]
  have cube : 32768*v ≤ v^2/(10:ℝ)^33 := by nlinarith only [mul_le_mul_of_nonneg_right big cp.le]
  have mcube := mul_le_mul_of_nonneg_right mm (sq_nonneg v)
  have m0:0≤m:=by rw [mEq];positivity [S.pos]
  have tau0:0≤τ:=by rw [tEq];positivity [S.pos]
  have cpos:0<c:=cp.trans_le phys
  have v1:1≤v:=by linarith only [big]
  have c1:1≤c:=v1.trans phys
  refine ⟨S,?_,by linarith only [hn],by linarith only [big,phys],by linarith only [pitch,mul_le_mul_of_nonneg_right phys S.pos.le],?_,?_,?_,?_,?_,?_⟩
  · refine ⟨by change 0<ρ*δ/2^20;positivity [S.pos],?_,ru,?_,(rounds S.pos S.tiny).2⟩
    · change ρ*δ/2^20≤δ/2^20
      gcongr
      exact mul_le_of_le_one_left S.pos.le (by linarith only [ru])
    · change 100*(ρ*δ/2^20)≤ρ*δ
      nlinarith only [mul_nonneg rp.le S.pos.le]
  · change 32768*N≤c^3*m
    exact (by nlinarith only [nc,cube,mcube] : 32768*N≤v^3*m).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ cp.le phys 3) m0)
  · dsimp only [resolution]
    nlinarith only [mul_le_mul_of_nonneg_left v1 (sq_nonneg c),sq_nonneg c]
  · change 10^110*c^2≤10^150*c^2*v*m
    nlinarith only [mul_le_mul_of_nonneg_left mm (sq_nonneg c),sq_nonneg c]
  · change 16*(1/(10^150*c^2*v))≤τ
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have b:=mul_le_mul tm (one_le_pow₀ (n:=2) c1) zero_le_one (mul_nonneg tau0 cp.le)
    nlinarith only [b]
  · change 80*(BurnScale.factor N:ℝ)≤τ*c*N
    have bn:=BurnScale.bounds (by linarith only [hn] : 100≤N)
    have high:(1:ℝ)≤N/10^50:=by linarith only [nlarge]
    have mN:=bn.2.2.1.trans (max_le high le_rfl)
    have a:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left phys tau0) (by linarith only [hn] : 0≤N)
    have b:=mul_le_mul_of_nonneg_right tm (by linarith only [hn] : 0≤N)
    nlinarith only [a,b,mN,show 0≤N by linarith only [hn]]
  · linarith only [d.2.2]

lemma actualHorizon {δ c v N : ℝ} (vbig : (10:ℝ)^100≤v) (phys:v≤c) (dp : 0<δ) (tiny : δ≤1/10^7)
    (hn : 100000≤N) (eq : δ*(107*N+1)=1) (pitch : 10^6≤v*δ ∧ v*δ≤10^7)
    (b : ℕ) (bu : (b:ℝ)≤24*N+10) :
    let A:=horizon b (epochs δ) (pairs δ 16384) (sweepLength c)
    c*v^2/10^22 < (A:ℝ) ∧ (A:ℝ)≤c^4 := by
  intro A
  let K := epochs δ
  let P := pairs δ 16384
  let J := sweepLength c
  have big:(10:ℝ)^100≤c:=vbig.trans phys
  have vp:0<v:=by linarith only [vbig]
  have cp : 0<c := by linarith only [big]
  have jp : 9*c/5≤(J:ℝ) := Nat.le_ceil _
  have ju : (J:ℝ)≤9*c/5+1 := (Nat.ceil_lt_add_one (by positivity : 0≤9*c/5)).le
  have lo := (rounds dp tiny).1
  have lp := (depth dp tiny (show (16384:ℝ)≤16384 by norm_num)).2.2
  change (1:ℝ)/2^21≤K*δ at lo
  change (16384:ℝ)≤P*(1024*δ) at lp
  have p0 : (16:ℝ)≤P*δ := by linarith only [lp]
  have joint := mul_le_mul lo p0 (by norm_num : (0:ℝ)≤16) (mul_nonneg (Nat.cast_nonneg _) dp.le)
  have d2 := pow_le_pow_left₀ (mul_nonneg vp.le dp.le) pitch.2 2
  have positive : (0:ℝ)≤K*P := by positivity
  have mult := mul_le_mul_of_nonneg_left d2 positive
  have dcap : v^2≤10^20*((K:ℝ)*P) := by
    have lower := mul_le_mul_of_nonneg_right joint (sq_nonneg v)
    nlinarith only [lower,mult]
  have count := SeparableLogisticCorrectedTime.count dp tiny (show (16384:ℝ)≤16384 by norm_num) hn eq
    (show 4≤c*δ by linarith only [pitch.1,mul_le_mul_of_nonneg_right phys dp.le]) bu
  let A0:=SeparableLogisticPivotClock.length b K P
  change (A0:ℝ)≤2*c^2*16384 at count
  have factor : (ExpandedClock.stride J:ℝ)≤5*c := by
    dsimp only [ExpandedClock.stride];push_cast;linarith only [ju,big]
  have cost : A≤A0*ExpandedClock.stride J := by
    dsimp only [A,A0,horizon,ExpandedClock.pairs,SeparableLogisticPivotClock.length,SeparableLogisticPivotClock.width,K,P,J]
    let D:=ExpandedClock.stride (sweepLength c)
    have h : (1:ℕ)≤D := by dsimp [D,ExpandedClock.stride];omega
    have h1 := Nat.mul_le_mul_left (b+1) h
    have h2 := Nat.mul_le_mul_left (epochs δ*3) h
    change b+1+epochs δ*(2*(pairs δ 16384*D)+3) ≤ (b+1+epochs δ*(2*pairs δ 16384+3))*D
    nlinarith only [h1,h2]
  have mincost : K*P*J ≤ A := by
    change K*P*J ≤ b+1+K*(2*(P*(2*J+1))+3)
    nlinarith only [Nat.zero_le (K*P*J),Nat.zero_le (K*P),Nat.zero_le b,Nat.zero_le K]
  have capR : (A:ℝ) ≤ A0*(ExpandedClock.stride J:ℝ) := by exact_mod_cast cost
  have loR : (K:ℝ)*P*J≤A := by exact_mod_cast mincost
  have fin:=mul_le_mul count factor (Nat.cast_nonneg _) (by positivity : 0≤2*c^2*16384)
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right dcap cp.le,mul_le_mul_of_nonneg_left jp positive,loR,mul_pos cp (sq_pos_of_pos vp)]
  · nlinarith only [capR,fin,mul_le_mul_of_nonneg_right big (pow_nonneg cp.le 3)]

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
