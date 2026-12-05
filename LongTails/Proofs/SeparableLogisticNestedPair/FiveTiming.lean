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

lemma resource_scales {δ r N c : ℝ} (S : Scale δ r (N/2)) (big : (10:ℝ)^100≤c)
    (hn : 100000≤N) (nc : N≤c) (cn : c≤10^9*N) (pitch : 10^6≤c*δ) :
    Scales δ r N c (noise δ 16384) (pairs δ 16384) (epochs δ) := by
  have cp : 0<c := by linarith only [big]
  have d:=depth S.pos S.tiny (show (16384:ℝ)≤16384 by norm_num)
  let ρ:=tail δ 16384
  have rp : 0<ρ := (Real.exp_pos _).trans_le d.1
  have ru : ρ≤1/2^22 := d.2.1
  have tl : 1/10^31≤ρ := tailFloor S.pos S.tiny
  let τ:=noise δ 16384
  let m:=lower δ (pairs δ 16384)
  have mEq : m=ρ*δ/3 := rfl
  have tEq : τ=ρ*δ/2^20 := rfl
  have pd : (1:ℝ)≤c*δ := by linarith only [pitch]
  have bottom : 1/(10:ℝ)^31≤ρ*(c*δ) :=
    le_trans tl (le_mul_of_one_le_right rp.le pd)
  have tm : 1/(10:ℝ)^38≤τ*c := by rw [tEq];nlinarith only [bottom]
  have mm : 1/(10:ℝ)^33≤m*c := by rw [mEq];nlinarith only [bottom]
  have nlarge : 10^90≤N := by linarith only [cn,big]
  have bound := mul_le_mul tm nlarge (by norm_num : (0:ℝ)≤10^90) (mul_nonneg (by rw [tEq];positivity [S.pos]) cp.le)
  have c2 : c≤c^2 := by nlinarith only [mul_le_mul_of_nonneg_right (show 1≤c by linarith only [big]) cp.le]
  have cube : 32768*c ≤ c^2/(10:ℝ)^33 := by nlinarith only [mul_le_mul_of_nonneg_right big cp.le]
  have mcube := mul_le_mul_of_nonneg_right mm (sq_nonneg c)
  have ts := mul_le_mul_of_nonneg_right tm (pow_nonneg cp.le 6)
  have c6 : c≤c^6 := by simpa using pow_le_pow_right₀ (by linarith only [big] : 1≤c) (show 1≤6 by decide)
  refine ⟨S,?_,by linarith only [hn],by linarith only [big],by linarith only [pitch],?_,?_,?_⟩
  · refine ⟨by change 0<ρ*δ/2^20;positivity [S.pos],?_,ru,?_,(rounds S.pos S.tiny).2⟩
    · change ρ*δ/2^20≤δ/2^20
      gcongr
      exact mul_le_of_le_one_left S.pos.le (by linarith only [ru])
    · change 100*(ρ*δ/2^20)≤ρ*δ
      nlinarith only [mul_nonneg rp.le S.pos.le]
  · change 32768*N≤c^3*m
    nlinarith only [nc,cube,mcube]
  · change 16*(1/c^7)≤τ
    rw [mul_one_div,div_le_iff₀ (pow_pos cp _)]
    nlinarith only [ts,c6,big]
  · change 80≤τ*c*N
    linarith only [bound]

lemma actualHorizon {δ c N : ℝ} (big : (10:ℝ)^100≤c) (dp : 0<δ) (tiny : δ≤1/10^7)
    (hn : 100000≤N) (eq : δ*(107*N+1)=1) (pitch : 10^6≤c*δ ∧ c*δ≤10^7)
    (b : ℕ) (bu : (b:ℝ)≤24*N+10) :
    let A:=horizon b (epochs δ) (pairs δ 16384) (sweepLength c)
    c^3/10^22 < (A:ℝ) ∧ (A:ℝ)≤c^4 := by
  intro A
  let K := epochs δ
  let P := pairs δ 16384
  let J := sweepLength c
  have cp : 0<c := by linarith only [big]
  have jp : 9*c/5≤(J:ℝ) := Nat.le_ceil _
  have ju : (J:ℝ)≤9*c/5+1 := (Nat.ceil_lt_add_one (by positivity : 0≤9*c/5)).le
  have lo := (rounds dp tiny).1
  have lp := (depth dp tiny (show (16384:ℝ)≤16384 by norm_num)).2.2
  change (1:ℝ)/2^21≤K*δ at lo
  change (16384:ℝ)≤P*(1024*δ) at lp
  have p0 : (16:ℝ)≤P*δ := by linarith only [lp]
  have joint := mul_le_mul lo p0 (by norm_num : (0:ℝ)≤16) (mul_nonneg (Nat.cast_nonneg _) dp.le)
  have d2 := pow_le_pow_left₀ (mul_nonneg cp.le dp.le) pitch.2 2
  have positive : (0:ℝ)≤K*P := by positivity
  have mult := mul_le_mul_of_nonneg_left d2 positive
  have dcap : c^2≤10^20*((K:ℝ)*P) := by
    have lower := mul_le_mul_of_nonneg_right joint (sq_nonneg c)
    nlinarith only [lower,mult]
  have count := SeparableLogisticCorrectedTime.count dp tiny (show (16384:ℝ)≤16384 by norm_num) hn eq
    (show 4≤c*δ by linarith only [pitch.1]) bu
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
  · nlinarith only [mul_le_mul_of_nonneg_right dcap cp.le,mul_le_mul_of_nonneg_left jp positive,loR,pow_pos cp 3]
  · nlinarith only [capR,fin,mul_le_mul_of_nonneg_right big (pow_nonneg cp.le 3)]

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
