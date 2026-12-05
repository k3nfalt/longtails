import LongTails.Proofs.SeparableLogisticIsotonic.CalendarShape
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarPayment
noncomputable section

lemma power {K:ℝ} {i j:ℕ} (k:64≤K) (h:i≤j):K^i≤K^j:=pow_le_pow_right₀ (by linarith only [k]) h

lemma bounds {K V w r S T a d:ℝ} (k:64≤K) (v1:1≤V) (vw:V≤w)
    (r1:1≤r) (rk:r≤K) (s1:w≤S) (t1:w≤T) (su:S≤K*w) (tu:T≤K*w)
    (an:0≤a) (au:a≤K) (slack:T^2≤K*d):
    let L:=64*r*S
    let G:=1/K^6
    let P:=G*a+L*T
    w^2≤P ∧ P≤K^10*w^2 ∧ P^2≤K^10*(L^2*d-G*S) ∧
    2*(L*(K*w))≤K^10*w^2 ∧ 2*(S+L*(K*(w/V)))≤K^10*(w^2/V) :=by
  intro L G P
  have kp:0<K:=by linarith only [k]
  have w1:=v1.trans vw
  have wp:=zero_lt_one.trans_le w1
  have vp:=zero_lt_one.trans_le v1
  have sp:=wp.trans_le s1
  have tp:=wp.trans_le t1
  have rp:=zero_lt_one.trans_le r1
  have lp:0<L:=by dsimp [L];positivity
  have gp:0<G:=by dsimp [G];positivity
  have left:S≤L:=by dsimp [L];nlinarith only [mul_le_mul_of_nonneg_right r1 sp.le,sp]
  have high:L≤K^3*w:=by
    dsimp only [L]
    calc
      _ ≤ K*K*(K*w):=mul_le_mul (mul_le_mul k rk rp.le kp.le) su sp.le (mul_nonneg kp.le kp.le)
      _ = _:=by ring
  have wt:w^2≤L*T:=by simpa only [pow_two] using mul_le_mul (s1.trans left) t1 wp.le lp.le
  have wt1:1≤L*T:=(one_le_pow₀ w1).trans wt
  have wg: G*a≤1:=by
    calc
      _ ≤ (1/K)*K:=mul_le_mul (one_div_le_one_div_of_le kp (by simpa only [pow_one] using power (i:=1) k (by decide:1≤6))) au an (one_div_pos.mpr kp).le
      _ = 1:=one_div_mul_cancel kp.ne'
  have g1:G≤1:=by dsimp [G];exact one_div_le_one_div_of_le one_pos (one_le_pow₀ (show 1≤K by linarith only [k])) |>.trans (by norm_num)
  have cover:P≤2*(L*T):=by dsimp only [P];linarith only [wg,wt1]
  have LTB:L*(K*w)≤K^4*w^2:=by
    have m:=mul_le_mul_of_nonneg_right high (mul_nonneg kp.le wp.le)
    nlinarith only [m]
  have square:4*K^4≤K^10:=by
    have step:=power (i:=5) (j:=10) k (by decide)
    nlinarith only [step,mul_le_mul_of_nonneg_right (show 4≤K by linarith only [k]) (pow_nonneg kp.le 4)]
  have top2:2*(L*(K*w))≤K^10*w^2:=by nlinarith only [mul_le_mul_of_nonneg_right square (sq_nonneg w),LTB,mul_nonneg lp.le (mul_nonneg kp.le wp.le)]
  have sd:0≤d:=by by_contra! nd;nlinarith only [mul_neg_of_pos_of_neg kp nd,slack,sq_nonneg T]
  have Gsmall:G*K≤1:=by
    calc
      _ ≤ (1/K)*K:=mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le kp (by simpa only [pow_one] using power (i:=1) k (by decide:1≤6))) kp.le
      _ = 1:=one_div_mul_cancel kp.ne'
  have Tbig:2*S≤(L*T)^2:=by
    have l2:2*S≤L:=by dsimp only [L];nlinarith only [mul_le_mul_of_nonneg_right r1 sp.le,sp]
    have t2:L≤L*T:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left (w1.trans t1) lp.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr wt1) (mul_nonneg lp.le tp.le),l2,t2]
  have gfee:2*K*(G*S)≤(L*T)^2:=by
    nlinarith only [Tbig,mul_le_mul_of_nonneg_right Gsmall sp.le]
  have paid:(L*T)^2≤K*(L^2*d):=by nlinarith only [mul_le_mul_of_nonneg_left slack (sq_nonneg L)]
  have allowed:8*K≤K^10:=by
    have step:=power (i:=2) (j:=10) k (by decide)
    nlinarith only [step,mul_le_mul_of_nonneg_right (show 8≤K by linarith only [k]) kp.le]
  have leftp:0≤P:=by dsimp only [P];positivity
  have residual:0≤L^2*d-G*S:=by
    by_contra! neg
    nlinarith only [gfee,paid,mul_neg_of_pos_of_neg kp neg,sq_nonneg (L*T)]
  refine ⟨by dsimp only [P];linarith only [wt,mul_nonneg gp.le an],?_,?_,top2,?_⟩
  · nlinarith only [cover,mul_le_mul_of_nonneg_left tu lp.le,top2]
  · nlinarith only [pow_le_pow_left₀ leftp cover 2,gfee,paid,mul_le_mul_of_nonneg_right allowed residual]
  ·
    have e:2*(S+L*(K*(w/V)))*V=2*(S*V+L*(K*w)):=by field_simp
    rw [show K^10*(w^2/V)=(K^10*w^2)/V by ring,le_div_iff₀ vp,e]
    have sw:S*V≤K^4*w^2:=by
      have m:=mul_le_mul su vw vp.le (mul_nonneg kp.le wp.le)
      nlinarith only [m,mul_le_mul_of_nonneg_right (by simpa only [pow_one] using power k (by decide:1≤4)) (sq_nonneg w)]
    nlinarith only [sw,LTB,mul_le_mul_of_nonneg_right square (sq_nonneg w)]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarPayment
