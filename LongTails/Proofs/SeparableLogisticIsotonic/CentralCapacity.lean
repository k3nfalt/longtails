import LongTails.Proofs.SeparableLogisticIsotonic.CentralDesign

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralCapacity

open CentralDesign CentralUnits

private lemma thermometer {z t h n A C:ℝ} (large:100000000≤z) (big:z^2000000≤t)
    (id:t=Real.exp (z/100)) (np:0<n) (hp:0<h) (ap:0≤A) (cp:0<C) (price:C≤2*z^2)
    (nh:n≤h) (ah:A≤h) (top:h≤t^202) :
    let P:=(2+h+n+A+C)^4
    let κ:=20*Real.log P+2
    let L:=16384*(1+C+max 16 C+(levels z:ℝ)+κ)^2
    2≤P ∧ 0≤κ ∧ κ≤175*z ∧ 0≤L ∧ L≤z^5 ∧ L≤589824*z^4 := by
  intro P κ L
  have z1:1≤z:=by linarith only [large]
  have jt:z≤t:=by simpa only [pow_one] using le_monomial z1 big (show 1≤2000000 by decide)
  have t1:=z1.trans jt
  have tp:=zero_lt_one.trans_le t1
  have c3:C≤z^3:=price.trans (by nlinarith only [mul_nonneg (show 0≤z-2 by linarith) (sq_nonneg z)])
  have ct:=c3.trans (le_monomial z1 big (by decide))
  have t202: t≤t^202:=by simpa only [pow_one] using pow_le_pow_right₀ t1 (show 1≤202 by decide)
  have base:2≤2+h+n+A+C:=by linarith
  have P2:2≤P:=by
    have x:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) base 4
    change 2≤(2+h+n+A+C)^4;linarith only [x]
  have mt:2+h+n+A+C≤t^203:=by
    rw [pow_succ t 202];nlinarith only [nh,ah,top,ct,t202,jt,large,
      mul_le_mul_of_nonneg_left (show 5≤t by linarith only [jt,large]) (pow_nonneg tp.le 202)]
  have pst:P≤Real.exp (812*z/100):=by
    calc
      _ ≤ (t^203)^4:=pow_le_pow_left₀ (by positivity) mt 4
      _ = t^812:=(pow_mul ..).symm
      _ = _:=by rw [id,exp_pow];norm_num
  have lp:=Real.log_le_log (zero_lt_two.trans_le P2) pst
  rw [Real.log_exp] at lp
  have pos:0≤κ:=by dsimp only [κ];linarith only [Real.log_nonneg (show 1≤P by linarith)]
  have ub:κ≤175*z:=by dsimp only [κ];linarith only [lp,large]
  refine ⟨P2,pos,ub,by dsimp [L];positivity,?_⟩
  have mx:max 16 C≤2*z^2:=max_le (by nlinarith only [large,sq_nonneg (z-1)]) price
  have bound:1+C+max 16 C+(levels z:ℝ)+κ≤6*z^2:=by
    nlinarith only [mx,price,(levels_bounds z1).2,ub,large,
      mul_nonneg (show 0≤z-200 by linarith only [large]) (zero_le_one.trans z1)]
  have sq:=pow_le_pow_left₀ (by positivity : 0≤1+C+max 16 C+(levels z:ℝ)+κ) bound 2
  constructor
  · dsimp only [L];nlinarith only [sq,mul_nonneg (show 0≤z-589824 by linarith only [large]) (show 0≤z^4 by positivity)]
  · dsimp only [L];nlinarith only [sq]
lemma temperature {z y n h A C : ℝ} (large : 10000000000 ≤ z)
    (yz : z^2 ≤ y) (price : C ≤ 2*y) (np : 0<n) (hp : 0<h) (ap : 0≤A) (cp : 0<C)
    (nh : n≤h) (ah : A≤h) (top : h≤(Real.exp (z/100))^202) :
    let P := (2+h+n+A+C)^4
    let κ := 20*Real.log P+2
    let L := 16384*(1+C+max 16 C+(levels z:ℝ)+κ)^2
    0≤κ ∧ κ≤175*Real.sqrt y ∧ 0≤L ∧ L≤589824*y^2 := by
  intro P κ L
  let u := Real.sqrt y
  have zp : 0≤z := by linarith only [large]
  have yn := (sq_nonneg z).trans yz
  have up : 0≤u := Real.sqrt_nonneg _
  have us : u^2=y := Real.sq_sqrt yn
  have zu : z≤u := (sq_le_sq₀ zp up).mp (yz.trans_eq us.symm)
  have eu : Real.exp (z/100)≤Real.exp (u/100) := Real.exp_le_exp.mpr (by linarith only [zu])
  have enough := explicit_threshold (large.trans zu)
  have pc : C≤2*u^2 := by rwa [us]
  have cap := thermometer (z:=u) (by linarith only [large,zu]) enough rfl np hp ap cp pc nh ah
    (top.trans (pow_le_pow_left₀ (Real.exp_pos _).le eu 202))
  obtain ⟨_,kp,lim,_,_,edge⟩ := cap
  have jj : (levels z:ℝ)≤levels u := Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left zu (by norm_num : (0:ℝ)≤4)))
  change 0≤κ at kp
  have left : 0≤1+C+max 16 C+(levels z:ℝ)+κ := by positivity
  refine ⟨kp,lim,by dsimp only [L];positivity,?_⟩
  calc
    L ≤ 16384*(1+C+max 16 C+(levels u:ℝ)+κ)^2 := by dsimp only [L];gcongr
    _ ≤ 589824*u^4 := edge
    _ = 589824*y^2 := by rw [show u^4=(u^2)^2 by ring, us]

lemma amplitude {z t q S h : ℝ} (z1 : 1≤z) (big : z^2000000≤t) (low : t^120≤h)
    (high : h≤t^190) (qn : 0≤q) (sp : 1≤S) (cap : S≤z^48) (eq : S*q^4=h) :
    1≤t ∧ t≤q ∧ q^4≤h ∧ q^2≤t^95 := by
  have jt : z≤t := by simpa only [pow_one] using le_monomial z1 big (show 1≤2000000 by decide)
  have t1 := z1.trans jt
  have tp := zero_lt_one.trans_le t1
  have raw : q^4≤h := by rw [←eq]; simpa only [one_mul] using mul_le_mul_of_nonneg_right sp (pow_nonneg qn 4)
  refine ⟨t1,?_,raw,?_⟩
  · by_contra! short
    have hh := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ short qn (by decide : 4≠0))
      (zero_lt_one.trans_le sp)
    have pay := mul_le_mul_of_nonneg_right (cap.trans (le_monomial z1 big (by decide))) (pow_nonneg tp.le 4)
    rw [eq] at hh
    have limit := pow_le_pow_right₀ t1 (show 5≤120 by decide)
    rw [show t^5=t*t^4 by ring] at limit
    exact (hh.trans_le (pay.trans (limit.trans low))).false
  · apply (sq_le_sq₀ (sq_nonneg q) (pow_nonneg tp.le _)).mp
    convert raw.trans high using 1 <;> ring


end LongTails.Proofs.SeparableLogisticIsotonic.CentralCapacity
