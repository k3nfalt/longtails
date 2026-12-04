import LongTails.Proofs.SeparableLogisticIsotonic.CentralCapacity

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralEngineering

open CentralUnits CentralDesign CentralCapacity

structure Feasible (n h ε C A b κ L σ P:ℝ) : Prop where
  rows : 256*L*b≤n
  total : 65536*σ*L*A≤h
  warm : 65536*(1+Real.sqrt C)*σ*L^4*b*Real.sqrt b≤h
  hit : ε*h<1
  step : 1≤h/n
  anchor : 256*C*(1+κ)≤h
  cap : 1024*σ*L*A+2*n+2*h≤P

lemma fourth {x y:ℝ} (xp:0≤x) (base:x+2≤y) : 5*x≤y^4 := by
  have le:=pow_le_pow_left₀ (by linarith : 0≤x+2) base 4
  linarith only [le,show 5*x≤(x+2)^4 by nlinarith only [xp,sq_nonneg x,pow_nonneg xp 3,pow_nonneg xp 4]]

set_option maxHeartbeats 2500000 in
lemma parameters {n h ε C z q y:ℝ} (large:10000000000≤z) (big:z^2000000≤Real.exp (z/100))
    (yz:z^2≤y) (yc:y≤z^4) (cp:0<C) (price:C≤2*y) (ep:0<ε) (qn:0≤q)
    (raw:((2:ℝ)^112*y^8)*q^4=h)
    (scale:n=(Real.exp (z/100))^100 ∧ (Real.exp (z/100))^120≤h ∧ h≤(Real.exp (z/100))^190 ∧ h*ε*n*(Real.exp (z/100))^12≤1) :
    let A:=q^4
    let b:=q^2
    let P:=(2+h+n+A+C)^4
    let κ:=20*Real.log P+2
    let L:=16384*(1+C+max 16 C+(levels z:ℝ)+κ)^2
    let σ:=2048*L^3
    Feasible n h ε C A b κ L σ P := by
  intro A b P κ L σ
  let t:=Real.exp (z/100)
  obtain ⟨nt,lo,hi,tail⟩:=scale
  change n=t^100 at nt
  have z1:1≤z:=by linarith only [large]
  have zn:=zero_le_one.trans z1
  have y1:1≤y:=(one_le_pow₀ z1).trans yz
  have yn:=zero_le_one.trans y1
  have sg:1≤(2:ℝ)^112*y^8:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ y1)
  have sc:(2:ℝ)^112*y^8≤z^48:=by
    have k:(2:ℝ)^112≤z^16:=by
      calc
        _ = (128:ℝ)^16:=by norm_num
        _ ≤ z^16:=pow_le_pow_left₀ (by norm_num) (by linarith only [large]) 16
    calc
      _ ≤ z^16*(z^4)^8:=mul_le_mul k (pow_le_pow_left₀ yn yc 8) (pow_nonneg yn _) (pow_nonneg zn _)
      _ = z^48:=by ring
  obtain ⟨t1,tq,ah,bcap⟩:=CentralCapacity.amplitude z1 big lo hi qn sg sc raw
  have q1:=t1.trans tq
  have nh:n≤h:=nt.le.trans ((pow_le_pow_right₀ t1 (show 100≤120 by decide)).trans lo)
  have nn:0<n:=nt ▸ pow_pos (zero_lt_one.trans_le t1) _
  have hp:=nn.trans_le nh
  obtain ⟨kp,ku,lp,sharp⟩:=temperature large yz price nn hp (pow_nonneg qn 4) cp nh ah hi
  change 0≤L at lp
  change L≤589824*y^2 at sharp
  change 0≤κ at kp
  change κ≤162*Real.sqrt y at ku
  have root:Real.sqrt y≤z^2:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (sq_nonneg _)).mp
    rw [Real.sq_sqrt yn];convert yc using 1;ring
  have lu:L≤z^9:=by
    calc
      _ ≤ z*(z^4)^2:=sharp.trans (mul_le_mul (by linarith only [large]) (pow_le_pow_left₀ yn yc 2) (sq_nonneg _) zn)
      _ = z^9:=by ring
  have sp:0≤σ:=by dsimp only [σ];positivity
  have su:σ≤z^28:=by
    calc
      _ ≤ z*(z^9)^3:=mul_le_mul (by linarith only [large] : (2048:ℝ)≤z) (pow_le_pow_left₀ lp lu 3) (pow_nonneg lp 3) zn
      _ = _:=by ring
  have poly (k:ℕ) (lk:k≤2000000):z^k≤t:=le_monomial z1 big lk
  have total:65536*σ*L*A≤h:=by
    have fee:65536*σ*L≤(2:ℝ)^112*y^8:=by
      calc
        _ = 134217728*L^4:=by dsimp only [σ];ring
        _ ≤ 134217728*(589824*y^2)^4:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp sharp 4) (by norm_num)
        _ = (134217728*589824^4)*y^8:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg yn 8)
    exact (mul_le_mul_of_nonneg_right fee (pow_nonneg qn _)).trans_eq raw
  have norm:1+Real.sqrt C≤z^3:=by
    have bound:Real.sqrt C≤2*z^2:=by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0≤2*z^2)).mp
      rw [Real.sq_sqrt cp.le];nlinarith only [price,yc,pow_nonneg zn 4]
    nlinarith only [bound,large,mul_nonneg (show 0≤z-3 by linarith only [large]) (sq_nonneg z),one_le_pow₀ (n:=2) z1]
  constructor
  · have factor:256*L≤t:=by
      calc
        _ ≤ z*z^9:=mul_le_mul (by linarith only [large]) lu lp zn
        _ = z^10:=by ring
        _ ≤ _:=poly _ (by decide)
    rw [nt]
    exact (mul_le_mul factor bcap (sq_nonneg q) (zero_le_one.trans t1)).trans ((show t*t^95=t^96 by ring).le.trans (pow_le_pow_right₀ t1 (by decide)))
  · exact total
  · have fee:65536*(1+Real.sqrt C)*σ*L^4≤q:=by
      calc
        _ ≤ z*z^3*z^28*(z^9)^4:=mul_le_mul (mul_le_mul (mul_le_mul (by linarith only [large]) norm (by positivity) zn) su sp (by positivity))
          (pow_le_pow_left₀ lp lu 4) (pow_nonneg lp 4) (by positivity)
        _ = z^68:=by ring
        _ ≤ t:=poly _ (by decide)
        _ ≤ q:=tq
    dsimp only [b];rw [Real.sqrt_sq qn]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fee (sq_nonneg q)) qn).trans ((show q*q^2*q=q^4 by ring).le.trans ah)
  · have jt:z≤t:=by simpa using poly 1 (by decide)
    have t2:2≤t:=by linarith only [large,jt]
    have n2:2≤n:=nt ▸ (t2.trans (by simpa using pow_le_pow_right₀ t1 (show 1≤100 by decide)))
    have pos:=mul_pos hp ep
    have one:=one_le_pow₀ (n:=12) t1
    change h*ε*n*t^12≤1 at tail
    nlinarith only [mul_le_mul_of_nonneg_left n2 pos.le,
      mul_le_mul_of_nonneg_left one (mul_pos pos nn).le,tail,pos]
  · exact (one_le_div nn).mpr nh
  · have k:1+κ≤z^3:=by nlinarith only [ku,root,large,mul_nonneg (show 0≤z-163 by linarith only [large]) (sq_nonneg z),one_le_pow₀ (n:=2) z1]
    have c:C≤z^5:=by nlinarith only [price,yc,mul_nonneg (show 0≤z-2 by linarith only [large]) (pow_nonneg zn 4)]
    calc
      _ ≤ z*z^5*z^3:=mul_le_mul (mul_le_mul (by linarith only [large]) c cp.le zn) k (by positivity) (by positivity)
      _ = z^9:=by ring
      _ ≤ t:=poly _ (by decide)
      _ ≤ q:=tq
      _ ≤ q^4:=by simpa using pow_le_pow_right₀ q1 (show 1≤4 by decide)
      _ ≤ h:=ah
  · have base:h+2≤2+h+n+A+C:=by linarith only [nn,cp,show 0≤A by dsimp only [A];positivity]
    have p5:5*h≤P:=fourth hp.le base
    have fac:1024*σ*L*A≤65536*σ*L*A:=by gcongr; norm_num
    have lim:=add_le_add (add_le_add (fac.trans total) (mul_le_mul_of_nonneg_left nh (by norm_num : (0:ℝ)≤2))) (le_refl (2*h))
    exact lim.trans ((show h+2*h+2*h=5*h by ring).le.trans p5)


end LongTails.Proofs.SeparableLogisticIsotonic.CentralEngineering
