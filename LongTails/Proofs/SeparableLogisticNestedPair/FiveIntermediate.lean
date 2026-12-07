import LongTails.Proofs.SeparableLogisticModerateBridge

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticTwoTypeHorizon
open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticRareScalar
open LongTails.Proofs.SeparableLogisticActiveData
open LongTails.Proofs.SeparableLogisticModerateHorizon
open LongTails.Proofs.SeparableLogisticModerateScale

namespace LongTails.Proofs.SeparableLogisticNestedPair
open SeparableLogisticModerateBridge (tune)

lemma rare {k : ℕ} {g b s : ℝ} (hk : 2≤k) (sp : 0≤s) (sb : s≤b)
    (tune : 0≤g^2+s^2+k*(g^2-b*s)) : g^2+s^2≤4*g^2 := by
  have sq : s^2≤b*s:=by nlinarith only [mul_le_mul_of_nonneg_right sb sp]
  by_contra! h
  have r : 3*g^2-s^2<0:=by linarith
  have d : g^2-b*s<0:=by linarith only [sq,r,sq_nonneg g]
  have k2 : (2:ℝ)≤k:=by exact_mod_cast hk
  nlinarith only [mul_le_mul_of_nonpos_right k2 d.le,sq,tune,r]

lemma tunedPair {p : Params} {k : ℕ} (hk : 2≤k) {g b B : ℝ}
    (hg : 0<g) (hb : 0<b) (hgb : g≤b) (hunit : g^2+b^2=1) (hneg : 1≤(k:ℝ)*(1-2*g^2))
    (hB : 0<B)
    (hε : 0<p.ε) (T : ℕ)
    (hghost : T*(B*k*Real.exp (-(B*k/8)))≤1)
    (hroom : Real.log (1+T*(Real.exp 6-1))≤B*k/8)
    (hT : ((p.n:ℝ)*p.ε)*(1+(1+2*B*g^2)*(1+T*(Real.exp 6-1)))<1) :
    hardPair p k T g B := by
  obtain ⟨s,hs,hsb,hc,hd',hZ⟩ := tune k hg hb hgb hunit hB hneg
  let c := g^2-b*s
  let d := g^2+s^2
  let A := B*(k+c)/2
  let X := 1+B*d/2
  have hd : 0<d := by dsimp only [d];positivity
  have hX : 1≤X := by dsimp only [X];linarith only [mul_pos hB hd]
  have hβ : B*(d+k*c)/2=Real.log X := hZ
  have hcd' : 0≤d+k*c := by by_contra! h;nlinarith only [hβ,Real.log_nonneg hX,mul_neg_of_pos_of_neg hB h]
  have hk' : 2≤(k:ℝ) := by exact_mod_cast hk
  have rad:=rare hk hs.le hsb hcd'
  have hXr : X≤1+2*B*g^2:=by dsimp only [X,d];nlinarith only [mul_le_mul_of_nonneg_left rad hB.le]
  have hc' : c≤0 := hc
  have hcd : -c≤d := by nlinarith only [hcd',mul_le_mul_of_nonpos_right (show 1≤(k:ℝ) by linarith) hc']
  have hA : B*k/8≤A/2 := by dsimp only [A];nlinarith only [mul_le_mul_of_nonneg_left (show -((k:ℝ)/2)≤c by change d≤1 at hd';linarith only [hk',hcd,hd']) hB.le]
  have hZ' : B*(k*c+d)/2=Real.log X := by rwa [add_comm]
  let q := coeff B A (Real.log X) c d k
  have hslow := slow_path (X:=X) (A:=A) (c:=c) (d:=d) k T hB (by linarith) hX hd
    (by dsimp only [X];linarith) hc' hcd (by change d≤1 at hd';linarith only [hcd,hd'])
    (fun t => (q t).1) (fun t => (q t).2) rfl rfl (fun t => rfl) (fun t => rfl) (by apply le_trans _ hghost;gcongr) (hroom.trans hA)
  refine ⟨b,s,hb,hs,hsb,hunit,hc,?_⟩
  unfold rareFails
  dsimp only
  change ∀ t<T,_ < Real.log (1+Real.exp (-(B*(k*c+d)/2+c*(coeff B A (B*(k*c+d)/2) c d k t).1+d*(coeff B A (B*(k*c+d)/2) c d k t).2)))
  rw [hZ']
  intro t ht
  apply risk_of_exp (hslow t ht.le) (by positivity)
  have hC : 0≤Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  have htt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.le : (t:ℝ)≤T) hC
  apply lt_of_le_of_lt _ hT
  gcongr

lemma tunedCurvature {p : Params} {k : ℕ} (hk : 2≤k) (hn : k+1=(p.n : ℕ)) {g b B : ℝ}
    (hg : 0<g) (hb : 0<b) (hgb : g≤b) (hunit : g^2+b^2=1) (hneg : 1≤(k:ℝ)*(1-2*g^2))
    (hR : 0<p.R) (hγ : p.R*g=p.γ) (hB : 0<B)
    (hε : 0<p.ε) (he : p.ε<Real.log 2) (T : ℕ)
    (hghost : T*(B*k*Real.exp (-(B*k/8)))≤1)
    (hroom : Real.log (1+T*(Real.exp 6-1))≤B*k/8)
    (hT : ((p.n:ℝ)*p.ε)*(1+(1+2*B*g^2)*(1+T*(Real.exp 6-1)))<1) :
    ∃ I : Instance p,∀ j≤T,p.ε< loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  exact realizePair (by omega) hn hg hR hγ he
    (tunedPair hk hg hb hgb hunit hneg hB hε T hghost hroom hT)

lemma boundedCurvature {p : Params} {k : ℕ} (hk : 2 ≤ k) (hn : k+1=(p.n : ℕ)) {g B H : ℝ}
    (hg : 0 < g) (hneg : 1 ≤ (k:ℝ)*(1-2*g^2)) (hR : 0 < p.R) (hγ : p.R*g=p.γ)
    (hB : 0 < B) (hH : B ≤ H) (hε : 0 < p.ε) (he : p.ε < Real.log 2) (T : ℕ)
    (scale : 16*(6+Real.log ((T:ℝ)+1))*g^2 ≤ k)
    (h₁ : (p.n : ℝ)*p.ε*(2+T*Real.exp 2) < 1)
    (h₂ : (p.n : ℝ)*p.ε*(1+(1+2*H*g^2)*(1+T*(Real.exp 6-1))) < 1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let b := Real.sqrt (1-g^2)
  let U := (T : ℝ)+1
  let Z := 6+Real.log U
  have hU : 0 < U := by dsimp [U]; positivity
  have hU' : 1 ≤ U := by dsimp [U]; linarith [(Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
  have hk₂ : 2≤(k:ℝ) := by exact_mod_cast hk
  have hsq : g^2<1/2 := by by_contra! h;nlinarith only [hneg,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : 0≤(k:ℝ)) (show 1-2*g^2≤0 by linarith only [h])]
  have hbr : b^2=1-g^2 := Real.sq_sqrt (by nlinarith)
  have hb : 1/2 ≤ b := by nlinarith [show 0 ≤ b from Real.sqrt_nonneg _]
  have hgb : g≤b := (sq_le_sq₀ hg.le (Real.sqrt_nonneg _)).mp (by linarith only [hsq,hbr])
  have hk' : 1 ≤ (k : ℝ) := by linarith
  have hlog := Real.log_nonneg hU'
  have hZ : 6 ≤ Z := by dsimp only [Z]; linarith
  by_cases hX : B*(k:ℝ) ≤ 16*Z
  · have gl : B*g^2 ≤ 1 := by
      have pr := (mul_le_mul_of_nonneg_right hX (sq_nonneg g)).trans scale
      by_contra! hn
      nlinarith only [pr,mul_lt_mul_of_pos_right hn (show 0<(k:ℝ) by positivity)]
    apply small (by omega) hn hg (by linarith : 0<b) hgb (by linarith) hR hγ hB hε he T
    apply lt_of_le_of_lt _ h₁
    gcongr
    linarith
  · have hX' : 16*Z ≤ B*k := (lt_of_not_ge hX).le
    have hC : 0 ≤ Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
    apply tunedCurvature hk hn hg (by linarith) hgb (by linarith only [hbr]) hneg hR hγ hB hε he T
    · have ht := tail (B*k)
      have hp := Real.exp_le_exp.mpr (show -(B*k/16) ≤ -Z by linarith)
      have hE : Real.exp (-Z)=(Real.exp 6)⁻¹/U := by
        dsimp only [Z]; rw [Real.exp_neg,Real.exp_add,Real.exp_log hU]; field_simp
      rw [hE] at hp
      have h16 : 16 ≤ Real.exp 6 := by
        have h := Real.add_one_le_exp (3:ℝ)
        rw [show (6:ℝ)=3+3 by norm_num,Real.exp_add]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (by linarith : 4 ≤ Real.exp 3) 2]
      have hscale : 16*((Real.exp 6)⁻¹/U) ≤ 1/U := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hU.le
        rw [← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
        exact h16
      have hshort : B*k*Real.exp (-(B*k/8)) ≤ 1/U := ht.trans
        ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans hscale)
      calc
        _ ≤ T*(1/U) := mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg T)
        _ ≤ 1 := by rw [mul_one_div,div_le_one hU]; dsimp only [U]; linarith
    · have hroom : 1+T*(Real.exp 6-1) ≤ U*Real.exp 6 := by
        dsimp only [U]; nlinarith [Real.add_one_le_exp (6:ℝ),(Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
      have hh := Real.log_le_log (by positivity : 0 < 1+(T : ℝ)*(Real.exp 6-1)) hroom
      rw [Real.log_mul hU.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
      dsimp only [Z] at hX'; linarith
    · apply lt_of_le_of_lt _ h₂
      gcongr

lemma atFifthPowerStep {p : Params} {k : ℕ} (hn : k+1=(p.n:ℕ)) (two : 2≤k) {c g B : ℝ} (hc : 100000 ≤ c)
    (hg : 0<g) (gc : c*g^2=1) (hR : 0<p.R) (hγ : p.R*g=p.γ)
    (bp : 0<B) (ep : 0<p.ε) (e0 : p.ε<Real.log 2)
    (T : ℕ) (tp : 0<T) (tu : (T:ℝ)≤c^5)
    (cost : ((p.n:ℝ)*p.ε)*T*(1+2*B*g^2)≤1/1000) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  have npos : 0≤(p.n:ℝ):=by positivity
  have kk : (2:ℝ)≤k:=by exact_mod_cast two
  have cp : 0<c := by linarith
  have big : 1≤c := by linarith
  have gsmall : g^2≤1/8 := by
    nlinarith only [gc,mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
  have e6 : Real.exp 6 ≤ 729 := by
    have ev : Real.exp 6 = (Real.exp 1)^6 := by convert Real.exp_nat_mul 1 6 using 1; norm_num
    rw [ev]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 6).trans_eq (by norm_num)
  have e2 : Real.exp 2 ≤ 729 := (Real.exp_le_exp.mpr (by norm_num)).trans e6
  have c5 := one_le_pow₀ (n:=5) big
  have t0 : 0≤(T:ℝ) := Nat.cast_nonneg T
  have hlog : Real.log ((T:ℝ)+1) ≤ 1+5*(6+c/64) := by
    have lc : Real.log c ≤ 6+c/64 := by
      have u := Real.log_le_sub_one_of_pos (show 0<c/64 by positivity)
      rw [Real.log_div cp.ne' (by norm_num)] at u
      have l64 : Real.log 64≤6 := by
        rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith only [Real.log_two_lt_d9]
      linarith
    have v : (T:ℝ)+1 ≤ 2*c^5 := by linarith
    have a := Real.log_le_log (by positivity : 0<(T:ℝ)+1) v
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ cp.ne'),Real.log_pow] at a
    norm_num at a
    linarith only [a,lc,Real.log_two_lt_d9]
  have T1:1≤(T:ℝ):=by exact_mod_cast (show 1≤T by omega)
  have factor:1≤1+2*B*g^2:=by linarith only [mul_nonneg bp.le (sq_nonneg g)]
  have total:((p.n:ℝ)*p.ε)*T≤1/1000:=(le_mul_of_one_le_right (mul_nonneg (mul_nonneg npos ep.le) t0) factor).trans cost
  have adverse : 1≤(k:ℝ)*(1-2*g^2):=by nlinarith only [mul_le_mul_of_nonneg_right kk (by linarith only [gsmall] : 0≤1-2*g^2),gsmall]
  apply boundedCurvature (k:=k) (H:=B) (g:=g) two hn hg adverse hR hγ bp le_rfl ep e0 T
  · have v : 16*(6+Real.log ((T:ℝ)+1)) ≤ 2*c := by linarith only [hlog,hc]
    nlinarith only [mul_le_mul_of_nonneg_right v (sq_nonneg g),gc,kk]
  · have v:2+(T:ℝ)*Real.exp 2≤731*(T:ℝ):=by linarith only [mul_le_mul_of_nonneg_left e2 t0,T1]
    nlinarith only [mul_le_mul_of_nonneg_left v (mul_nonneg npos ep.le),total]
  · have m:1+(T:ℝ)*(Real.exp 6-1)≤730*(T:ℝ):=by nlinarith only [mul_le_mul_of_nonneg_left e6 t0,T1]
    let F:=1+2*B*g^2
    have x : 1≤(T:ℝ)*F:=one_le_mul_of_one_le_of_one_le T1 factor
    have u:1+F*(1+(T:ℝ)*(Real.exp 6-1))≤731*((T:ℝ)*F):=by
      nlinarith only [mul_le_mul_of_nonneg_left m (zero_le_one.trans factor),x]
    change ((p.n:ℝ)*p.ε)*T*F≤1/1000 at cost
    change (p.n:ℝ)*p.ε*(1+F*(1+(T:ℝ)*(Real.exp 6-1)))<1
    nlinarith only [mul_le_mul_of_nonneg_left u (mul_nonneg npos ep.le),cost]

lemma atPolynomialStep {p : Params} {k : ℕ} (hn : k+1=(p.n:ℕ)) (two : 2≤k) {c g B : ℝ} (hc : 100000 ≤ c)
    (hg : 0<g) (gc : c*g^2=1) (hR : 0<p.R) (hγ : p.R*g=p.γ)
    (bp : 0<B) (ep : 0<p.ε) (e0 : p.ε<Real.log 2)
    (T : ℕ) (tp : 0<T) (tu : (T:ℝ)≤c^4)
    (cost : ((p.n:ℝ)*p.ε)*T*(1+2*B*g^2)≤1/1000) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  apply atFifthPowerStep hn two hc hg gc hR hγ bp ep e0 T tp _ cost
  exact tu.trans (pow_le_pow_right₀ (by linarith only [hc]) (by decide))

lemma fiveAtStep {p : Params} (hn : (p.n:ℕ)=5) {c g B : ℝ} (hc : 100000 ≤ c)
    (hg : 0<g) (gc : c*g^2=1) (hR : 0<p.R) (hγ : p.R*g=p.γ)
    (bp : 0<B) (ep : 0<p.ε) (e0 : p.ε<Real.log 2)
    (T : ℕ) (tp : 0<T) (tu : (T:ℝ)≤c^3)
    (cost : (T:ℝ)*p.ε*(1+2*B*g^2)≤1/10000) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0)  := by
  apply atPolynomialStep (k:=4) (by omega) (by decide) hc hg gc hR hγ bp ep e0 T tp
  · exact tu.trans (pow_le_pow_right₀ (by linarith only [hc]) (by decide))
  · have n : (p.n:ℝ)=5:=by exact_mod_cast hn
    rw [n];nlinarith only [cost]

end LongTails.Proofs.SeparableLogisticNestedPair
