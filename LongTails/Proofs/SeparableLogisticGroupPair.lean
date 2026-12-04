import LongTails.Proofs.SeparableLogisticGroupHard
import LongTails.Proofs.SeparableLogisticGroupLogs

namespace LongTails.Proofs.SeparableLogisticGroupPair

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma split (a b c : ℝ) : ⌊(a+b+c)/4⌋₊≤max ⌊a⌋₊ (max ⌊b⌋₊ ⌊c⌋₊) := by
  let M:=max ⌊a⌋₊ (max ⌊b⌋₊ ⌊c⌋₊)
  have x : (⌊a⌋₊:ℝ)≤M := Nat.cast_le.mpr (le_max_left _ _)
  have y : (⌊b⌋₊:ℝ)≤M := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have z : (⌊c⌋₊:ℝ)≤M := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  by_cases hn:0≤(a+b+c)/4
  swap
  · rw [Nat.floor_of_nonpos (le_of_not_ge hn)];exact Nat.zero_le _
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt hn).mpr
  rw [Nat.cast_succ]
  change (a+b+c)/4<(M:ℝ)+1
  linarith only [Nat.lt_floor_add_one a,Nat.lt_floor_add_one b,Nat.lt_floor_add_one c,x,y,z,Nat.cast_nonneg (α:=ℝ) M]

lemma combine {c n L X v : ℝ} (lp : 0≤L) (xp : 0≤X) (vp : 0<v) (r : ℕ) (rn : 2≤r) :
    ⌊c*n/2^44+(L/(2*v))^r+(X/(2*v))^(r+1)⌋₊≤⌊(c*n/2^42+(L/v)^r+(X/v)^(r+1))/4⌋₊ := by
  have power (z : ℝ) (zp : 0≤z) (i : ℕ) (hi : 2 ≤ i) : 4*(z/(2*v))^i≤(z/v)^i := by
    have p:=(pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi)
    have eq : z/v=2*(z/(2*v)) := by field_simp
    rw [eq,mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num at p;exact p) (pow_nonneg (by positivity) _)
  apply Nat.floor_le_floor
  linarith only [power L lp r rn,power X xp (r+1) (by omega)]

lemma hard {p : Params} (P : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (r : ℕ) (rr : 3≤r) (large : 2^30*((r:ℝ)+2)^4≤p.n) (acc : (p.n:ℝ)*p.ε≤1)
    (base : ((r:ℝ)+2)+1≤(p.R/p.γ)^2) (near : (p.R/p.γ)^2≤((r:ℝ)+2)+2) (η : ℝ) (hη : 0<η) (j : ℕ) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let k:ℝ:=r+2
    let C:=k+n^2/((n-k)^2-k)
    let L:=Real.log (2/p.ε)
    let q:=max p.ε (c-C)
    let X:=L/Real.log (4/q)
    let v:=2^17*k*(1+Real.log (4*k))
    j≤⌊(c*n/2^42+(L/v)^r+(X/v)^(r+1))/4⌋₊ →
      ∃ D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
  intro n c k C L q X v cost
  have r3 : (3:ℝ)≤r := by exact_mod_cast rr
  have kr : k=(r:ℝ)+2 := rfl
  have kp : 5≤k := by linarith only [kr,r3]
  have kn : 0<k := by linarith only [kp]
  change 2^30*k^4≤n at large
  change k+1≤c at base
  change c≤k+2 at near
  change n*p.ε≤1 at acc
  have cl : 4≤c := by linarith only [base,kp]
  have wide : 512≤n := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) kp 4,large]
  have np : 0<n := by linarith only [wide]
  have n1 : 1≤n := by linarith only [wide]
  have eu : p.ε≤1 := by nlinarith only [acc,mul_le_mul_of_nonneg_right n1 hε.le]
  obtain ⟨hR,_⟩:=SeparableLogisticNormalization.rows_scaled P hγ
  obtain sample|powers:=le_max_iff.mp (cost.trans (split _ _ _))
  · exact SeparableLogisticGroupHard.samples P hR hγ hε he wide acc cl η hη j sample
  have rpin : (r:ℝ)+1≤k := by linarith only [kr]
  let Z:=(4*k)^2
  have zp : 0<Z := by dsimp only [Z];positivity
  have Zbound : 4*k^2≤Z := by dsimp only [Z];nlinarith only [sq_nonneg k]
  have Zi : 0<4*k := by positivity
  let l:=Real.log (4*k)
  have lp : 0≤l := Real.log_nonneg (by linarith only [kp])
  have logZ : Real.log Z=2*l := by rw [show Z=(4*k)^2 from rfl,Real.log_pow];norm_num only [Nat.cast_ofNat];rfl
  obtain low|high:=le_max_iff.mp powers
  · let a:=1/Z
    have ap : 0<a := by dsimp only [a];positivity
    have au : 2*((r:ℝ)+1)*a≤1 := by
      dsimp only [a];rw [←div_eq_mul_one_div,div_le_one zp];nlinarith only [kr,Zbound,mul_le_mul_of_nonneg_right kp kn.le]
    let z:ℝ:=r+1
    let Cz:=z+n^2/((n-z)^2-z)
    have sz : 2^30*z^4≤n := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rpin 4) (by norm_num)).trans large
    obtain ⟨_,_,_,sh⟩:=SeparableLogisticGroupThreshold.scale (by dsimp only [z];linarith only [r3] : 2≤z) sz
    change n*(Cz-(z+1))≤2*z+1/128 at sh
    have nk : 16*k+1≤n := by nlinarith only [large,sq_nonneg (k^2-1),mul_le_mul_of_nonneg_right kp kn.le,kp]
    have top : Cz≤z+1+1/2 := by apply (mul_le_mul_iff_right₀ np).mp;nlinarith only [sh,nk,rpin]
    have paid : 2*z^2*a≤1/2 := by
      dsimp only [a];rw [←div_eq_mul_one_div,div_le_iff₀ zp]
      nlinarith only [pow_le_pow_left₀ (by positivity) rpin 2,Zbound]
    apply SeparableLogisticGroupHard.stage P hR hγ hε he acc r rr rpin large (by linarith only [kr,near,r3])
      cl (by norm_num : (1:ℝ)≤1) ap au (by dsimp only [a];rw [one_div_one_div,logZ];change 2*l≤4*(1+l)*1;linarith only [lp])
      (by change Cz+2*z^2*a≤c;dsimp only [z] at top ⊢;linarith only [base,kr,paid,top]) η hη j
    simpa only [div_one] using low
  obtain ⟨qp,qu,_,_⟩:=SeparableLogisticGroupLogs.shifts (by linarith only [kp] : 2≤k) large hε eu near
  change 0<q at qp
  change q≤1 at qu
  have g1 : 1≤Real.log (4/q) := (Real.le_log_iff_exp_le (by positivity)).mpr ((le_div_iff₀ qp).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le qp.le,qu]))
  by_cases nearε : c-C≤p.ε
  · have qeq : q=p.ε := max_eq_left nearε
    have den : 0<Real.log (4/q) := by linarith only [g1]
    have x1 : X≤1 := (div_le_one den).mpr (by
      rw [qeq];apply Real.log_le_log (by positivity);gcongr; norm_num)
    have vp : 1<v := by change 1<2^17*k*(1+l);nlinarith only [kp,mul_nonneg kn.le lp]
    have lp' : 0≤L := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [eu]))
    have pos : 0≤X/v := div_nonneg (div_nonneg lp' den.le) (by linarith only [vp])
    have tiny : X/v<1 := (div_lt_one (by linarith only [vp])).mpr (by linarith only [x1,vp])
    have zero : ⌊(X/v)^(r+1)⌋₊=0 := Nat.floor_eq_zero.mpr (pow_lt_one₀ pos tiny (by omega))
    have hz : j=0 := by omega
    exact ⟨P,by simpa only [hz,Function.iterate_zero_apply,loss_zero] using he⟩
  have eq : q=c-C := max_eq_right (le_of_not_ge nearε)
  let a:=q/Z
  have ap : 0<a := div_pos qp zp
  have au : 2*k*a≤1 := by
    dsimp only [a];rw [←mul_div_assoc,div_le_one zp]
    nlinarith only [mul_le_mul_of_nonneg_left qu kn.le,mul_le_mul_of_nonneg_right kp kn.le,Zbound]
  have enough : C+2*k^2*a≤c := by
    have pay : 2*k^2*a≤q := by
      dsimp only [a];rw [←mul_div_assoc,div_le_iff₀ zp];nlinarith only [mul_le_mul_of_nonneg_right Zbound qp.le,mul_nonneg (sq_nonneg k) qp.le]
    linarith only [pay,eq]
  have loga : Real.log (1/a)≤4*(1+Real.log (4*k))*Real.log (4/q) := by
    have keep : Real.log (1/q)≤Real.log (4/q) := Real.log_le_log (by positivity) (by gcongr; norm_num)
    rw [show 1/a=Z*(1/q) by dsimp only [a];field_simp,Real.log_mul zp.ne' (by positivity),logZ]
    change 2*l+_≤4*(1+l)*_
    nlinarith only [keep,g1,mul_le_mul_of_nonneg_right g1 lp,lp]
  have deg : ((r+1:ℕ):ℝ)+1=k := by push_cast;rw [kr];ring
  apply SeparableLogisticGroupHard.stage P hR hγ hε he acc (r+1) (by omega) deg.le large (by rw [deg];linarith only [kp,near]) cl g1 ap
    (by rw [deg];exact au) loga (by rw [deg];exact enough) η hη j high

end LongTails.Proofs.SeparableLogisticGroupPair
