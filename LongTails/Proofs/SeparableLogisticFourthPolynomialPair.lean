import LongTails.Proofs.SeparableLogisticFourthPolynomialFormula

namespace LongTails.Proofs.SeparableLogisticFourthPolynomialPair

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma power_count {n ε d : ℝ} (nl : 1≤n) (ep : 0<ε) (eu : ε≤1) (dp : 0<d) (du : d≤1) :
    let L:=Real.log (2/ε)
    let X:=L/Real.log (4/d)
    let M:=⌊Real.log (1/(2*n*ε))/(20000*Real.log (16/d))⌋₊
    ⌊(n+L+X^2)/2^40⌋₊ ≤ max ⌊(n+L)/2^19⌋₊ (M^2) := by
  intro L X M
  let B:=max ⌊(n+L)/2^19⌋₊ (M^2)
  have np : 0<n := by linarith only [nl]
  have lp : 0<L := Real.log_pos ((lt_div_iff₀ ep).mpr (by linarith only [eu]))
  let z:=Real.log (4/d)
  have four : 4≤4/d := (le_div_iff₀ dp).mpr (by linarith only [du])
  have z1 : 1≤z := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith only [four,Real.exp_one_lt_d9])
  have zp : 0<z := by linarith only [z1]
  have xp : 0≤X := div_nonneg lp.le zp.le
  have zz : Real.log (16/d)≤2*z := by
    have eq : 16/d=4*(4/d) := by ring
    rw [eq,Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<4) four]
  have z16 : 0<Real.log (16/d) := Real.log_pos ((lt_div_iff₀ dp).mpr (by linarith only [du]))
  have time:=Nat.lt_floor_add_one (Real.log (1/(2*n*ε))/(20000*Real.log (16/d)))
  change _<(M:ℝ)+1 at time
  have wave:=(div_lt_iff₀ (by positivity)).mp time
  have ident : L=Real.log (1/(2*n*ε))+Real.log (4*n) := by
    dsimp only [L];rw [←Real.log_mul (by positivity) (by positivity)];congr 1;field_simp;ring
  have root : Real.log (4*n)≤4*Real.sqrt n := by
    have p : 0<2*Real.sqrt n := by positivity
    have quick:=Real.log_le_sub_one_of_pos p
    have sq : (2*Real.sqrt n)^2=4*n := by rw [mul_pow,Real.sq_sqrt np.le];ring
    rw [←sq,Real.log_pow];norm_num only [Nat.cast_ofNat];linarith only [quick]
  have lsum : X≤40000*((M:ℝ)+1)+4*Real.sqrt n := by
    apply (div_le_iff₀ zp).mpr
    have w:=mul_le_mul_of_nonneg_left zz (show 0≤20000*((M:ℝ)+1) by positivity)
    have r:=mul_le_mul_of_nonneg_left z1 (show 0≤4*Real.sqrt n by positivity)
    nlinarith only [wave,w,r,root,ident]
  have sq:=pow_le_pow_left₀ xp lsum 2
  have xx : X^2≤6400000000*((M:ℝ)^2+1)+32*n := by
    nlinarith only [sq,sq_nonneg (40000*((M:ℝ)+1)-4*Real.sqrt n),
      sq_nonneg ((M:ℝ)-1),Real.sq_sqrt np.le]
  have hM : (M:ℝ)^2≤B := by
    have h : M^2≤B:=le_max_right _ _
    exact_mod_cast h
  have old : (⌊(n+L)/2^19⌋₊:ℝ)≤B := by
    exact Nat.cast_le.mpr (show ⌊(n+L)/2^19⌋₊≤B from le_max_left _ _)
  have prev:=Nat.lt_floor_add_one ((n+L)/2^19)
  apply Nat.le_of_lt_succ
  apply Nat.floor_lt (by positivity) |>.mpr
  change _<((B+1:ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith only [xx,hM,old,prev,lp,nl,Nat.cast_nonneg B (α:=ℝ)]

lemma lower_of_gap {p : Params} (I : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (large : (10:ℝ)^6≤p.n) (base : 16/5≤(p.R/p.γ)^2)
    (near : (p.R/p.γ)^2≤3+(p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)+1)
    (acc : (p.n:ℝ)*p.ε<Real.log 2) (η : ℝ) (hη : 0<η) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=3+n^2/((n-3)^2-3)
    let L:=Real.log (2/p.ε)
    let q:=max p.ε (c-C)
    let X:=L/Real.log (4/q)
    ∃ D : Instance p, ∀ j≤⌊(n+L+X^2)/2^40⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
  intro n c C L q X
  change (10:ℝ)^6≤n at large
  change c≤C+1 at near
  have np : 0<n := by linarith only [large]
  have n1 : 1≤n := by linarith only [large]
  have eu : p.ε≤1 := by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]
  have lp : 0<L := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [eu]))
  have cap:=(SeparableLogisticFourthReturn.shape large).2.2
  change n*(C-4)≤601/100 at cap
  have cu : c≤10 := by
    by_contra! bad
    nlinarith only [cap,near,mul_lt_mul_of_pos_left (show 9<C by linarith only [bad,near]) np,large]
  let B:=⌊(n+L)/2^19⌋₊
  let K:=⌊(n+L+X^2)/2^40⌋₊
  change ∃ D : Instance p,∀ j≤K,_ at ⊢
  have cheap (yes : K≤B) : ∃ D : Instance p,∀ j≤K,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
    obtain ⟨D,miss⟩:=SeparableLogisticFourthRange.lower I hγ hε he (by linarith only [large]) base cu acc η hη
    exact ⟨D,fun j hj=>miss j (hj.trans yes)⟩
  by_cases above : p.ε<c-C
  · let d:=c-C
    let a:=d/16
    have dp : 0<d := hε.trans above
    have du : d≤1 := by dsimp only [d];linarith only [near]
    have eq : q=d := max_eq_right above.le
    have choices:=power_count n1 hε eu dp du
    have same : X=L/Real.log (4/d) := by dsimp only [X];rw [eq]
    change ⌊(n+L+(L/Real.log (4/d))^2)/2^40⌋₊≤max B (⌊Real.log (1/(2*n*p.ε))/(20000*Real.log (16/d))⌋₊^2) at choices
    rw [←same] at choices
    change K≤_ at choices
    rcases le_max_iff.mp choices with yes|yes
    · exact cheap yes
    obtain ⟨hR,_⟩:=SeparableLogisticNormalization.rows_scaled I hγ
    let k:ℕ:=(p.n:ℕ)-3
    have big : 7≤(p.n:ℕ) := by
      have h : (7:ℝ)≤(p.n:ℝ) := by change (7:ℝ)≤n;linarith only [large]
      exact_mod_cast h
    have hn : 3+k=(p.n:ℕ) := by dsimp only [k];omega
    have kr : (k:ℝ)+3=n := by dsimp only [n];exact_mod_cast (show k+3=(p.n:ℕ) by omega)
    have margin : 3+((k:ℝ)+3)^2/((k:ℝ)^2-3)+16*a≤c := by
      rw [kr,show (k:ℝ)=n-3 by linarith only [kr]];dsimp only [a,d,C];linarith
    obtain ⟨D,miss⟩:=SeparableLogisticFourthPolynomialLower.hard I (k:=k) (by dsimp only [k];omega)
      hn hR hγ hε he rfl cu (show 0<a by dsimp only [a];positivity)
      (by dsimp only [a];linarith only [du]) margin η hη
    rw [show 1/a=16/d by dsimp only [a];field_simp] at miss
    exact ⟨D,fun j hj=>miss j (hj.trans yes)⟩
  · have eq : q=p.ε := max_eq_left (le_of_not_gt above)
    have z : 0<Real.log (4/p.ε) := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [eu]))
    have le : L≤Real.log (4/p.ε) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε.le)
    have xu : X≤1 := by dsimp only [X];rw [eq];exact (div_le_one z).mpr le
    have xp : 0≤X := by dsimp only [X];rw [eq];exact div_nonneg lp.le z.le
    exact cheap (Nat.floor_mono (by nlinarith only [pow_le_pow_left₀ xp xu 2,n1,lp]))

lemma lower {p : Params} (I : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (large : (10:ℝ)^6≤p.n) (base : 16/5≤(p.R/p.γ)^2)
    (near : (p.R/p.γ)^2≤3+(p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)+1/(100*(p.n:ℝ)))
    (acc : (p.n:ℝ)*p.ε<Real.log 2) (η : ℝ) (hη : 0<η) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=3+n^2/((n-3)^2-3)
    let L:=Real.log (2/p.ε)
    let q:=max p.ε (c-C)
    let X:=L/Real.log (4/q)
    ∃ D : Instance p, ∀ j≤⌊(n+L+X^2)/2^40⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
  apply lower_of_gap I hγ hε he large base _ acc η hη
  have hh : 1/(100*(p.n:ℝ))≤1 := (div_le_one (by positivity)).mpr (by linarith only [large])
  linarith only [near,hh]

end LongTails.Proofs.SeparableLogisticFourthPolynomialPair
