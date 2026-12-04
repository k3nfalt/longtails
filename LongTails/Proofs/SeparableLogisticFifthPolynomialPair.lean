import LongTails.Proofs.SeparableLogisticFifthLowerCount

namespace LongTails.Proofs.SeparableLogisticFifthPolynomialPair

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma quadratic {p : Params} (I : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (large : (10:ℝ)^6≤p.n) (base : 5≤(p.R/p.γ)^2) (upper : (p.R/p.γ)^2≤10)
    (acc : (p.n:ℝ)*p.ε<Real.log 2) (η : ℝ) (hη : 0<η) :
    let n:ℝ:=p.n
    let L:=Real.log (2/p.ε)
    ∃ D : Instance p, ∀ j≤⌊(n+L^2)/2^44⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
  intro n L
  let c:=(p.R/p.γ)^2
  change (10:ℝ)^6≤n at large
  change 5≤c at base
  have n1 : 1≤n := by linarith only [large]
  have eu : p.ε≤1 := by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]
  have lp : 0<L := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [eu]))
  have choices:=SeparableLogisticFourthPolynomialPair.power_count n1 hε eu (by norm_num : (0:ℝ)<1/2) (by norm_num)
  dsimp only at choices
  rw [show 4/(1/2:ℝ)=8 by norm_num,show 16/(1/2:ℝ)=32 by norm_num] at choices
  have z : 0<Real.log 8 := Real.log_pos (by norm_num)
  have lim : Real.log 8≤3 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num;linarith only [Real.log_le_sub_one_of_pos zero_lt_two]
  let X:=L/Real.log 8
  have xp : 0≤X := div_nonneg lp.le z.le
  have prod : X*Real.log 8=L := div_mul_cancel₀ _ z.ne'
  have ls : L≤3*X := by nlinarith only [mul_le_mul_of_nonneg_left lim xp,prod]
  have enough : ⌊(n+L^2)/2^44⌋₊≤⌊(n+L+X^2)/2^40⌋₊ := Nat.floor_mono (by
    nlinarith only [pow_le_pow_left₀ lp.le ls 2,n1,lp,sq_nonneg X])
  rcases le_max_iff.mp (enough.trans choices) with yes|yes
  · obtain ⟨D,miss⟩:=SeparableLogisticFourthRange.lower I hγ hε he (by linarith only [large]) (by linarith only [base]) upper acc η hη
    exact ⟨D,fun j h=>miss j (h.trans yes)⟩
  let k:ℕ:=(p.n:ℕ)-3
  have big : 7≤(p.n:ℕ) := by
    have b : (7:ℝ)≤(p.n:ℝ) := by change (7:ℝ)≤n;linarith only [large]
    exact_mod_cast b
  have hn : 3+k=(p.n:ℕ) := by dsimp only [k];omega
  have kr : (k:ℝ)+3=n := by dsimp only [n];exact_mod_cast (show k+3=(p.n:ℕ) by omega)
  have cap:=(SeparableLogisticFourthReturn.shape large).2.2
  change n*(3+n^2/((n-3)^2-3)-4)≤601/100 at cap
  have margin : 3+((k:ℝ)+3)^2/((k:ℝ)^2-3)+16*(1/32)≤c := by
    rw [kr,show (k:ℝ)=n-3 by linarith only [kr]]
    by_contra! h
    have z : 1/2<3+n^2/((n-3)^2-3)-4 := by linarith only [base,h]
    nlinarith only [mul_lt_mul_of_pos_left z (show 0<n by linarith only [n1]),cap,large]
  obtain ⟨hR,_⟩:=SeparableLogisticNormalization.rows_scaled I hγ
  obtain ⟨D,miss⟩:=SeparableLogisticFourthPolynomialLower.hard I (k:=k) (by omega) hn hR hγ hε he rfl upper
    (by norm_num : (0:ℝ)<1/32) (by norm_num) margin η hη
  rw [show 1/(1/32:ℝ)=32 by norm_num] at miss
  exact ⟨D,fun j h=>miss j (h.trans yes)⟩

lemma lower {p : Params} (I : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (large : (10:ℝ)^6≤p.n) (base : 5≤(p.R/p.γ)^2)
    (near : (p.R/p.γ)^2≤6)
    (acc : (p.n:ℝ)*p.ε<Real.log 2) (η : ℝ) (hη : 0<η) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=4+n^2/((n-4)^2-4)
    let L:=Real.log (2/p.ε)
    let q:=max p.ε (c-C)
    let X:=L/Real.log (4/q)
    ∃ D : Instance p, ∀ j≤⌊(n+L^2+X^3)/2^64⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
  intro n c C L q X
  change (10:ℝ)^6≤n at large
  change c≤6 at near
  have np : 0<n := by linarith only [large]
  have n1 : 1≤n := by linarith only [large]
  have eu : p.ε≤1 := by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]
  have lp : 0<L := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [eu]))
  have cl : 5≤C := by
    have den : 0<(n-4)^2-4 := by nlinarith only [large,sq_nonneg (n-5)]
    have z:=(le_div_iff₀ den).mpr (show 1*((n-4)^2-4)≤n^2 by nlinarith only [large])
    dsimp only [C];linarith only [z]
  have cu : c≤10 := by linarith only [near,cl]
  let B:=⌊(n+L^2)/2^44⌋₊
  let K:=⌊(n+L^2+X^3)/2^64⌋₊
  change ∃ D : Instance p,∀ j≤K,_ at ⊢
  have cheap (yes : K≤B) : ∃ D : Instance p,∀ j≤K,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
    obtain ⟨D,miss⟩:=quadratic I hγ hε he large base cu acc η hη
    exact ⟨D,fun j hj=>miss j (hj.trans yes)⟩
  by_cases above : p.ε<c-C
  · let d:=c-C
    let a:=d/32
    have dp : 0<d := hε.trans above
    have du : d≤1 := by dsimp only [d];linarith only [near,cl]
    have eq : q=d := max_eq_right above.le
    have choices:=SeparableLogisticFifthLowerCount.cube_choice n1 hε eu dp du
    have same : X=L/Real.log (4/d) := by dsimp only [X];rw [eq]
    change ⌊(n+L^2+(L/Real.log (4/d))^3)/2^64⌋₊≤max B (⌊Real.log (1/(2*n*p.ε))/(20000*Real.log (32/d))⌋₊^3) at choices
    rw [←same] at choices
    change K≤_ at choices
    rcases le_max_iff.mp choices with yes|yes
    · exact cheap yes
    obtain ⟨hR,_⟩:=SeparableLogisticNormalization.rows_scaled I hγ
    let k:ℕ:=(p.n:ℕ)-4
    have big : 8≤(p.n:ℕ) := by
      have h : (8:ℝ)≤(p.n:ℝ) := by change (8:ℝ)≤n;linarith only [large]
      exact_mod_cast h
    have hn : 4+k=(p.n:ℕ) := by dsimp only [k];omega
    have kr : (k:ℝ)+4=n := by dsimp only [n];exact_mod_cast (show k+4=(p.n:ℕ) by omega)
    have margin : 4+((k:ℝ)+4)^2/((k:ℝ)^2-4)+32*a≤c := by
      rw [kr,show (k:ℝ)=n-4 by linarith only [kr]];dsimp only [a,d,C];linarith
    obtain ⟨D,miss⟩:=SeparableLogisticFifthPolynomialLower.hard I (k:=k) (by dsimp only [k];omega)
      hn hR hγ hε he rfl cu (show 0<a by dsimp only [a];positivity)
      (by dsimp only [a];linarith only [du]) margin η hη
    rw [show 1/a=32/d by dsimp only [a];field_simp] at miss
    exact ⟨D,fun j hj=>miss j (hj.trans yes)⟩
  · have eq : q=p.ε := max_eq_left (le_of_not_gt above)
    have z : 0<Real.log (4/p.ε) := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [eu]))
    have le : L≤Real.log (4/p.ε) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε.le)
    have xu : X≤1 := by dsimp only [X];rw [eq];exact (div_le_one z).mpr le
    have xp : 0≤X := by dsimp only [X];rw [eq];exact div_nonneg lp.le z.le
    exact cheap (Nat.floor_mono (by nlinarith only [pow_le_pow_left₀ xp xu 3,n1,sq_nonneg L]))

end LongTails.Proofs.SeparableLogisticFifthPolynomialPair
