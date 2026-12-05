import LongTails.Proofs.SeparableLogisticFourthPolynomialPair
import LongTails.Proofs.SeparableLogisticFifthPolynomialLower

namespace LongTails.Proofs.SeparableLogisticFifthLowerCount

open SeparableLogisticFourthPolynomialPair

lemma log_cube {n : ℝ} (hn : 1≤n) : Real.log (4*n)^3≤108*n := by
  have p : 0<4*n := by linarith only [hn]
  let t:=Real.log (4*n)/3
  have tp : 0≤t := div_nonneg (Real.log_nonneg (by linarith only [hn])) (by norm_num)
  have cmp : t≤Real.exp t := by linarith only [Real.add_one_le_exp t]
  have e : (Real.exp t)^3=4*n := by
    rw [←Real.exp_nat_mul];norm_num;dsimp only [t];rw [show 3*(Real.log (4*n)/3)=Real.log (4*n) by ring,Real.exp_log p]
  have v:=pow_le_pow_left₀ tp cmp 3
  dsimp only [t] at v e
  nlinarith only [v,e]

lemma cube_choice {n ε d : ℝ} (nl : 1≤n) (ep : 0<ε) (eu : ε≤1) (dp : 0<d) (du : d≤1) :
    let L:=Real.log (2/ε)
    let X:=L/Real.log (4/d)
    let M:=⌊Real.log (1/(2*n*ε))/(20000*Real.log (32/d))⌋₊
    ⌊(n+L^2+X^3)/2^64⌋₊ ≤ max ⌊(n+L^2)/2^44⌋₊ (M^3) := by
  intro L X M
  let B:=max ⌊(n+L^2)/2^44⌋₊ (M^3)
  have np : 0<n := by linarith only [nl]
  have lp : 0<L := Real.log_pos ((lt_div_iff₀ ep).mpr (by linarith only [eu]))
  let z:=Real.log (4/d)
  have four : 4≤4/d := (le_div_iff₀ dp).mpr (by linarith only [du])
  have z1 : 1≤z := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [four,Real.exp_one_lt_d9])
  have zp : 0<z := by linarith only [z1]
  have xp : 0≤X := div_nonneg lp.le zp.le
  have zz : Real.log (32/d)≤3*z := by
    rw [show 32/d=2^3*(4/d) by ring,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    have h:=Real.log_le_log zero_lt_two (by linarith only [four] : 2≤4/d)
    have h2:=Real.log_le_log (by norm_num : (0:ℝ)<4) four
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h2
    dsimp only [z];norm_num at h2 ⊢;linarith only [h2,h]
  have z32 : 0<Real.log (32/d) := Real.log_pos ((lt_div_iff₀ dp).mpr (by linarith only [du]))
  have time:=Nat.lt_floor_add_one (Real.log (1/(2*n*ε))/(20000*Real.log (32/d)))
  change _<(M:ℝ)+1 at time
  have wave:=(div_lt_iff₀ (by positivity)).mp time
  have ident : L=Real.log (1/(2*n*ε))+Real.log (4*n) := by
    dsimp only [L];rw [←Real.log_mul (by positivity) (by positivity)];congr 1;field_simp;ring
  have logn : 0≤Real.log (4*n) := Real.log_nonneg (by linarith only [nl])
  have xmax : X≤60000*((M:ℝ)+1)+Real.log (4*n) := by
    apply (div_le_iff₀ zp).mpr
    nlinarith only [wave,mul_le_mul_of_nonneg_left zz (show 0≤20000*((M:ℝ)+1) by positivity),
      mul_le_mul_of_nonneg_left z1 logn,ident]
  have xx : X^3≤(8:ℝ)*60000^3*((M:ℝ)+1)^3+864*n := by
    rcases le_total (60000*((M:ℝ)+1)) (Real.log (4*n)) with h|h
    · have z:=pow_le_pow_left₀ xp (by linarith only [xmax,h] : X≤2*Real.log (4*n)) 3
      nlinarith only [z,log_cube nl,pow_nonneg (show 0≤(M:ℝ)+1 by positivity) 3]
    · have z:=pow_le_pow_left₀ xp (by linarith only [xmax,h] : X≤2*(60000*((M:ℝ)+1))) 3
      nlinarith only [z,nl]
  have bit : ((M:ℝ)+1)^3≤4*((M:ℝ)^3+1) := by
    nlinarith only [mul_nonneg (sq_nonneg ((M:ℝ)-1)) (show 0≤(M:ℝ)+1 by positivity)]
  have hM : (M:ℝ)^3≤B := by exact_mod_cast (show M^3≤B from le_max_right _ _)
  have old : (⌊(n+L^2)/2^44⌋₊:ℝ)≤B := Nat.cast_le.mpr (le_max_left _ _)
  have prev:=Nat.lt_floor_add_one ((n+L^2)/2^44)
  apply Nat.le_of_lt_succ
  apply Nat.floor_lt (by positivity) |>.mpr
  change _<((B+1:ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith only [xx,bit,hM,old,prev,sq_nonneg L,nl,Nat.cast_nonneg B (α:=ℝ)]

end LongTails.Proofs.SeparableLogisticFifthLowerCount
