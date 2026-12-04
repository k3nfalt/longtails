import LongTails.Proofs.SeparableLogisticLevelHitting
import LongTails.Proofs.SeparableLogisticLevelPrice
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticLevelFormula

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticLevelRate

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (acc : (p.n:ℝ)*p.ε≤1)
    (r : ℕ) (near : (p.R/p.γ)^2≤(r:ℝ)+4+1/256)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let Y:=Real.log (4*(c+1)/p.ε)
    let q:=max p.ε (c-((r:ℝ)+4))
    let X:=Y/Real.log (4/q)
    let P:=(⌊2*Y⌋₊+⌊11*X⌋₊+r+3).choose r
    let Q:=(⌊11*X⌋₊+1+r).choose r
    let N:=⌈8*(c+1)*n+8*(1+Real.log (4*(c+1)))*
      ((1+3*Y)*(P:ℝ)+((11*X+5)*(11*X+1)+2+3*Y)*(Q:ℝ))⌉₊
    0<rate p r ∧ ∀ (s : (gd p (rate p r)).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p (rate p r)) (fun _=>N) s ξ)≤p.ε := by
  intro n c Y q X P Q N
  let m:=min (1/2) (n*p.ε/2)
  let e:=m/(4096*n*((r:ℝ)+9))
  let d:=max 0 (c-((r:ℝ)+4))+((r:ℝ)+9)*e
  let b:=1+1/(128*d)
  let U:=2*(c+1)*n
  let y:=Real.log (U/m)
  let K:=⌊y/Real.log 2⌋₊+1
  let J:=⌊y/Real.log b⌋₊+1
  let I:=⌊Real.log (4*(c+1))/Real.log 2⌋₊+1
  have n1 : 1≤n := by dsimp only [n];exact_mod_cast p.n.pos
  have np : 0<n := zero_lt_one.trans_le n1
  have rn : 0≤(r:ℝ) := Nat.cast_nonneg _
  have r9 : 0<(r:ℝ)+9 := by linarith only [rn]
  have cp : 0≤c := sq_nonneg _
  change n*p.ε≤1 at acc
  change c≤(r:ℝ)+4+1/256 at near
  have eu : p.ε≤1 := by nlinarith only [acc,mul_le_mul_of_nonneg_right n1 hε.le]
  have me : m=n*p.ε/2 := min_eq_right (by linarith only [acc])
  have mp : 0<m := by rw [me];positivity
  have qn : 0<q := hε.trans_le (le_max_left _ _)
  have qu : q≤1 := max_le eu (by linarith only [near])
  have tol : ((r:ℝ)+9)*e=p.ε/8192 := by dsimp only [e];rw [me];field_simp;ring
  have dp : 0<d := by dsimp only [d];rw [tol];linarith only [le_max_left 0 (c-((r:ℝ)+4)),hε]
  have cap : d≤1/128 := by
    have z : max 0 (c-((r:ℝ)+4))≤1/256 := max_le (by norm_num) (by linarith only [near])
    dsimp only [d];rw [tol];linarith only [z,eu]
  have dq : d≤2*q := by
    dsimp only [d];rw [tol]
    have z : max 0 (c-((r:ℝ)+4))≤q := max_le qn.le (le_max_right _ _)
    linarith only [z,le_max_left p.ε (c-((r:ℝ)+4)),qn.le]
  have b2 : 2≤b := by
    have inv : 1≤1/(128*d) := (le_div_iff₀ (by positivity)).mpr (by linarith only [cap])
    dsimp only [b];linarith only [inv]
  have comp : b≤1/(16*d) := by
    dsimp only [b];apply (le_div_iff₀ (by positivity)).mpr
    have eq : (1+1/(128*d))*(16*d)=16*d+1/8 := by field_simp;ring
    linarith only [eq,cap]
  have bp : 0<b := by linarith only [b2]
  have bl : 0<Real.log b := Real.log_pos (by linarith only [b2])
  have ratio : 4/q≤2^10*b := by
    have a : 4/q≤2^10*(1/(128*d)) := by
      rw [←div_eq_mul_one_div,div_le_div_iff₀ qn (by positivity)]
      linarith only [dq]
    dsimp only [b];linarith only [a]
  have z1 : 1≤Real.log (4/q) := (Real.le_log_iff_exp_le (by positivity)).mpr (by
    apply (le_div_iff₀ qn).mpr
    nlinarith only [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le qn.le,qu])
  have zpos : 0<Real.log (4/q) := by linarith only [z1]
  have relate : Real.log (4/q)≤11*Real.log b := by
    have z:=Real.log_le_log (by positivity : 0<4/q) ratio
    rw [Real.log_mul (by norm_num) bp.ne',Real.log_pow] at z
    norm_num only [Nat.cast_ofNat] at z
    linarith only [z,Real.log_le_log zero_lt_two b2]
  have yEq : y=Y := by dsimp only [y,Y,U];rw [me];congr 1;field_simp;ring
  have yp : 0≤Y := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [cp,eu]))
  have yn : 0≤y := yEq ▸ yp
  have u3 := Real.one_sub_inv_le_log_of_pos (by norm_num : 0<(3/2:ℝ))
  have u2 := Real.one_sub_inv_le_log_of_pos (by norm_num : 0<(2:ℝ))
  norm_num at u2 u3
  have a3 : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have dd:=Real.log_le_log bp comp
  have b16 : 0<Real.log (1/(16*d)) := bl.trans_le dd
  have ratioY : y/Real.log b≤11*(Y/Real.log (4/q)) := by
    apply (div_le_iff₀ bl).mpr
    have eq:=div_mul_cancel₀ Y zpos.ne'
    nlinarith only [mul_le_mul_of_nonneg_left relate (div_nonneg yp zpos.le),yEq,eq]
  have coeff : y/Real.log (1/(16*d))≤11*(Y/Real.log (4/q)) := (div_le_div_of_nonneg_left yn bl dd).trans ratioY
  have Xpos := div_nonneg yp zpos.le
  have lo3 : y/Real.log (3/2)≤3*Y := (div_le_iff₀ a3).mpr (by nlinarith only [mul_le_mul_of_nonneg_right u3 yp,yEq])
  have hi2 : y/Real.log 2≤2*Y := (div_le_iff₀ (Real.log_pos one_lt_two)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right u2 yp,yEq])
  let W:=⌊y/Real.log (1/(16*d))⌋₊+1
  have kle : K≤⌊2*Y⌋₊+1 := Nat.add_le_add_right (Nat.floor_le_floor hi2) 1
  have wle : W≤⌊11*X⌋₊+1 := Nat.add_le_add_right (Nat.floor_le_floor coeff) 1
  have jle : ((J+4:ℕ):ℝ)≤11*X+5 := by
    dsimp only [J];push_cast
    linarith only [Nat.floor_le (div_nonneg yn bl.le),ratioY]
  have pP : (((K+W+r+1).choose r:ℕ):ℝ)≤(P:ℝ) := by
    exact_mod_cast Nat.choose_le_choose r (show K+W+r+1≤⌊2*Y⌋₊+⌊11*X⌋₊+r+3 by omega)
  have qQ : (((W+r).choose r:ℕ):ℝ)≤(Q:ℝ) := by
    exact_mod_cast Nat.choose_le_choose r (show W+r≤⌊11*X⌋₊+1+r by omega)
  have an : 0≤y/Real.log (3/2) := div_nonneg yn a3.le
  have bn : 0≤y/Real.log (1/(16*d)) := div_nonneg yn b16.le
  let C:=cost K J (y/Real.log (3/2)) (y/Real.log (1/(16*d))) r W
  have price : 1+C≤_ := SeparableLogisticLevelPrice.bound (J:=K) (K:=J) an bn r W
  have cn : 0≤C := SeparableLogisticLevelWindow.cost_nonneg an bn r W
  have P1 : (1:ℝ)≤(P:ℝ) := by exact_mod_cast Nat.choose_pos (show r≤⌊2*Y⌋₊+⌊11*X⌋₊+r+3 by omega)
  have Q0 : (0:ℝ)≤(Q:ℝ) := Nat.cast_nonneg _
  let S:ℝ:=(1+3*Y)*(P:ℝ)+((11*X+5)*(11*X+1)+2+3*Y)*(Q:ℝ)
  have xn : 0≤X := Xpos
  have t1 : 2*(1+y/Real.log (3/2))*(((K+W+r+1).choose r:ℕ):ℝ)≤2*(1+3*Y)*(P:ℝ) :=
    mul_le_mul (by linarith only [lo3]) pP (Nat.cast_nonneg _) (by positivity)
  have inner : ((J+4:ℕ):ℝ)*(1+y/Real.log (1/(16*d)))≤(11*X+5)*(11*X+1) :=
    mul_le_mul jle (by linarith only [coeff]) (by positivity) (by positivity)
  have t2 : (((J+4:ℕ):ℝ)*(1+y/Real.log (1/(16*d)))+2+y/Real.log (3/2))*(((W+r).choose r:ℕ):ℝ)
      ≤((11*X+5)*(11*X+1)+2+3*Y)*(Q:ℝ) :=
    mul_le_mul (by linarith only [inner,lo3]) qQ (Nat.cast_nonneg _) (by positivity)
  have sC : 1+C≤2*S := by
    have q0 : 0≤((11*X+5)*(11*X+1)+2+3*Y)*(Q:ℝ) := by positivity
    dsimp only [S];linarith only [price,t1,t2,q0]
  have S1 : 1≤S := by
    have q0 : 0≤((11*X+5)*(11*X+1)+2+3*Y)*(Q:ℝ) := by positivity
    dsimp only [S];nlinarith only [P1,yp,q0]
  have ceil : (⌈C⌉₊:ℝ)+1≤3*S := by linarith only [Nat.ceil_lt_add_one cn,sC,S1]
  let w:=Real.log (4*(c+1))
  have wp : 0≤w := Real.log_nonneg (by linarith only [cp])
  have countI : (I:ℝ)≤2*w+1 := by
    dsimp only [I];push_cast
    change (⌊w/Real.log 2⌋₊:ℝ)+1≤_
    have lo : w/Real.log 2≤2*w := (div_le_iff₀ (Real.log_pos one_lt_two)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right u2 wp])
    linarith only [lo,Nat.floor_le (div_nonneg wp (Real.log_nonneg one_le_two))]
  have endN : count p r≤N := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    change ((⌈2*U⌉₊+I*(⌈C⌉₊+1)+4:ℕ):ℝ)≤8*(c+1)*n+8*(1+w)*S
    push_cast
    have un : 0≤2*U := by dsimp only [U];positivity
    have cut:=Nat.ceil_lt_add_one un
    have prod:=mul_le_mul countI ceil (by positivity) (by linarith only [wp])
    have ws:=mul_nonneg wp (show 0≤S by linarith only [S1])
    have cnn:=mul_nonneg cp np.le
    dsimp only [U] at cut ⊢
    nlinarith only [prod,cut,S1,ws,cnn,np]
  obtain ⟨pos,hit⟩:=SeparableLogisticLevelHitting.hit D hγ hε r near
  refine ⟨pos,fun s ξ=>?_⟩
  rw [execute_stopped p D (rate p r) O hO]
  exact SeparableLogisticAccuracyRange.stopped_later _ _ endN hit

end LongTails.Proofs.SeparableLogisticLevelFormula
