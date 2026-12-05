import LongTails.Proofs.SeparableLogisticFourthPolynomialFormula
import LongTails.Proofs.SeparableLogisticBinomialHitting
import Mathlib.Data.Nat.Choose.Bounds

namespace LongTails.Proofs.SeparableLogisticFifthBinomialFormula

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticBinomialRate
open SeparableLogisticExecution

lemma cubic (t k : ℕ) (degree : k≤3) :
    (∑ i∈Finset.range (k+1),t.choose i)≤(t+1)^3 := by
  have h:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>t.choose i)
    (Finset.range_mono (show k+1≤4 by omega)) (fun _ _ _=>Nat.zero_le _)
  apply h.trans
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right]
  nlinarith only [Nat.choose_le_pow t 2,Nat.choose_le_pow t 3]

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (large : (10:ℝ)^6≤p.n)
    (past : 5+1/256≤(p.R/p.γ)^2) (near : (p.R/p.γ)^2≤6) (acc : (p.n:ℝ)*p.ε≤1)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=4+n^2/((n-4)^2-4)
    let q:=max p.ε (c-C)
    let L:=Real.log (2/p.ε)
    let K:=⌈2^38*(n+L^2+(L/Real.log (4/q))^3)⌉₊
    0<rate p ∧ ∀ (s : (gd p (rate p)).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p (rate p)) (fun _=>K) s ξ)≤p.ε := by
  intro n c C q L K
  let X:=L/Real.log (4/q)
  change (10:ℝ)^6≤n at large
  change 5+1/256≤c at past
  change c≤6 at near
  change n*p.ε≤1 at acc
  have np : 0<n := by linarith only [large]
  have cp : 0<c := by linarith only [past]
  have pos : 0<(n-4)^2-4 := by nlinarith only [large,sq_nonneg (n-5)]
  have low : 5≤C := by
    dsimp only [C];have z:=(le_div_iff₀ pos).mpr (show 1*((n-4)^2-4)≤n^2 by nlinarith only [large]);linarith only [z]
  have cap : n*(C-5)≤9 := by
    have v:=div_mul_cancel₀ (n^2) pos.ne'
    have w:=mul_nonneg (show 0≤n-100 by linarith only [large]) (show 0≤n-100 by linarith only [large])
    apply (mul_le_mul_iff_left₀ pos).mp
    dsimp only [C]
    nlinarith only [congrArg (fun z:ℝ=>n*z) v,w,large]
  have offset : C-5≤1/512 := by
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_right h np,cap,large]
  have ql : 1/512≤q := by linarith only [past,offset,le_max_right p.ε (c-C)]
  have eu : p.ε≤1/10 := by nlinarith only [acc,mul_le_mul_of_nonneg_right large hε.le,hε]
  have qu : q≤1 := max_le (by linarith only [eu]) (by linarith only [low,near])
  have qp : 0<q := hε.trans_le (le_max_left _ _)
  have zp:=Real.log_pos ((lt_div_iff₀ qp).mpr (by linarith only [qu]) : 1<4/q)
  have lp : 0<L := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [eu]))
  have xp : 0≤X := div_nonneg lp.le zp.le
  have zz:=Real.log_le_log (by positivity : 0<4/q) ((div_le_iff₀ qp).mpr (by linarith only [ql]) : 4/q≤(2:ℝ)^11)
  rw [Real.log_pow] at zz
  norm_num only [Nat.cast_ofNat] at zz
  have lim : L≤11*X := by
    have eq : X*Real.log (4/q)=L := div_mul_cancel₀ _ zp.ne'
    nlinarith only [eq,mul_le_mul_of_nonneg_left (zz.trans (show 11*Real.log 2≤11 by linarith only [Real.log_le_sub_one_of_pos zero_lt_two])) xp]
  let t:=⌊Real.log (16*c*max n (1/p.ε))/Real.log 2⌋₊+1
  let j:=⌊Real.log (16*c)/Real.log 2⌋₊+1
  let r:=⌊c-1/(512*n*c)⌋₊-2
  have ln2:=Real.log_two_gt_d9
  have J : (j:ℝ)≤8 := by
    have cheap:=Real.log_le_log (by positivity : 0<16*c) (show 16*c≤2^7 by linarith only [near])
    rw [Real.log_pow] at cheap
    have nn:=Real.log_nonneg (by linarith only [past] : 1≤16*c)
    have h:=Nat.floor_le (div_nonneg nn (Real.log_pos one_lt_two).le)
    dsimp only [j];push_cast;norm_num only [Nat.cast_ofNat] at cheap
    have z:=(div_le_iff₀ (Real.log_pos one_lt_two)).mpr cheap
    linarith only [h,z]
  have tMax : max n (1/p.ε)=1/p.ε := max_eq_right ((le_div_iff₀ hε).mpr acc)
  have T : (t:ℝ)≤2*L+10 := by
    have a : 16*c*(1/p.ε)≤(2/p.ε)*2^6 := by field_simp;linarith only [near]
    have price:=Real.log_le_log (by positivity : 0<16*c*(1/p.ε)) a
    rw [Real.log_mul (by positivity : 2/p.ε≠0) (by norm_num),Real.log_pow] at price
    norm_num only [Nat.cast_ofNat] at price
    change _≤L+6*Real.log 2 at price
    have pos : 1≤16*c*(1/p.ε) := by rw [←div_eq_mul_one_div,le_div_iff₀ hε];linarith only [past,eu]
    have ub:=Nat.floor_le (div_nonneg (Real.log_nonneg pos) (Real.log_pos one_lt_two).le)
    have z : Real.log (16*c*(1/p.ε))/Real.log 2≤2*L+6 := (div_le_iff₀ (Real.log_pos one_lt_two)).mpr
      (by nlinarith only [price,mul_le_mul_of_nonneg_right (show 1/2≤Real.log 2 by linarith only [ln2]) lp.le])
    dsimp only [t];rw [tMax];push_cast;linarith only [ub,z]
  have degree : r≤3 := by
    have v : 0<1/(512*n*c) := by positivity
    have little : 1/(512*n*c)≤1 := (div_le_one (by positivity)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right large cp.le,past])
    have h : ⌊c-1/(512*n*c)⌋₊<6 := (Nat.floor_lt (by linarith only [little,past])).mpr (by linarith only [v,near])
    dsimp only [r];omega
  have count' : count p≤K := by
    change ⌈16*n*c⌉₊+2*j*(∑ i∈Finset.range (r+1),t.choose i)+2≤K
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    have h:=mul_le_mul_of_nonneg_left (cubic t r degree) (Nat.zero_le (2*j))
    have realh:=Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast at realh ⊢
    change _≤2^38*(n+L^2+X^3)
    have sq:=pow_le_pow_left₀ (by positivity : 0≤(t:ℝ)+1) (by linarith only [T,lim] : (t:ℝ)+1≤22*X+11) 3
    have axis:=mul_le_mul_of_nonneg_right J (pow_nonneg (show 0≤(t:ℝ)+1 by positivity) 3)
    have ceil:=Nat.ceil_lt_add_one (by positivity : 0≤16*n*c)
    have cv:=mul_nonneg (show 0≤22*X+11 by positivity) (sq_nonneg (22*X-11))
    nlinarith only [sq,axis,ceil,realh,mul_le_mul_of_nonneg_left near np.le,large,cv,sq_nonneg L,pow_nonneg xp 3]
  obtain ⟨hR,_⟩:=SeparableLogisticNormalization.rows_scaled D hγ
  obtain ⟨pp,hit⟩:=SeparableLogisticBinomialHitting.hit D hR hγ hε (by change 3≤c;linarith only [past])
  refine ⟨pp,fun s ξ=>?_⟩
  rw [execute_stopped p D (rate p) O hO]
  exact SeparableLogisticAccuracyRange.stopped_later _ _ count' hit

end LongTails.Proofs.SeparableLogisticFifthBinomialFormula
