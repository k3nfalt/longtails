import LongTails.Proofs.SeparableLogisticFourthPolynomialHitting
import LongTails.Proofs.SeparableLogisticFourthPolynomialLower
import LongTails.Proofs.SeparableLogisticFourthRange

namespace LongTails.Proofs.SeparableLogisticFourthPolynomialFormula

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticFourthPolynomialRate
open SeparableLogisticExecution

lemma log_scale {b q δ : ℝ} (qp : 0<q) (dp : 0<δ) (small : δ≤2^17*q) (eq : b=1/(16*δ))
    (b2 : 2≤b) : Real.log (4/q)≤24*Real.log b := by
  have bp : 0<b := by linarith only [b2]
  have den : 0<16*δ := by positivity
  have arg : 4/q≤2^23*b := by
    rw [eq,←div_eq_mul_one_div,div_le_div_iff₀ qp den]
    linarith only [small]
  have l:=Real.log_le_log (by positivity : 0<4/q) arg
  rw [Real.log_mul (by norm_num) bp.ne',Real.log_pow] at l
  norm_num only [Nat.cast_ofNat] at l
  linarith only [l,Real.log_le_log zero_lt_two b2]

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (large : (10:ℝ)^6≤p.n)
    (near : (p.R/p.γ)^2≤3+(p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)+1/(100*(p.n:ℝ))) (acc : (p.n:ℝ)*p.ε≤1)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=3+n^2/((n-3)^2-3)
    let q:=max p.ε (c-C)
    let L:=Real.log (2/p.ε)
    let K:=⌈2^19*(n+L+(L/Real.log (4/q))^2)⌉₊
    0<rate p ∧ ∀ (s : (gd p (rate p)).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p (rate p)) (fun _=>K) s ξ)≤p.ε := by
  intro n c C q L K
  let m:=min (1/2) (n*p.ε/2)
  let τ:=m/(2^22*n)
  let d:=max 0 (c-C)
  let δ:=65536*(d+τ)
  let b:=1/(16*δ)
  let X:=L/Real.log (4/q)
  change (10:ℝ)^6≤n at large
  change c≤C+1/(100*n) at near
  change n*p.ε≤1 at acc
  have np : 0<n := by linarith only [large]
  have n1 : 1≤n := by linarith only [large]
  have ee : p.ε≤1 := by nlinarith only [acc,mul_le_mul_of_nonneg_right n1 hε.le]
  have m_eq : m=n*p.ε/2 := min_eq_right (by linarith only [acc])
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have mu : m≤1/2 := min_le_left _ _
  have dn : 0≤d := le_max_left _ _
  have du : d≤1/(100*n) := max_le (by positivity) (by linarith only [near])
  have qp : 0<q := hε.trans_le (le_max_left _ _)
  have qu : q≤1 := max_le ee (by
    have sm : 1/(100*n)≤1 := (div_le_one (by positivity)).mpr (by linarith only [large])
    linarith only [near,sm])
  have zp : 0<Real.log (4/q) := Real.log_pos ((lt_div_iff₀ qp).mpr (by linarith only [qu]))
  have lp : 0<L := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [ee]))
  have xp : 0≤X := div_nonneg lp.le zp.le
  have tp : 0<τ := by dsimp only [τ];positivity
  have dp : 0<δ := by dsimp only [δ];linarith only [dn,tp]
  have dt:=(le_div_iff₀ (by positivity)).mp du
  have st : τ*(2^22*n)≤1 := by dsimp only [τ];rw [div_mul_cancel₀ _ (by positivity)];linarith only [mu]
  have dsmall : 16*δ≤1/2 := by
    apply (mul_le_mul_iff_right₀ np).mp
    dsimp only [δ];nlinarith only [dt,st,large]
  have b2 : 2≤b := (le_div_iff₀ (by positivity)).mpr (by linarith only [dsmall])
  have bl : 0<Real.log b := Real.log_pos (by linarith only [b2])
  have tiny : τ≤p.ε := by
    dsimp only [τ];rw [m_eq,div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg np.le hε.le]
  have qq : d≤q := max_le qp.le (le_max_right _ _)
  have log:=log_scale qp dp (by dsimp only [δ];nlinarith only [qq,tiny,le_max_left p.ε (c-C)] : δ≤2^17*q) rfl b2
  have numerator : Real.log (4/m)≤3*L := by
    have arg : 4/m≤(2/p.ε)*2^2 := by rw [m_eq];field_simp;nlinarith only [n1]
    have hh:=Real.log_le_log (by positivity : 0<4/m) arg
    rw [Real.log_mul (by positivity) (by norm_num),Real.log_pow] at hh
    have l2:=Real.log_le_log zero_lt_two ((le_div_iff₀ hε).mpr (by linarith only [ee]) : (2:ℝ)≤2/p.ε)
    dsimp only [L];norm_num only [Nat.cast_ofNat] at hh;linarith only [hh,l2]
  have J : (⌊Real.log (4/m)/Real.log b⌋₊:ℝ)≤72*X := by
    apply (Nat.floor_le (div_nonneg (Real.log_nonneg ((le_div_iff₀ mp).mpr (by linarith only [mu]))) bl.le)).trans
    apply (div_le_iff₀ bl).mpr
    have eq : X*Real.log (4/q)=L := div_mul_cancel₀ _ zp.ne'
    nlinarith only [numerator,eq,mul_le_mul_of_nonneg_left log xp]
  have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num : 0<(3/2:ℝ))
  norm_num at hh
  have log3 : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have offset : Real.log 10≤9 := by have h:=Real.log_le_sub_one_of_pos (by norm_num : 0<(10:ℝ));linarith only [h]
  have num : Real.log (10*n/m)=L+Real.log 10 := by
    rw [m_eq,show 10*n/(n*p.ε/2)=20/p.ε by field_simp;ring]
    dsimp only [L];rw [←Real.log_mul (by positivity) (by norm_num)];congr 1;ring
  have term : (⌊Real.log (10*n/m)/Real.log (3/2)⌋₊:ℝ)≤3*(L+9) := by
    apply (Nat.floor_le (div_nonneg (Real.log_nonneg ((le_div_iff₀ mp).mpr (by linarith only [mu,large]))) log3.le)).trans
    apply (div_le_iff₀ log3).mpr
    linarith only [num,offset,mul_le_mul_of_nonneg_right hh (show 0≤3*(L+9) by linarith only [lp])]
  have enough : count p≤K := by
    unfold count
    dsimp only
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    change 20*n+8*(_+1+2*((⌊Real.log (4/m)/Real.log b⌋₊:ℝ)+2)^2+1)+2≤2^19*(n+L+X^2)
    have square:=pow_le_pow_left₀ (by positivity : 0≤(⌊Real.log (4/m)/Real.log b⌋₊:ℝ)+2) (by linarith only [J] : (⌊Real.log (4/m)/Real.log b⌋₊:ℝ)+2≤72*X+2) 2
    nlinarith only [term,square,sq_nonneg (X-1),large,lp]
  obtain ⟨pos,hit⟩:=SeparableLogisticFourthPolynomialHitting.hit D hγ hε large near
  refine ⟨pos,fun s ξ=>?_⟩
  rw [execute_stopped p D (rate p) O hO]
  exact SeparableLogisticAccuracyRange.stopped_later _ _ enough hit

end LongTails.Proofs.SeparableLogisticFourthPolynomialFormula
