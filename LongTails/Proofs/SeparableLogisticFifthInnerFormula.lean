import LongTails.Proofs.SeparableLogisticFifthInnerHitting
import LongTails.Proofs.SeparableLogisticFourthPolynomialLower
import LongTails.Proofs.SeparableLogisticFourthRange

namespace LongTails.Proofs.SeparableLogisticFifthInnerFormula

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticFifthInnerRate
open SeparableLogisticExecution

lemma log_scale {b q δ : ℝ} (qp : 0<q) (dp : 0<δ) (small : δ≤2^19*q) (eq : b=1/(20*δ))
    (b2 : 2≤b) : Real.log (4/q)≤27*Real.log b := by
  have bp : 0<b := by linarith only [b2]
  have den : 0<20*δ := by positivity
  have arg : 4/q≤2^26*b := by
    rw [eq,←div_eq_mul_one_div,div_le_div_iff₀ qp den]
    linarith only [small,qp]
  have l:=Real.log_le_log (by positivity : 0<4/q) arg
  rw [Real.log_mul (by norm_num) bp.ne',Real.log_pow] at l
  norm_num only [Nat.cast_ofNat] at l
  linarith only [l,Real.log_le_log zero_lt_two b2]

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (large : (10:ℝ)^6≤p.n)
    (near : (p.R/p.γ)^2≤4+(p.n:ℝ)^2/(((p.n:ℝ)-4)^2-4)+1/(100*(p.n:ℝ))) (acc : (p.n:ℝ)*p.ε≤1)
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
  let m:=min (1/2) (n*p.ε/2)
  let τ:=m/(2^26*n)
  let d:=max 0 (c-C)
  let δ:=2^18*(d+τ)
  let b:=1/(20*δ)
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
  have st : τ*(2^26*n)≤1 := by dsimp only [τ];rw [div_mul_cancel₀ _ (by positivity)];linarith only [mu]
  have dsmall : 20*δ≤1/2 := by
    apply (mul_le_mul_iff_right₀ np).mp
    dsimp only [δ];nlinarith only [dt,st,large]
  have b2 : 2≤b := (le_div_iff₀ (by positivity)).mpr (by linarith only [dsmall])
  have bl : 0<Real.log b := Real.log_pos (by linarith only [b2])
  have tiny : τ≤p.ε := by
    dsimp only [τ];rw [m_eq,div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg np.le hε.le]
  have qq : d≤q := max_le qp.le (le_max_right _ _)
  have log:=log_scale qp dp (by dsimp only [δ];nlinarith only [qq,tiny,le_max_left p.ε (c-C)] : δ≤2^19*q) rfl b2
  have eu : p.ε≤1/10 := by nlinarith only [acc,mul_le_mul_of_nonneg_right large hε.le,hε]
  let Y:=Real.log (10*n/m)
  have y : Y=L+Real.log 10 := by
    dsimp only [Y,L];rw [m_eq,←Real.log_mul (by positivity : 2/p.ε≠0) (by norm_num)]
    congr 1;field_simp
  have yy : Y≤2*L := by
    have h:=Real.log_le_log (by norm_num : (0:ℝ)<10) ((le_div_iff₀ hε).mpr (by linarith only [eu]) : (10:ℝ)≤2/p.ε)
    change Real.log 10≤L at h
    linarith only [y,h]
  have yn : 0≤Y := by linarith only [lp,y,Real.log_nonneg (by norm_num : (1:ℝ)≤10)]
  have floor : (⌊Y/Real.log b⌋₊:ℝ)≤54*X := by
    apply (Nat.floor_le (div_nonneg yn bl.le)).trans
    apply (div_le_iff₀ bl).mpr
    have eq : X*Real.log (4/q)=L := div_mul_cancel₀ _ zp.ne'
    nlinarith only [eq,mul_le_mul_of_nonneg_left log xp,yy]
  have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num : 0<(3/2:ℝ))
  norm_num at hh
  have ll:=Real.log_pos (by norm_num : (1:ℝ)<3/2)
  have peri : (⌊Y/Real.log (3/2)⌋₊:ℝ)≤6*L := by
    apply (Nat.floor_le (div_nonneg yn ll.le)).trans
    apply (div_le_iff₀ ll).mpr
    nlinarith only [yy,mul_le_mul_of_nonneg_left hh lp.le]
  have enough : count p≤K := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    unfold count
    dsimp only
    push_cast
    let r:ℝ:=⌊Y/Real.log (3/2)⌋₊
    let t:ℝ:=⌊Y/Real.log b⌋₊
    change 20*n+8*(r+1+((r+1+1)*(r+1+2)+2*(t+2)^3)+1)+2≤2^38*(n+L^2+X^3)
    have s2:=pow_le_pow_left₀ (by positivity : 0≤r+3) (by linarith only [peri] : r+3≤6*L+3) 2
    have s3:=pow_le_pow_left₀ (by positivity : 0≤t+2) (by linarith only [floor] : t+2≤54*X+2) 3
    have cv:=mul_nonneg (show 0≤54*X+2 by positivity) (sq_nonneg (54*X-2))
    nlinarith only [s2,s3,cv,sq_nonneg (L-1),peri,large,lp,sq_nonneg L,pow_nonneg xp 3,show 0≤r by positivity]
  obtain ⟨pos,hit⟩:=SeparableLogisticFifthInnerHitting.hit D hγ hε large near
  refine ⟨pos,fun s ξ=>?_⟩
  rw [execute_stopped p D (rate p) O hO]
  exact SeparableLogisticAccuracyRange.stopped_later _ _ enough hit

end LongTails.Proofs.SeparableLogisticFifthInnerFormula
