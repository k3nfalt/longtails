import LongTails.Proofs.SeparableLogisticFourthPulseHitting
import LongTails.Proofs.SeparableLogisticFourthPolynomialFormula

namespace LongTails.Proofs.SeparableLogisticFourthPulseFormula

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticFourthPulseRate
open SeparableLogisticExecution

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (large : (10:ℝ)^6≤p.n)
    (past : 3+(p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)+1/(100*(p.n:ℝ))≤(p.R/p.γ)^2)
    (near : (p.R/p.γ)^2≤4+1/256) (acc : (p.n:ℝ)*p.ε≤1)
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
  let e:=m/(1024*n)
  let d:=max 0 (c-4)+e
  let b:=1+1/(128*d)
  let X:=L/Real.log (4/q)
  have np : 0<n := by change (10:ℝ)^6≤n at large;linarith only [large]
  change (10:ℝ)^6≤n at large
  change C+1/(100*n)≤c at past
  change c≤4+1/256 at near
  change n*p.ε≤1 at acc
  have eu : p.ε≤1/10 := by nlinarith only [acc,mul_le_mul_of_nonneg_right large hε.le,hε]
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have me : m=n*p.ε/2 := min_eq_right (by linarith only [acc])
  have ee : e=p.ε/2048 := by dsimp only [e];rw [me];field_simp;ring
  have qp : 0<q := hε.trans_le (le_max_left _ _)
  have shape:=SeparableLogisticFourthReturn.shape large
  have cap:=shape.2.2
  change n*(C-4)≤601/100 at cap
  have low : 4≤C := by
    have pos : 0<(n-3)^2-3 := by nlinarith only [large,sq_nonneg (n-4)]
    have hh : 1≤n^2/((n-3)^2-3) := (le_div_iff₀ pos).mpr (by nlinarith only [large])
    dsimp only [C];linarith only [hh]
  have qu : q≤1 := max_le (by linarith only [eu]) (by linarith only [near,low])
  have cc : 0≤c-4 := by linarith only [past,low,show 0<1/(100*n) by positivity]
  have dn : d=c-4+p.ε/2048 := by dsimp only [d];rw [max_eq_right cc,ee]
  have dp : 0<d := by linarith only [dn,cc,hε]
  have du : d≤1/128 := by linarith only [dn,near,eu]
  have inverse : 1/(100*n)≤q := (show 1/(100*n)≤c-C by linarith only [past]).trans (le_max_right _ _)
  have scale:=(div_le_iff₀ (by positivity)).mp inverse
  have offset : C-4≤601*q := by
    apply (mul_le_mul_iff_right₀ np).mp
    nlinarith only [scale,cap]
  have dq : d≤603*q := by linarith only [dn,offset,le_max_left p.ε (c-C),le_max_right p.ε (c-C),qp]
  have b2 : 2≤b := by
    have h : 1≤1/(128*d) := (le_div_iff₀ (by positivity)).mpr (by linarith only [du])
    dsimp only [b];linarith
  have bp : 0<b := by linarith only [b2]
  have ld : 4/q≤2^23*b := by
    have base : 4/q≤2^23*(1/(128*d)) := by
      rw [←div_eq_mul_one_div,div_le_div_iff₀ qp (by positivity)];linarith only [dq,qp]
    dsimp only [b];linarith only [base]
  have log:=Real.log_le_log (by positivity : 0<4/q) ld
  rw [Real.log_mul (by norm_num) bp.ne',Real.log_pow] at log
  norm_num only [Nat.cast_ofNat] at log
  have relation : Real.log (4/q)≤24*Real.log b := by linarith only [log,Real.log_le_log zero_lt_two b2]
  have zpos:=Real.log_pos ((lt_div_iff₀ qp).mpr (by linarith only [qu]) : 1<4/q)
  have bl:=Real.log_pos (show 1<b by linarith only [b2])
  have lp : 0<L := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [eu]))
  have xp : 0≤X := div_nonneg lp.le zpos.le
  let Y:=Real.log (10*n/m)
  have y : Y=L+Real.log 10 := by
    dsimp only [Y,L];rw [me,←Real.log_mul (by positivity : 2/p.ε≠0) (by norm_num)]
    congr 1;field_simp
  have yy : Y≤2*L := by
    have h:=Real.log_le_log (by norm_num : (0:ℝ)<10) ((le_div_iff₀ hε).mpr (by linarith only [eu]) : (10:ℝ)≤2/p.ε)
    change Real.log 10≤L at h
    linarith only [y,h]
  have yn : 0≤Y := by linarith only [lp,y,Real.log_nonneg (by norm_num : (1:ℝ)≤10)]
  have floor : (⌊Y/Real.log b⌋₊:ℝ)≤48*X := by
    apply (Nat.floor_le (div_nonneg yn bl.le)).trans
    apply (div_le_iff₀ bl).mpr
    have eq : X*Real.log (4/q)=L := div_mul_cancel₀ _ zpos.ne'
    nlinarith only [eq,mul_le_mul_of_nonneg_left relation xp,yy]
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
    change 20*n+8*(2*((⌊Y/Real.log (3/2)⌋₊:ℝ)+1)+((⌊Y/Real.log b⌋₊:ℝ)+1+5)^2+4)+2≤2^19*(n+L+X^2)
    have sq:=pow_le_pow_left₀ (by positivity : 0≤(⌊Y/Real.log b⌋₊:ℝ)+1+5) (by linarith only [floor] : (⌊Y/Real.log b⌋₊:ℝ)+1+5≤48*X+6) 2
    nlinarith only [sq,peri,sq_nonneg (X-1),large,lp]
  obtain ⟨pos,hit⟩:=SeparableLogisticFourthPulseHitting.hit D hγ hε near
  refine ⟨pos,fun s ξ=>?_⟩
  rw [execute_stopped p D (rate p) O hO]
  exact SeparableLogisticAccuracyRange.stopped_later _ _ enough hit

end LongTails.Proofs.SeparableLogisticFourthPulseFormula
