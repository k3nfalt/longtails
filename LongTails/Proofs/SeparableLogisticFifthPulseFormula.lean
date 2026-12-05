import LongTails.Proofs.SeparableLogisticFifthPulseHitting
import LongTails.Proofs.SeparableLogisticFourthPolynomialFormula

namespace LongTails.Proofs.SeparableLogisticFifthPulseFormula

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticFifthPulseRate
open SeparableLogisticExecution

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (large : (10:ℝ)^6≤p.n)
    (past : 4+(p.n:ℝ)^2/(((p.n:ℝ)-4)^2-4)+1/(100*(p.n:ℝ))≤(p.R/p.γ)^2)
    (near : (p.R/p.γ)^2≤5+1/256) (acc : (p.n:ℝ)*p.ε≤1)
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
  let e:=m/(4096*n)
  let d:=max 0 (c-5)+16*m/(4096*n)
  let b:=1+1/(128*d)
  let X:=L/Real.log (4/q)
  have np : 0<n := by change (10:ℝ)^6≤n at large;linarith only [large]
  change (10:ℝ)^6≤n at large
  change C+1/(100*n)≤c at past
  change c≤5+1/256 at near
  change n*p.ε≤1 at acc
  have eu : p.ε≤1/10 := by nlinarith only [acc,mul_le_mul_of_nonneg_right large hε.le,hε]
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have me : m=n*p.ε/2 := min_eq_right (by linarith only [acc])
  have ee : e=p.ε/8192 := by dsimp only [e];rw [me];field_simp;ring
  have qp : 0<q := hε.trans_le (le_max_left _ _)
  have pos : 0<(n-4)^2-4 := by nlinarith only [large,sq_nonneg (n-5)]
  have low : 5≤C := by
    dsimp only [C];have z:=(le_div_iff₀ pos).mpr (show 1*((n-4)^2-4)≤n^2 by nlinarith only [large]);linarith only [z]
  have cap : n*(C-5)≤9 := by
    have v:=div_mul_cancel₀ (n^2) pos.ne'
    have w:=mul_nonneg (show 0≤n-100 by linarith only [large]) (show 0≤n-100 by linarith only [large])
    apply (mul_le_mul_iff_left₀ pos).mp
    dsimp only [C]
    nlinarith only [congrArg (fun z:ℝ=>n*z) v,w,large]
  have qu : q≤1 := max_le (by linarith only [eu]) (by linarith only [near,low])
  have cc : 0≤c-5 := by linarith only [past,low,show 0<1/(100*n) by positivity]
  have dn : d=c-5+p.ε/512 := by dsimp only [d];rw [max_eq_right cc,me];field_simp;ring
  have dp : 0<d := by linarith only [dn,cc,hε]
  have du : d≤1/128 := by linarith only [dn,near,eu]
  have inverse : 1/(100*n)≤q := (show 1/(100*n)≤c-C by linarith only [past]).trans (le_max_right _ _)
  have scale:=(div_le_iff₀ (by positivity)).mp inverse
  have offset : C-5≤900*q := by
    apply (mul_le_mul_iff_right₀ np).mp
    nlinarith only [scale,cap]
  have dq : d≤902*q := by linarith only [dn,offset,le_max_left p.ε (c-C),le_max_right p.ε (c-C),qp]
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
    change 20*n+8*((⌊Y/Real.log (3/2)⌋₊:ℝ)+1+32*(((⌊Y/Real.log (3/2)⌋₊:ℝ)+1+5)^2+((⌊Y/Real.log b⌋₊:ℝ)+1+5)^3)+2)+2≤2^38*(n+L^2+X^3)
    let r:ℝ:=⌊Y/Real.log (3/2)⌋₊
    let t:ℝ:=⌊Y/Real.log b⌋₊
    have s2:=pow_le_pow_left₀ (by positivity : 0≤r+6) (by linarith only [peri] : r+6≤6*L+6) 2
    have s3:=pow_le_pow_left₀ (by positivity : 0≤t+6) (by linarith only [floor] : t+6≤48*X+6) 3
    have cv:=mul_nonneg (show 0≤(48*X+6) by positivity) (sq_nonneg (48*X-6))
    change 20*n+8*(r+1+32*((r+1+5)^2+(t+1+5)^3)+2)+2≤_
    nlinarith only [s2,s3,cv,sq_nonneg (L-1),peri,large,lp,sq_nonneg L,pow_nonneg xp 3]
  obtain ⟨pos,hit⟩:=SeparableLogisticFifthPulseHitting.hit D hγ hε near
  refine ⟨pos,fun s ξ=>?_⟩
  rw [execute_stopped p D (rate p) O hO]
  exact SeparableLogisticAccuracyRange.stopped_later _ _ enough hit

end LongTails.Proofs.SeparableLogisticFifthPulseFormula
