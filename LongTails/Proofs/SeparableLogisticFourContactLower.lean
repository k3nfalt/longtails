import LongTails.Proofs.SeparableLogisticFourSeedHard
import LongTails.Proofs.SeparableLogisticHotBudget

namespace LongTails.Proofs.SeparableLogisticFourContactLower

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma linear {ε c:ℝ} (ep:0<ε) (cl:8≤c) :
    let a:=min ((c-7)/64) (1/32)
    let M:=⌊Real.log (1/ε)/(2000*Real.log (1/a))⌋₊
    Real.log (2/ε)≤16000*((M:ℝ)+1) := by
  intro a M
  have lo : 1/64≤a:=le_min (by linarith only [cl]) (by norm_num)
  have hi : a≤1/32:=min_le_right _ _
  have ap:0<a:=lt_of_lt_of_le (by norm_num) lo
  have ml : 0<Real.log (1/a):=Real.log_pos ((lt_div_iff₀ ap).mpr (by linarith only [hi]))
  have d : Real.log (1/a)≤6 := by
    have l:=Real.log_le_log (by positivity : 0<1/a) ((div_le_iff₀ ap).mpr (by linarith only [lo]) : 1/a≤(2:ℝ)^6)
    rw [Real.log_pow] at l;change Real.log (1/a)≤6*Real.log 2 at l
    linarith only [l,Real.log_le_sub_one_of_pos zero_lt_two]
  have p : 0<2000*Real.log (1/a):=by positivity
  have cost : Real.log (1/ε)<((M:ℝ)+1)*(2000*Real.log (1/a)) := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have log2 := Real.log_le_sub_one_of_pos zero_lt_two
  rw [show 2/ε=2*(1/ε) by ring,Real.log_mul (by norm_num) (by positivity)]
  nlinarith only [cost,mul_le_mul_of_nonneg_left d (show 0≤(M:ℝ)+1 by positivity),Nat.cast_nonneg (α:=ℝ) M,log2]

lemma hot {ε c:ℝ} (ep:0<ε) (cl:9<c) (cu:c≤10) :
    let q:=c-9
    let s:=(1+9/c)/2
    let U:=max (c/3) (4*3^2/(1-s))
    let V:=(1/(8*ε))^(1/100:ℝ)/(1024*U)
    let m:=⌊Real.log V/(8*Real.log (2/(1-s)))⌋₊-1
    Real.log (2/ε)/Real.log (4/q)≤6000+2400*(m:ℝ) := by
  intro q s U V m
  have cp:0<c := by linarith only [cl]
  have qp:0<q:=sub_pos.mpr cl
  have qu:q≤1 := by dsimp only [q];linarith only [cu]
  have gap : 1-s=q/(2*c) := by dsimp only [s,q];field_simp;ring
  have sp:0<1-s := gap ▸ div_pos qp (by positivity)
  have hU : U=72*c/q := by
    dsimp only [U];rw [gap,div_div_eq_mul_div,max_eq_right]
    · ring
    · apply (le_div_iff₀ qp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left qu cp.le,cp]
  have up:0<U:=hU ▸ div_pos (by positivity) qp
  let G:=Real.log (4/q)
  have gp:0<G:=Real.log_pos ((lt_div_iff₀ qp).mpr (by linarith only [qu]))
  have lg4 : Real.log 4≤G:=Real.log_le_log (by norm_num) ((le_div_iff₀ qp).mpr (by linarith only [qu]))
  have denom : Real.log (2/(1-s))≤3*G := by
    have eq:2/(1-s)=c*(4/q) := by rw [gap,div_div_eq_mul_div];ring
    rw [eq,Real.log_mul cp.ne' (by positivity)]
    have a:=Real.log_le_log cp (by norm_num at cu ⊢;linarith only [cu] : c≤(4:ℝ)^2)
    rw [Real.log_pow] at a
    change Real.log c≤2*Real.log 4 at a
    change Real.log c+G≤_;linarith only [a,lg4]
  have dd:0<Real.log (2/(1-s)):= Real.log_pos ((lt_div_iff₀ sp).mpr (by
    rw [gap,one_mul];apply (div_lt_iff₀ (by positivity)).mpr;linarith only [qu,cl]))
  have denU : Real.log (1024*U)≤11*G := by
    have eq:1024*U=(18432*c)*(4/q) := by rw [hU];ring
    rw [eq,Real.log_mul (by positivity) (by positivity)]
    have a:=Real.log_le_log (by positivity : 0<18432*c) (by linarith only [cu] : 18432*c≤(4:ℝ)^10)
    rw [Real.log_pow] at a
    change Real.log (18432*c)≤10*Real.log 4 at a
    change Real.log _+G≤_;linarith only [a,lg4]
  have num : Real.log (2/ε)/100-12*G≤Real.log V := by
    dsimp only [V]
    conv_rhs => rw [Real.log_div (by positivity) (by positivity),Real.log_rpow (by positivity),
      show 1/(8*ε)=(2/ε)/16 by ring,Real.log_div (by positivity) (by norm_num),
      show (16:ℝ)=4^2 by norm_num,Real.log_pow]
    change _≤(1/100)*(Real.log (2/ε)-2*Real.log 4)-Real.log (1024*U)
    nlinarith only [denU,lg4,gp]
  let F:=⌊Real.log V/(8*Real.log (2/(1-s)))⌋₊
  have f : Real.log V<((F:ℝ)+1)*(8*Real.log (2/(1-s))) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have dur : (F:ℝ)≤(m:ℝ)+1 := by exact_mod_cast (show F≤m+1 by dsimp only [m,F];omega)
  apply (div_le_iff₀ gp).mpr
  nlinarith only [num,f,mul_le_mul_of_nonneg_left denom (show 0≤(F:ℝ)+1 by positivity),mul_le_mul_of_nonneg_right dur gp.le]

lemma square {p:Params} (ep:0<p.ε) (eu:p.ε≤1) (hn:(p.n:ℕ)=4) (cu:(p.R/p.γ)^2≤10) :
    let c:=(p.R/p.γ)^2
    let L:=Real.log (2/p.ε)
    let X:=L/Real.log (4/max p.ε (c-9))
    X^2≤2^28*((SeparableLogisticHotBudget.term p 3 1:ℝ)+1) := by
  intro c L X
  let M:=SeparableLogisticHotBudget.term p 3 1
  have zero : 0≤(M:ℝ):=Nat.cast_nonneg _
  have lp : 0≤L := Real.log_nonneg ((le_div_iff₀ ep).mpr (by linarith only [eu]))
  have xp : 0≤X:=div_nonneg lp (Real.log_nonneg ((le_div_iff₀ (ep.trans_le (le_max_left _ _))).mpr
    (by have h:max p.ε (c-9)≤1:=max_le eu (by change c≤10 at cu;linarith only [cu]);linarith only [h])))
  by_cases h:c-9≤p.ε
  · have low : L≤Real.log (4/p.ε) := Real.log_le_log (div_pos (by norm_num) ep) (div_le_div_of_nonneg_right (by norm_num) ep.le)
    have pos:0<Real.log (4/p.ε):=Real.log_pos ((lt_div_iff₀ ep).mpr (by linarith only [eu]))
    have cap:X≤1 := by dsimp only [X];rw [max_eq_left h,div_le_one pos];exact low
    nlinarith only [pow_le_pow_left₀ xp cap 2,zero]
  · have warm:9<c:=by linarith only [ep,lt_of_not_ge h]
    have xeq : X=L/Real.log (4/(c-9)):=by dsimp only [X];rw [max_eq_right (le_of_not_ge h)]
    let s:=(1+9/c)/2
    let U:=max (c/3) (4*3^2/(1-s))
    let V:=(1/(8*p.ε))^(1/100:ℝ)/(1024*U)
    let m:=⌊Real.log V/(8*Real.log (2/(1-s)))⌋₊-1
    have cost:=hot ep warm cu
    change L/Real.log (4/(c-9))≤6000+2400*(m:ℝ) at cost
    have n4:(p.n:ℝ)=4:=by exact_mod_cast hn
    have root : Real.sqrt (4:ℝ)=2 := by norm_num
    have eq : M=m^2 := by
      unfold M SeparableLogisticHotBudget.term
      dsimp only
      rw [n4]
      norm_num [root,show (⌈(1:ℝ)⌉₊:ℕ)=1 by norm_num]
      change (if (9:ℝ)<c then _ else 0)=_
      rw [ite_eq_left warm]
      dsimp only [m,V,U,s]
      dsimp only [c]
      norm_num [one_div,mul_inv_rev,mul_comm]
    change X^2≤2^28*((M:ℝ)+1)
    rw [eq,Nat.cast_pow]
    nlinarith only [pow_le_pow_left₀ xp (xeq ▸ cost) 2,sq_nonneg (2400*(m:ℝ)-6000),sq_nonneg (m:ℝ)]

lemma hard {p:Params} (P:Instance p) (hR:0<p.R) (hγ:0<p.γ) (ep:0<p.ε) (he:p.ε<Real.log 2)
    (hn:(p.n:ℕ)=4) (cl:8≤(p.R/p.γ)^2) (cu:(p.R/p.γ)^2≤10) (η:ℝ) (ηp:0<η) (j:ℕ) :
    let L:=Real.log (2/p.ε)
    let X:=L/Real.log (4/max p.ε ((p.R/p.γ)^2-9))
    j≤⌊(L+X^2)/2^30⌋₊ → ∃D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
  intro L X bound
  let c:=(p.R/p.γ)^2
  let a:=min ((c-7)/64) (1/32)
  let A:=⌊Real.log (1/p.ε)/(2000*Real.log (1/a))⌋₊
  let B:=SeparableLogisticHotBudget.term p 3 1
  have lin:=linear ep cl
  change L≤16000*((A:ℝ)+1) at lin
  have sq:=square ep (by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]) hn cu
  change X^2≤2^28*((B:ℝ)+1) at sq
  by_cases small:j≤A
  · obtain ⟨D,miss⟩:=SeparableLogisticFourSeedHard.capped P hR hγ ep he hn (by linarith only [cl]) cu η ηp
    exact ⟨D,miss _ small⟩
  have pos:0<j := by omega
  apply SeparableLogisticHotBudget.scale (r:=3) (k:=1) (by decide) (by decide) (by omega) hR hγ ep he η ηp j pos
  by_contra! no
  have aj : (A:ℝ)+1≤j:=by exact_mod_cast (show A+1≤j by omega)
  have bj : (B:ℝ)+1≤j:=by exact_mod_cast (show B+1≤j by change B<j at no;omega)
  have floor:=Nat.floor_le (show 0≤(L+X^2)/2^30 from
    (by norm_num : (0:ℝ)≤1).trans (Nat.floor_pos.mp (pos.trans_le bound)))
  have l: (j:ℝ)≤(L+X^2)/2^30 := (Nat.cast_le.mpr bound).trans floor
  nlinarith only [aj,bj,lin,sq,l,(Nat.cast_pos (α:=ℝ)).mpr pos]

end LongTails.Proofs.SeparableLogisticFourContactLower
