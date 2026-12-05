import LongTails.Proofs.SeparableLogisticBoundaryLower

namespace LongTails.Proofs.SeparableLogisticThreeSampleCompact

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma scale {L ε c : ℝ} (ep : 0<ε) (hc : 33/4+1/10^6≤c) (hi : c≤10^9)
    (leq : L=Real.log (1/ε)) (large : 16384≤L) (j : ℕ) (jp : 0<j)
    (cap : (j:ℝ)≤c^2*L/2^80) :
    let a := 1-(1+(33/4)/c)/2
    let Q := (1/(6*ε))^(1/100:ℝ)
    let V := Q/(1024*max (c/2) (27/a))
    (j:ℝ)+1≤Real.log V/(4*Real.log (1/a)) := by
  intro a Q V
  have cp : 0<c := by linarith only [hc]
  have ar : a=(c-33/4)/(2*c) := by dsimp only [a];field_simp;ring
  have ap : 0<a := ar ▸ div_pos (by linarith only [hc]) (by positivity)
  have a₁ : a<1 := by rw [ar,div_lt_one (by positivity)];linarith only [hc]
  have inv : 1/a≤2^51 := by
    rw [ar,one_div_div,div_le_iff₀ (by linarith only [hc] : 0<c-33/4)]
    linarith only [hi,hc]
  have lA : 0<Real.log (1/a) := Real.log_pos ((one_lt_div ap).mpr a₁)
  have logBound : Real.log (1/a)≤51 := by
    have q := Real.log_le_log (by positivity) inv
    rw [Real.log_pow] at q;norm_num only [Nat.cast_ofNat] at q
    linarith only [Real.log_two_lt_d9,q]
  have factor : 1024*max (c/2) (27/a)≤2^67 := by
    have v : max (c/2) (27/a)≤2^57 := max_le (by linarith only [hi] : c/2≤2^57)
      (show 27/a≤2^57 by rw [show 27/a=27*(1/a) by ring];linarith only [inv])
    linarith only [v]
  have positive : 0<1024*max (c/2) (27/a) := by positivity
  have lfactor := Real.log_le_log positive factor
  rw [Real.log_pow] at lfactor
  norm_num only [Nat.cast_ofNat] at lfactor
  have qlog : Real.log Q=(L-Real.log 6)/100 := by
    dsimp only [Q];rw [leq,Real.log_rpow (by positivity),Real.log_div (by norm_num) (mul_pos (by norm_num) ep).ne',Real.log_div (by norm_num) ep.ne',
      Real.log_mul (by norm_num) ep.ne'];ring
  have vlow : L/200≤Real.log V := by
    dsimp only [V]
    rw [Real.log_div (Real.rpow_pos_of_pos (by positivity) _).ne' positive.ne',qlog]
    linarith only [large,lfactor,Real.log_two_lt_d9,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have jl : 1≤(j:ℝ) := by exact_mod_cast jp
  have cl := pow_le_pow_left₀ cp.le hi 2
  have cost : 100000*(j:ℝ)≤L := by
    nlinarith only [cap,mul_le_mul_of_nonneg_right cl (by linarith only [large] : 0≤L),large]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left logBound (by positivity : 0≤(j:ℝ)+1),cost,jl,vlow]

lemma hard {p : Params} (P : Instance p) (hn : (p.n:ℕ)=3)
    (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (hc : 33/4+1/10^6≤(p.R/p.γ)^2) (hi : (p.R/p.γ)^2≤10^9)
    (large : 16384≤Real.log (1/p.ε)) (η : ℝ) (hη : 0<η) (j : ℕ)
    (hj : j≤⌊((p.R/p.γ)^2)^2*Real.log (1/p.ε)/2^80⌋₊) :
    ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  by_cases hz : j=0
  · exact ⟨P,by simpa only [hz,Function.iterate_zero_apply,loss_zero] using he⟩
  have hpos : 0<j := Nat.pos_of_ne_zero hz
  have cap := (Nat.le_floor_iff' (Nat.ne_of_gt hpos)).mp hj
  have hrate := scale hε hc hi rfl large j hpos cap
  dsimp only at hrate
  have hJ : ⌈Real.sqrt (1+(2:ℝ)/(1:ℝ)^2)/2⌉₊=1 := by
    apply le_antisymm
    · rw [Nat.ceil_le]; norm_num; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    · apply Nat.ceil_pos.mpr; positivity
  have hnr : (p.n:ℝ)=3 := by exact_mod_cast hn
  apply SeparableLogisticHotBudget.scale (r:=2) (k:=1) (by decide) (by decide)
    (by omega) hR hγ hε he η hη j hpos
  unfold SeparableLogisticHotBudget.term
  dsimp only
  simp only [Nat.cast_ofNat,Nat.cast_one,hJ]
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Nat.reduceSub,Nat.cast_zero,one_pow,pow_one,
    show (2*(1:ℝ)+1)=3 by norm_num,show (2:ℝ)+(3-2)*(1*3+2)^2/(2*2)=33/4 by norm_num]
  rw [ite_eq_left (by linarith only [hc] : 33/4<(p.R/p.γ)^2),hnr]
  simp only [show (2:ℝ)*3=6 by norm_num,show (3:ℝ)*9=27 by norm_num]
  have hF := Nat.le_floor (n:=j+1) (by simpa only [Nat.cast_add,Nat.cast_one] using hrate)
  norm_num only [Nat.cast_ofNat,one_pow,pow_one,one_mul,mul_one,Nat.reduceSub] at hF ⊢
  omega

end LongTails.Proofs.SeparableLogisticThreeSampleCompact
