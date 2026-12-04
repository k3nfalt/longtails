import LongTails.Proofs.SeparableLogisticIsotonic.CrossoverSize

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralBand

open LongTails.Algorithms.SeparableLogisticContactStep


open LogisticRenewal.Thermal Balance CrossoverSize

lemma crude {n C ε:ℝ} (np:1≤n) (cp:1≤C) (ep:0<ε) :
    let H:=scale n C ε
    H=n ∨ H*ε≤2*C := by
  intro H
  obtain ⟨ge,_,eq|⟨lo,hi⟩⟩:=crossing np cp ep
  · exact Or.inl eq
  right
  have p:1≤131072*(H/2):=by linarith only [np,show n≤H/2 from lo]
  have w:1≤(envelope (131072*(H/2)) C:ℝ):=by exact_mod_cast one p cp
  have hh:0<H/2:=by linarith only [np,show n≤H/2 from lo]
  have xy:=mul_le_mul_of_nonneg_left w (mul_nonneg hh.le ep.le)
  change H/2*ε*_<C at hi
  linarith only [hi,xy,mul_one (H/2*ε),show H*ε=2*(H/2*ε) by ring]

lemma logarithms {n C ε:ℝ} (np:1≤n) (cp:1≤C) (ep:0<ε)
    (large:100000≤Real.log n) (clow:(Real.log n)^2≤2*C) (chigh:Real.log C≤Real.log n/100)
    (accurate:5*Real.log n≤2*(-Real.log ε)) (range:2*(-Real.log ε)≤7*Real.log n) :
    let H:=scale n C ε
    4096*Real.log (131072*H)+4≤C ∧
    6/5*Real.log n≤Real.log H ∧ Real.log H≤47/25*Real.log n ∧
    Real.log (H*ε*n)≤ -(3*Real.log n/20) := by
  intro H
  obtain ⟨ge,_,_⟩:=crossing np cp ep
  have nz:0<n:=by linarith
  have hp:0<H:=nz.trans_le ge
  have cpos:0<C:=by linarith
  have two:Real.log 2≤1:=by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have term:Real.log 131072≤17:=by
    rw [show (131072:ℝ)=2^17 by norm_num,Real.log_pow];push_cast;linarith only [two]
  have rough:Real.log H≤4*Real.log n:=by
    rcases crude np cp ep with eq|bd
    · change H=n at eq;rw [eq];linarith
    · have l:=Real.log_le_log (mul_pos hp ep) bd
      rw [Real.log_mul hp.ne' ep.ne',Real.log_mul (by norm_num : (2:ℝ)≠0) cpos.ne'] at l
      linarith only [l,chigh,two,large,range]
  have enough:4096*Real.log (131072*H)+4≤C:=by
    rw [Real.log_mul (by norm_num : (131072:ℝ)≠0) hp.ne']
    nlinarith only [rough,term,clow,large,mul_nonneg (show 0≤Real.log n-100000 by linarith only [large]) (show 0≤Real.log n by linarith only [large])]
  have lb:=Real.log_le_log zero_lt_one (low np cp ep)
  rw [Real.log_one,Real.log_mul (by positivity) ep.ne',Real.log_mul (by norm_num : (131072:ℝ)≠0) (pow_ne_zero _ hp.ne'),Real.log_pow] at lb
  push_cast at lb
  have lower:6/5*Real.log n≤Real.log H:=by linarith only [lb,term,accurate,large]
  obtain same|paid:=high np cp ep enough
  · change H=n at same;rw [same] at lower;linarith
  · have comp:=Real.log_le_log (mul_pos (pow_pos hp _) (pow_pos ep _)) paid
    rw [Real.log_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ ep.ne'),
      Real.log_mul (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)) (pow_ne_zero _ cpos.ne')] at comp
    simp only [Real.log_pow] at comp
    push_cast at comp
    refine ⟨enough,lower,by linarith only [comp,range,large,chigh,two],?_⟩
    rw [Real.log_mul (mul_pos hp ep).ne' nz.ne',Real.log_mul hp.ne' ep.ne']
    linarith only [comp,accurate,large,chigh,two]

end LongTails.Proofs.SeparableLogisticIsotonic.CentralBand
