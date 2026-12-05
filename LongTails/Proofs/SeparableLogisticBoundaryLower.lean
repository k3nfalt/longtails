import LongTails.Proofs.SeparableLogisticBoundaryScales
import LongTails.Proofs.SeparableLogisticHotBudget

namespace LongTails.Proofs.SeparableLogisticBoundaryLower

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma hard {p : Params} (P : Instance p) (hn : (p.n:ℕ)=3)
    (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (d : ℝ) (hc : (p.R/p.γ)^2=33/4+d) (hd : 0<d) (hl : d≤1/10^6)
    (η : ℝ) (hη : 0<η) (j : ℕ) (hj : j≤⌊Real.log (2/p.ε)/(6400*Real.log (1/d))⌋₊) :
    ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  by_cases hz : j=0
  · exact ⟨P,by simpa only [hz,Function.iterate_zero_apply,loss_zero] using he⟩
  have hpos : 0<j := Nat.pos_of_ne_zero hz
  have hj' : (j:ℝ)≤Real.log (2/p.ε)/(6400*Real.log (1/d)) :=
    (Nat.le_floor_iff' (Nat.ne_of_gt hpos)).mp hj
  have hrate := SeparableLogisticBoundaryScales.lower hε hd hl hc j hpos hj'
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
  rw [ite_eq_left (by linarith only [hc,hd] : 33/4<(p.R/p.γ)^2),hnr]
  simp only [show (2:ℝ)*3=6 by norm_num,show (3:ℝ)*9=27 by norm_num]
  have hF := Nat.le_floor (n:=j+1) (by simpa only [Nat.cast_add,Nat.cast_one] using hrate)
  norm_num only [Nat.cast_ofNat,one_pow,pow_one,one_mul,mul_one,Nat.reduceSub] at hF ⊢
  omega

end LongTails.Proofs.SeparableLogisticBoundaryLower
