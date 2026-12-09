import LongTails.Proofs.SeparableLogisticCoreDepth
import LongTails.Proofs.SeparableLogisticVariablePadding

namespace LongTails.Proofs.SeparableLogisticHotPadding

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma hard {p : Params} (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε) (small : p.ε<1)
    (hn : 4≤(p.n:ℕ)) {X η : ℝ} (xp : 0<X) (xc : X≤(p.R/p.γ)^2) (xε : X≤1/p.ε)
    (hp : 0<η) (hot : X*Real.log (1/p.ε)/64≤η*p.R^2) (T : ℕ) (tp : 0<T)
    (cap : (T:ℝ)≤X^2/Real.exp 38000) :
    ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  let L:=Real.log (1/p.ε)
  let u:=X/Real.exp 18000
  let V:=2*Real.log u+Real.log L+17000
  obtain ⟨_,ub,uc,deep,room,cut,risk,dur⟩ := SeparableLogisticCoreDepth.profile ep small xp xc xε tp cap
  apply SeparableLogisticVariablePadding.realize 3 (by decide) (by change 3<(p.n:ℕ);omega) rp gp ep u (by linarith only [ub]) uc η hp T
  dsimp only
  intro I α al au
  let q : Params := ⟨3,2*p.ε,p.R/Real.sqrt u,p.R⟩
  let g:=1/Real.sqrt u
  let B:=α*p.R^2/3
  have up : 0<u := by linarith only [ub]
  have rz:=Real.sqrt_pos.mpr up
  have pos : 0<α := (half_pos hp).trans_le al
  have norm : u*g^2=1 := by dsimp only [g];rw [div_pow,one_pow,Real.sq_sqrt up.le];field_simp
  have high : X*L/384≤B := by dsimp only [B];nlinarith only [hot,mul_le_mul_of_nonneg_right al (sq_nonneg p.R)]
  obtain ⟨J,fail⟩ := SeparableLogisticThreeSampleHot.hot (p:=q) (D:=16384) (L:=V) rfl ub rp
    (one_div_pos.mpr rz) (by change p.R*(1/Real.sqrt u)=p.R/Real.sqrt u;ring) norm
    (show 0<B by dsimp only [B];positivity) (show 3*B=α*q.R^2 by dsimp only [B,q];ring)
    (cut.trans high) risk (by norm_num) deep room T dur
  exact ⟨J,fail T le_rfl⟩

end LongTails.Proofs.SeparableLogisticHotPadding
