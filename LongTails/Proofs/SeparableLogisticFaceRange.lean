import LongTails.Algorithms.SeparableLogisticPrecisionRates
import LongTails.Proofs.SeparableLogisticModerateFacePair
import LongTails.Proofs.SeparableLogisticFirstFaceSmallExecution

namespace LongTails.Proofs.SeparableLogisticFaceRange

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution

export LongTails.Algorithms.SeparableLogisticPrecisionRates.First (rate)

lemma critical {n : ℝ} (nl : 4≤n) (nh : n≤13) :
    16/5≤2+n^2/((n-2)^2-2) := by
  have dp : 0<(n-2)^2-2 := by nlinarith only [sq_nonneg (n-4),nl]
  have pos := mul_nonneg (show 0≤n-4 by linarith only [nl]) (show 0≤13-n by linarith only [nh])
  have bound : 6/5≤n^2/((n-2)^2-2) := (le_div_iff₀ dp).mpr (by nlinarith only [pos,nl])
  linarith only [bound]

lemma small_formula {p : Params} (hn : 4≤(p.n:ℕ)) (hs : (p.n:ℕ)≤13) (cu : (p.R/p.γ)^2≤16/5)
    (ep : 0<p.ε) (ee : p.ε≤1) :
    2^24*(p.n:ℕ)+4≤SeparableLogisticModerateFaceCommon.budget p ∧
    SeparableLogisticModerateFacePair.lowerCount p=0 := by
  let n:ℝ:=p.n
  have nl : 4≤n := by dsimp only [n];exact_mod_cast hn
  have nh : n≤13 := by dsimp only [n];exact_mod_cast hs
  have cap := critical nl nh
  have q : max p.ε ((p.R/p.γ)^2-(2+(p.n:ℝ)^2/(((p.n:ℝ)-2)^2-2)))=p.ε :=
    max_eq_left (by linarith only [cu,cap,ep])
  have small := SeparableLogisticModerateFaceFormula.saturation ep ee
  have non : 0≤Real.log (2/p.ε)/Real.log (4/p.ε) := div_nonneg
    (Real.log_nonneg ((le_div_iff₀ ep).mpr (by linarith only [ee])))
    (Real.log_nonneg ((le_div_iff₀ ep).mpr (by linarith only [ee])))
  unfold SeparableLogisticModerateFaceCommon.budget SeparableLogisticModerateFacePair.lowerCount
  dsimp only
  rw [q]
  constructor
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    linarith only [nl,non]
  · apply Nat.floor_eq_zero.mpr
    linarith only [nh,small]

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (hn : 4≤(p.n:ℕ))
    (hc : 3≤(p.R/p.γ)^2) (cu : (p.R/p.γ)^2≤16/5) (acc : (p.n:ℝ)*p.ε≤1)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    0<rate p ∧ ∀ (s : (gd p (rate p)).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p (rate p)) (fun _=>SeparableLogisticModerateFaceCommon.budget p) s ξ)≤p.ε := by
  by_cases few : (p.n:ℕ)≤13
  · let η:=SeparableLogisticFirstFaceSmallExecution.scale p*(p.n:ℝ)/p.R^2
    rw [show rate p=η from ite_eq_left few]
    have n1 : (1:ℝ)≤p.n := by exact_mod_cast p.n.pos
    have ee : p.ε≤1 := by nlinarith only [acc,mul_le_mul_of_nonneg_right n1 hε.le]
    have sizes:=small_formula hn few cu hε ee
    obtain ⟨pos,hit⟩:=SeparableLogisticFirstFaceSmallExecution.success D hγ hε few cu O hO
    refine ⟨pos,fun s ξ=>?_⟩
    rw [execute_stopped p D η O hO]
    have hh:=hit s ξ
    rw [execute_stopped p D η O hO] at hh
    exact SeparableLogisticModerateFacePair.persist _ _ sizes.1 hh
  · rw [show rate p=SeparableLogisticModerateFacePair.rate p from ite_eq_right few]
    exact SeparableLogisticModerateFacePair.upper D hγ hε (by exact_mod_cast (show 14≤(p.n:ℕ) by omega)) hc cu acc O hO

lemma lower {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2) (hn : 4≤(p.n:ℕ))
    (hc : 3≤(p.R/p.γ)^2) (cu : (p.R/p.γ)^2≤16/5) (acc : (p.n:ℝ)*p.ε<Real.log 2) (η : ℝ) (hη : 0<η) :
    ∃ I : Instance p, ∀ j≤SeparableLogisticModerateFacePair.lowerCount p,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  by_cases few : (p.n:ℕ)≤13
  · have ee : p.ε≤1 := by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]
    rw [(small_formula hn few cu hε ee).2]
    exact ⟨D,fun j hj=>by simpa only [Nat.le_zero.mp hj,Function.iterate_zero_apply,loss_zero] using he⟩
  exact SeparableLogisticModerateFacePair.lower D hγ hε he (by exact_mod_cast (show 14≤(p.n:ℕ) by omega)) hc cu acc η hη

end LongTails.Proofs.SeparableLogisticFaceRange
