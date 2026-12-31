import LongTails.Proofs.PowerMarginDeltaBand
import LongTails.Proofs.PowerMarginDiffusion
import LongTails.Proofs.PowerMarginTotalFare

open Real Finset MeasureTheory OracleTemplate
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginTuning

open PowerMarginJet PowerMarginMasked PowerMarginTube PowerMarginSchedule

variable {p : Params} {D L T a : ℝ} {n d l : ℕ}
set_option exponentiation.threshold 1024

namespace Regime

variable (H : Regime p n a D L T)
include H

open PowerMarginContrast PowerMarginResponse PowerMarginBackdrop PowerMarginPolicy

set_option maxRecDepth 4000 in
lemma hard (W : Window D L d n l) : Hard p H.transfer n := by
  have hd := W.hp
  have hk := H.k
  have he := H.eps
  have ha := H.pos
  obtain ⟨g,hg⟩ := exists_nat_gt (√d/(1/2:ℝ)^l)
  let B : Grid d := ⟨l,8*l,g,Window.radius L,W.radius_one,
    (div_lt_iff₀ (by positivity)).mp hg⟩
  let M : Model := ⟨(1-p.β)/2,4*(1/2:ℝ)^l,p.κ*(64*p.ε/√d)^p.β,
    by linarith only [H.high],by linarith only [H.low],by positivity,by positivity⟩
  let τ := 2^40*p.ε/a
  have hτ : 0 < τ := by unfold τ; positivity
  have hh : a/2^34*τ = 64*p.ε := by unfold τ; field_simp; ring
  have hv : Scale p M d (a/2^34) τ :=
    ⟨H.valid,hd,by positivity,hτ,H.narrow,
      by linarith only [H.lipschitz,ha],by linarith only [H.window,ha],H.height,
      by change 1-2*((1-p.β)/2) = p.β; ring,by rw [hh]⟩
  have hs : 32*M.δ ≤ 1 := H.delta_max W
  have hu : M.δ ≤ 1 := by linarith only [hs]
  have hγ : M.γ ≤ 1 := W.gamma
  have P : Barrier p B M (a/2^34) τ n l l (d/2^16) (8*l) := by
    refine ⟨hv,?_,W.stable rfl rfl rfl,W.span,le_of_eq (mul_comm _ _),?_,
      hγ.trans (by norm_num),hs,W.mesh H.thin W.radius_one,?_,W.rare,W.tiny hu H.low,hh.ge⟩
    · exact_mod_cast W.hhi.trans_eq H.dim
    · change 0 < (1-p.β)/2
      linarith only [H.high]
    · exact fun Q A => W.charge B Q A hτ M rfl rfl rfl hu (H.delta_min W) (H.cheap W)
  exact barrier P H.transfer

end Regime

end LongTails.Proofs.PowerMarginTuning
