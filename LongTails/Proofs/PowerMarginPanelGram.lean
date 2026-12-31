import LongTails.Proofs.PowerMarginPanelRows

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Gram

lemma law_grid {f : Grid k d → Point d} (hf : Measurable f)
    (he : ∀ t : Point d, ∃ h : Grid k d, ‖h‖ = ‖t‖ ∧ ∀ G, ⟪f G,t⟫ = ⟪G,h⟫) :
    (stdGaussian (Grid k d)).map f = stdGaussian (Point d) := by
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨h,hh,hr⟩ := he t
  have hm : charFun (stdGaussian (Grid k d)) h = charFun (stdGaussian (Point d)) t := by
    rw [charFun_stdGaussian,charFun_stdGaussian,hh]
  rw [←hm,charFun_apply,charFun_apply,integral_map hf.aemeasurable (by fun_prop)]
  simp_rw [hr]

lemma row (i : Fin k) :
    (stdGaussian (Grid k d)).map (fun G => G i) = stdGaussian (Point d) := by
  apply law_grid (by fun_prop)
  exact fun t => ⟨embed i t,embed_norm i t,fun G => by
    rw [real_inner_comm,real_inner_comm _ G,embed_inner]⟩

end Gram

end LongTails.Proofs.PowerMarginPanel
