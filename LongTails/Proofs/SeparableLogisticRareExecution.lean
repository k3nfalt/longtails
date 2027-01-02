import LongTails.Proofs.SeparableLogisticRareGeometry
import LongTails.Proofs.TunedSeparatorEmbedding
import LongTails.Proofs.SeparableLogisticRareHorizon

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticRareGeometry
open LongTails.Proofs.TunedSeparatorDynamics
open LongTails.Proofs.SeparableLogisticRareHorizon
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticRareExecution

lemma path_loss {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n)
    (e : Fin 3 ↪ Fin p.n) (R g η : ℝ) (t : ℕ) (hc : ((k : ℝ)/p.n)*slope g^2 ≠ 0) :
    let m := (k : ℝ) / p.n
    let α := (r : ℝ) / p.n
    let c := m*slope g^2
    let D := data index (first e R g) (second e R g) (rare e R g)
    loss D ((step D η)^[t] 0) = risk g c m α (η*R^2) (path g c m α (η*R^2) t) := by
  intro m α c D
  let P : LongTails.Setups.TunedSeparatorGD.Params := ⟨p.n,p.n,p.γ,p.R⟩
  let s := path g c m α (η*R^2) t
  let w := TunedSeparatorEmbedding.weights (p := P) e R g m η s
  have hw : (step D η)^[t] 0 = w := TunedSeparatorEmbedding.path_eq (p := P) index e R g η t hc
  have scores : ⟪w, first e R g⟫ = firstScore g c (η*R^2) s ∧
      ⟪w, second e R g⟫ = secondScore g c (η*R^2) s ∧ ⟪w, rare e R g⟫ = rareScore g (η*R^2) s :=
    TunedSeparatorEmbedding.scores (p := P) e R g m η s hc
  rw [hw]
  unfold D loss
  rw [sum_rows index _ _ _ (fun x => Real.log (1 + Real.exp (-⟪_, x⟫)))]
  simp only [nsmul_eq_mul, scores.1, scores.2.1, scores.2.2, risk, softplus]
  dsimp only [m,α,s]
  ring

lemma sample (p : Params) {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (count : k+k+r=p.n) (hn : 3 < (p.n : ℕ))
    (hR : 0 < p.R) (hγ : 0 < p.γ) (hg : p.γ/p.R ≤ 1/8) (hm : 1/3 ≤ (k:ℝ)/p.n) :
    let g := p.γ/p.R
    let m := (k:ℝ)/p.n
    let α := (r:ℝ)/p.n
    let c := m*slope g^2
    1/16 ≤ c ∧ ∃ D : Hard p, ∀ (η : ℝ) (t : ℕ),
      (∀ j ≤ t, p.ε < risk g c m α (η*p.R^2) (path g c m α (η*p.R^2) j)) →
        p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  intro g m α c
  have g0 : 0 < g := div_pos hγ hR
  have hq : (3:ℝ)/16 ≤ slope g^2 := by
    nlinarith only [slope_sq g0.le hg,pow_le_pow_left₀ g0.le hg 2]
  have hc : 1/16 ≤ c := (by norm_num : (1:ℝ)/16 ≤ 1/3*(3/16)).trans
    (mul_le_mul hm hq (by norm_num) (by positivity))
  let e : Fin 3 ↪ Fin p.n := Fin.castLEEmb (by omega)
  let index : Groups k r ≃ Fin p.n := Fintype.equivOfCardEq (by simp [Groups]; omega)
  let D : Data p := data index (first e p.R g) (second e p.R g) (rare e p.R g)
  have marginD : margin D = p.γ := by
    rw [show margin D = p.R*g from rare_margin index hk hr e hR.le g0.le]
    unfold g; field_simp
  refine ⟨hc,⟨D,marginD,rare_radius index hk e hR g0.le hg,spare_data index _ _ _ hn⟩,?_⟩
  intro η t miss
  have hc' : ((k:ℝ)/p.n)*slope g^2 ≠ 0 := (by linarith : 0 < c).ne'
  have hf (j : ℕ) (hj : j ≤ t) : p.ε < loss D ((step D η)^[j] 0) := by
    unfold D
    rw [path_loss index e p.R g η j hc']
    exact miss j hj
  change p.ε < loss D ((stoppedStep D η)^[t] 0)
  rw [stopped_of_miss D η t (fun j hj => hf j hj.le)]
  exact hf t le_rfl

end LongTails.Proofs.SeparableLogisticRareExecution
