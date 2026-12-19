import LongTails.Setups.PrivateStochasticConvex
import LongTails.Proofs.PrivateStochasticConvex

open MeasureTheory

namespace LongTails.Setups.PrivateStochasticConvex

open OracleTemplate
open OracleTemplate.PrivateStochasticConvex

noncomputable def witnessParams : Params where
  n := 1
  G := 1
  ε := 4
  εdp := 1
  δ := 0

noncomputable def witnessData : Fin witnessParams.n → ℝ := fun _ => 0

noncomputable def witnessData' : Fin witnessParams.n → ℝ :=
  fun j => if j = ⟨0, by simp [witnessParams]⟩ then 1 / 2 else 0

lemma witness_valid : spec.valid witnessParams := by
  simp only [witnessParams]
  norm_num

lemma witness_neighbouring : spec.neighbouring witnessParams witnessData witnessData' := by
  refine ⟨⟨0, by simp [witnessParams]⟩, fun j hj => ?_⟩
  simp [witnessData, witnessData', hj]

lemma witness_bound : ∀ i, |witnessData i| ≤ witnessParams.G := by
  intro i
  simp [witnessData, witnessParams]

lemma witness_bound' : ∀ i, |witnessData' i| ≤ witnessParams.G := by
  intro i
  show |witnessData' i| ≤ 1
  unfold witnessData'
  split_ifs <;> norm_num

lemma witness_admissible :
    spec.admissible witnessParams witnessData
      (exactOracle (fun x => x - mean witnessParams witnessData)) := by
  refine ⟨witness_bound, fun x => x - mean witnessParams witnessData, fun x => ?_, rfl⟩
  exact hasDerivAt_risk witnessParams witnessData x

lemma witness_admissible' :
    spec.admissible witnessParams witnessData'
      (exactOracle (fun x => x - mean witnessParams witnessData')) := by
  refine ⟨witness_bound', fun x => x - mean witnessParams witnessData', fun x => ?_, rfl⟩
  exact hasDerivAt_risk witnessParams witnessData' x

lemma exists_valid : ∃ p : Params, spec.valid p := ⟨witnessParams, witness_valid⟩

lemma exists_valid_and_admissible :
    ∃ (p : Params) (I : Fin p.n → ℝ) (O : Oracle ℝ ℝ 1),
      spec.valid p ∧ spec.admissible p I O :=
  ⟨witnessParams, witnessData, _, witness_valid, witness_admissible⟩

lemma exists_valid_and_neighbouring :
    ∃ (p : Params) (I I' : Fin p.n → ℝ),
      spec.valid p ∧ spec.neighbouring p I I' ∧ spec.admissible p I
        (exactOracle (fun x => x - mean p I)) ∧ spec.admissible p I'
        (exactOracle (fun x => x - mean p I')) :=
  ⟨witnessParams, witnessData, witnessData', witness_valid, witness_neighbouring,
    witness_admissible, witness_admissible'⟩

end LongTails.Setups.PrivateStochasticConvex
