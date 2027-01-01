import LongTails.Setups.DeterministicStationarity3D
import LongTails.Proofs.StationaryTrajectory

open OracleTemplate
open LongTails.Setups.DeterministicStationarity3D
open LongTails.Algorithms.StationaryReadout LongTails.Proofs.StationaryReadout

namespace StationaryReadout

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  ⌈(20000 / p.ε ^ 2 - 5180) / 20191⌉₊

theorem result :
    Convergence LongTails.Setups.DeterministicStationarity3D.spec budget := by
  refine ⟨method, ?_, fun _ _ _ _ => rfl⟩
  intro p hp f oracle ho
  change 0 < p.ε at hp
  let n := budget p 0
  have hn : (20000 / p.ε ^ 2 - 5180) / 20191 ≤ (n : ℝ) := Nat.le_ceil _
  have hc : 1 ≤ ((n : ℝ) * (100955 / 100000) + 259 / 1000) * p.ε ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mp
    rw [show (20000:ℝ) / p.ε ^ 2 = 20000 * (1 / p.ε ^ 2) by ring] at hn
    linarith
  have he : budget p = fun _ => n := rfl
  change ∀ ω : (method p).Seed × ((k : ℕ) → oracle.Seed k),
    ‖gradient f (execute oracle (method p) (budget p) ω.1 ω.2)‖ ≤ p.ε
  intro ω
  erw [he, execute_eq_of_answer_eq oracle (fun x => (f x, gradient f x)) ho.2,
    execute_iterate (fun x => (f x, gradient f x)) (method p) n ω.1]
  exact accuracy hp ho.1 n hc

end StationaryReadout
