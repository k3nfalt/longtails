import LongTails.Setups.InexactConvexModel
import LongTails.Algorithms.AcceleratedProxLinear
import LongTails.Proofs.GaussNewton.ConvexExecution
import LongTails.Proofs.Execution

open OracleTemplate LongTails.GaussNewtonOracle LongTails.Algorithms.ProxLinear
open LongTails.Setups.InexactConvexModel
namespace GaussNewton.ConvexModels

lemma inexact_execution (p : Params) (hL : 0 < p.L) (hδ : 0 ≤ p.δ) (_hR : 0 ≤ p.R)
    (hN : 0 < p.N) (I : LongTails.Setups.InexactConvexModel.Instance p.n)
    (O : Oracle (Vec p.n) (Vec p.n → ℝ → Vec p.n)) (ho : spec.admissible p I O)
    (seed : (accelerated p.L (fun (_ v : Vec p.n) a (r : Vec p.n → ℝ → Vec p.n) ↦ r v a)).Seed)
    (ξ : (k : ℕ) → O.Seed k) :
    let A := accelerated p.L (fun (_ v : Vec p.n) a (r : Vec p.n → ℝ → Vec p.n) ↦ r v a)
    I.objective (execute O A (fun _ ↦ p.N) seed ξ)-I.objective I.xstar ≤
      2*p.L*p.R^2/((p.N:ℝ)+1)^2 + 2*p.N*p.δ := by
  intro A
  obtain ⟨_,hd,hc,hlo,hup,hop⟩ := ho
  let next := fun t : A.State × List ((Fin 1 × Vec p.n) × (Vec p.n → ℝ → Vec p.n)) ↦
    let q := A.query t.1
    let r := O.answer t.2 q (ξ t.2.length)
    (A.update t.1 r,t.2++[(q,r)])
  let path := fun k ↦ next^[k] (A.initial seed,[])
  let t : ℕ → Iterate (Vec p.n) := fun k ↦ (path k).1
  let y := fun k ↦ (A.query (t k)).2
  have succ (k : ℕ) : path (k+1) = next (path k) := Function.iterate_succ_apply' _ _ _
  have weights (k : ℕ) : (t (k+1)).A = (t k).A + weight (t k).A p.L := by
    dsimp only [t]
    rw [succ]
    rfl
  have pos (k : ℕ) : 0 ≤ (t k).A := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [weights]; exact add_nonneg ih (weight_spec ih hL).1.le
  have run : Accelerated I.model (fun _ ↦ p.L) (fun k ↦ (t k).A)
      (fun k ↦ (t k).x) (fun k ↦ (t k).u) y := by
    refine ⟨rfl,rfl,weights,fun k ↦ ?_,fun k ↦ ?_,fun k ↦ ?_⟩
    · rw [weights]; rfl
    · have h := hop (path k).2 (A.query (t k)) (ξ _) (t k).u _ (weight_spec (pos k) hL).1
      dsimp only [t]
      rw [succ]
      exact h
    · rw [weights]
      dsimp only [t]
      rw [succ]
      rfl
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hm : Model I.objective I.model p.L p.δ := ⟨hc,hlo,hup⟩
  obtain ⟨_,rate⟩ := accelerated_rate run (fun _ ↦ hL) hm hδ (fun _ ↦ le_rfl)
    (fun i ↦ hup _ _) I.xstar k
  have dist : ‖I.xstar-(t 0).x‖ ≤ p.R := by simpa only [show (t 0).x = 0 from rfl, sub_zero] using hd
  rw [execute_indexed,hk]
  change I.objective (t (k+1)).x-I.objective I.xstar ≤ _
  push_cast
  simp only [add_assoc,one_add_one_eq_two]
  apply rate.trans
  gcongr

end GaussNewton.ConvexModels
