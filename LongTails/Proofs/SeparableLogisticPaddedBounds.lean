import LongTails.Proofs.SeparableLogisticPaddedExecution
import LongTails.Proofs.SeparableLogisticSquare
import LongTails.Proofs.SeparableLogisticPlanarShooting
import LongTails.Proofs.SeparableLogisticActiveData
import LongTails.Proofs.SeparableLogisticWeightedHorizon
import LongTails.Proofs.SeparableLogisticCoarseInstance
import LongTails.Proofs.SeparableLogisticFiring
import Mathlib.Analysis.InnerProductSpace.Basic
import LongTails.Proofs.SeparableLogisticSimplexFrame
import LongTails.Proofs.SeparableLogisticShadow
import LongTails.Proofs.SeparableLogisticModerateHorizon
import Mathlib.Data.List.FinRange
import LongTails.Proofs.SeparableLogisticNormalization

namespace LongTails.Proofs.SeparableLogisticPaddedBounds

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticInstances
open scoped RealInnerProductSpace

lemma inhabited (p : Params) (hn : 2 ≤ (p.n:ℕ)) (hγ : 0 < p.γ) (hR : p.γ ≤ p.R) :
    Nonempty (Hard p) := by
  let u := base (0 : Fin p.n)
  let v := fun i : Fin p.n => (if i=0 then p.R else p.γ) • u
  let D : Data p := ⟨v,fun _ => true⟩
  let j : Fin p.n := ⟨1,by omega⟩
  have hj : j≠0 := by intro h; have := congrArg Fin.val h; simp [j] at this
  have hu : ‖u‖=1 := by simp [u,base]
  have hs : ⟪u,u⟫=1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have hv (i : Fin p.n) : signed D i=v i := rfl
  refine ⟨⟨D,margin_of_barycenter D u (fun _ : Unit => j) (fun _ => 1) hγ.le hu ?_
    (by intro; norm_num) (by simp) ?_,radius_of_witness D ?_ 0 ?_,base j,by simp [base],fun i => ?_⟩⟩
  · intro i; rw [hv]; unfold v; rw [real_inner_smul_right,hs,mul_one]
    split <;> first | exact hR | exact le_rfl
  · simp [hv,v,hj]
  · intro i; change ‖v i‖ ≤ p.R
    dsimp only [v]; split <;> simp [norm_smul,hu,abs_of_pos hγ,abs_of_pos (hγ.trans_le hR),hR]
  · change p.R ≤ ‖v 0‖; simp [v,norm_smul,hu,abs_of_pos (hγ.trans_le hR)]
  · rw [hv]; unfold v u; rw [real_inner_smul_right, SeparableLogisticSimplexFrame.base_inner, ite_eq_right hj, mul_zero]

lemma packing {d n : ℕ} (hd : 0 < d) (hn : d<n) :
    ∃ k r : ℕ,0 < k ∧ 0 < r ∧ d*k+r=n ∧ n ≤ 2*(d*k) := by
  let k := (n-1)/d
  let r := (n-1)%d+1
  have he := Nat.mod_add_div (n-1) d
  have hr := Nat.mod_lt (n-1) hd
  have hk : 0 < k := Nat.div_pos (by omega) hd
  have hdk : d ≤ d*k := by simpa using Nat.mul_le_mul_left d (show 1≤k by omega)
  refine ⟨k,r,hk,by dsimp [r]; omega,?_,?_⟩
  · dsimp [k,r]; omega
  · change n ≤ 2*(d*((n-1)/d)); dsimp [k] at hdk; omega

end LongTails.Proofs.SeparableLogisticPaddedBounds
