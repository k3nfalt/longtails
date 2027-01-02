import LongTails.Proofs.AbcHardExecution
import LongTails.Setups.SampleDependentAsync

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync
open scoped RealInnerProductSpace
noncomputable section

namespace LongTails.Proofs.SampleAsync

open LongTails.Proofs.AbcChain LongTails.Proofs.AbcHardFunction LongTails.Proofs.AbcHardGeometry
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcHardExecution
open LongTails.Proofs.FiniteSumNondualLowerComponents LongTails.Proofs.SmoothConvexFiniteGeometry


variable {M d D : ℕ}

abbrev Blocks (M d D : ℕ) := (Fin M × Fin (d+1)) ↪ Fin D

def column (b : Blocks M d D) (i : Fin M) : Fin (d+1) ↪ Fin D :=
  ⟨fun j => b (i,j), fun _ _ he => (Prod.mk.inj (b.injective he)).2⟩

def pack (b : Blocks M d D) (v : Fin M → Space (d+1)) :=
  ∑ i, (sel (column b i)).adjoint (v i)

lemma unpack (b : Blocks M d D) (v : Fin M → Space (d+1)) (i : Fin M) :
    sel (column b i) (pack b v) = v i := by
  rw [pack,map_sum,Finset.sum_eq_single i]
  · exact sel_adjoint _ _
  · intro j _ hj
    ext k
    rw [sel_apply,adjoint_apply]
    change (∑ l, if b (j,l) = b (i,k) then v j l else 0) = 0
    exact Finset.sum_eq_zero fun l _ =>
      ite_eq_right (fun e => hj (Prod.mk.inj (b.injective e)).1)
  · simp

lemma pack_sub (b : Blocks M d D) (v w : Fin M → Space (d+1)) :
    pack b v - pack b w = pack b (fun i => v i - w i) := by
  simp only [pack,map_sub,Finset.sum_sub_distrib]

lemma pack_inner (b : Blocks M d D) (v : Fin M → Space (d+1)) (x : Space D) :
    ⟪pack b v,x⟫ = ∑ i, ⟪v i,sel (column b i) x⟫ := by
  rw [pack,sum_inner]
  exact Finset.sum_congr rfl fun i _ => (sel (column b i)).adjoint_inner_left _ _

lemma pack_sq (b : Blocks M d D) (v : Fin M → Space (d+1)) :
    ‖pack b v‖^2 = ∑ i, ‖v i‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,pack_inner,unpack]

lemma pieces_sq (b : Blocks M d D) (x : Space D) :
    ∑ i, ‖sel (column b i) x‖^2 ≤ ‖x‖^2 := by
  have hh := sq_nonneg ‖pack b (fun i => sel (column b i) x) - x‖
  rw [norm_sub_sq_real,pack_sq,pack_inner] at hh
  simp only [real_inner_self_eq_norm_sq] at hh
  linarith

lemma blocks_exist (h : M * (d+1) ≤ D) : Nonempty (Blocks M d D) := by
  exact ⟨finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)⟩

end LongTails.Proofs.SampleAsync
