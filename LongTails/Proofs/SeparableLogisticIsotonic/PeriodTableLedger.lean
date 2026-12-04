import LongTails.Proofs.SeparableLogisticIsotonic.PeriodChosenTable
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Period LogisticRenewal.Period.Clock
open scoped RealInnerProductSpace
variable {a:ℕ→ℝ} {T J:ℕ} {A b c Q:ℝ} (X:Choice a T J A b c Q)
variable (C:X.CoarseBank) (F:X.FineBank) (α δ κ z:ℝ) (zp:0<z)
local notation "Z" => X.table C F α δ κ z zp
local notation "Y" => C.scaled z zp.le
local notation "V" => F.scaled z zp.le

lemma fineMass : (∑i,(Z).f i)=z*(4*X.F):=by
  change (∑i:Fin (X.fine.N+1),z*X.fine.f i)=_;rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range X.fine.f,X.fine.mass]
lemma fineSquare : (∑i,((Z).f i)^2)≤(z*(4*X.F))^2:=by
  rw [←X.fineMass C F α δ κ z zp,pow_two,Finset.mul_sum];apply Finset.sum_le_sum
  have nn (i:Fin (X.fine.N+1)) (_:i∈Finset.univ):0≤(Z).f i:=mul_nonneg zp.le (by linarith only [X.fine.low i])
  intro i hi;rw [pow_two];exact mul_le_mul_of_nonneg_right (Finset.single_le_sum nn hi) (nn i hi)
lemma innerNorm (an:0≤α):‖(Z).innerPos (X.fine.N+1)‖≤α*(z*(4*X.F)):=by
  change ‖α • (V).pos _‖≤_;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg an]
  apply mul_le_mul_of_nonneg_left _ an
  have q:=(V).path_norm (fun i _=>mul_nonneg zp.le (by linarith only [X.fine.low i])) (fun _ _=>by norm_num) _ le_rfl
  rw [←Finset.mul_sum,X.fine.mass] at q;exact q

lemma axis (an:α≠0) (ap:∀j,0<(Z).a j) :
    let u:=Table.sep (n:=X.fine.N+1) (m:=X.G.N) (α⁻¹ • (Y).u) (α⁻¹ • (V).u)
    (∀i,⟪u,(Z).vec i⟫=1) ∧ ‖u‖^2=(price (X.P+5) J+price (c-X.P+4) J)/α^2:=by
  dsimp only
  constructor
  · intro i;cases i with
    | inl i=>exact (Z).sep_fine _ _ i (Build.fine_axis Y V _ _ _ _ _ _ _ i an)
    | inr j=>
      apply (Z).sep_outer _ _ j (ap j)
      · apply Build.outer_axis Y V _ _ _ _ _ _ _ j an
        change z*X.G.r j=z*X.G.p j-if X.G.outerPick j then _ else 0
        rw [←Finset.mul_sum,X.fine.mass,Groups.r];cases X.G.outerPick j <;> simp;ring
  · exact Build.axis_cost Y V _ an
end
end LogisticRenewal.Motif.Segments.Choice
