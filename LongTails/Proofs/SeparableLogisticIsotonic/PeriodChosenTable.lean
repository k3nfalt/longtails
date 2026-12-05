import LongTails.Proofs.SeparableLogisticIsotonic.PeriodCoupledBank
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodWitness
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodWarm
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Period LogisticRenewal.Period.Clock
open scoped RealInnerProductSpace
variable {a:ℕ→ℝ} {T J:ℕ} {A b c Q:ℝ} (X:Choice a T J A b c Q)
abbrev CoarseBank:=FiniteBank X.G.p X.G.d 0 X.G.N (price (X.P+5) J)
abbrev FineBank:=FiniteBank X.fine.f (fun _=>1) 0 (X.fine.N+1) (price (c-X.P+4) J)
def heat (κ z:ℝ):ℝ:=Real.sqrt (κ*z*(256*X.F^2))
def table (C:X.CoarseBank) (F:X.FineBank) (α δ κ z:ℝ) (zp:0<z) :
    Table C.E F.E (X.fine.N+1) X.G.N :=
  build (C.scaled z zp.le) (F.scaled z zp.le) 0 X.G.outerPick α δ κ (X.heat κ z) (fun j=>z*X.G.r j)
variable (C:X.CoarseBank) (F:X.FineBank) (α δ κ z:ℝ) (zp:0<z)
local notation "Z" => X.table C F α δ κ z zp
local notation "Y" => C.scaled z zp.le
local notation "V" => F.scaled z zp.le

include zp in
lemma heater (kn:0≤κ):(X.heat κ z)^2=κ*z*(256*X.F^2):=Real.sq_sqrt (by positivity)

lemma controls (b1:1≤b) (ba:b≤A) (dp:0<δ) (kn:0≤κ) (bd:∀i<T,0≤a i ∧ a i≤A)
    (cap:(∑i∈Finset.range T,a i)≤c*A): (Z).Controls:=by
  let v:=X.G.pulseBounds (zero_lt_one.trans_le b1) ba (by linarith only [X.fp]:0≤4*X.F) bd cap
  have fp (i:Fin (X.fine.N+1)):0<(Z).f i:=mul_pos zp (by linarith only [X.fine.low i])
  have ap (j:Fin X.G.N):0<(Z).a j:=mul_pos zp (by linarith only [(v j).2.2.1,b1])
  have big:(∑i∈Finset.range X.fine.N,z*X.fine.f i)*2≤z*X.fine.f X.fine.N:=by
    rw [←Finset.mul_sum];nlinarith only [mul_le_mul_of_nonneg_left X.fine.last zp.le]
  have last:=Ladder.terminal_physical V (fun i=>mul_nonneg zp.le (by linarith only [X.fine.low i]))
    (fun i _=>rfl) (by linarith only [big])
  refine ⟨fp,ap,dp,kn,Real.sqrt_nonneg _,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (Build.origins Y V _ _ _ _ _ _ _).1
  · intro i;exact Build.inner_step Y V _ _ _ _ _ _ _ i
  · intro j;exact Build.outer_step Y V _ _ _ _ _ _ _ j
  · intro i;exact Build.fine_hot Y V _ _ _ _ _ _ _ i
  · intro k hk i;exact Build.cold Y V _ _ _ _ _ _ _ i hk
  · intro j;exact Build.outer_hot Y V _ _ _ _ _ _ _ j
  · intro k hk j;exact Build.outer_cold Y V _ _ _ _ _ _ _ j (mul_nonneg zp.le (X.G.pulses (zero_lt_one.trans_le b1) ba (by linarith only [X.fp]) bd j).1.le) hk
  · intro k hk
    change ⟪α • (V).pos k,α • (V).pos (X.fine.N+1)⟫≤⟪α • (V).pos (X.fine.N+1),α • (V).pos (X.fine.N+1)⟫
    simp only [real_inner_smul_left,real_inner_smul_right,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (last k hk) (mul_self_nonneg _)
  · intro j sel
    change κ*(z*X.G.r j)≤(X.heat κ z)^2
    rw [X.heater κ z zp kn]
    have bound:=((v j).2.2.2.1).trans (X.warm j sel)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left bound (mul_nonneg kn zp.le)
end
end LogisticRenewal.Motif.Segments.Choice
