import LongTails.Proofs.SeparableLogisticIsotonic.PeriodCost
namespace LogisticRenewal.Period.Table
noncomputable section
open LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ}
variable (A:Table E F n m)
lemma base_fine_size {L:ℝ} (kn:0≤A.κ) (fp:∀i,0<A.f i) (i:Fin n)
    (last:next i=none→A.U^2≤L*A.f i) (lp:0≤L):|A.finBase i|≤A.κ+L:=by
  by_cases h:next i=none
  · have eq:A.finBase i=A.κ+A.U^2/A.f i:=by simp [finBase,finHeat,h];ring
    rw [eq,abs_of_nonneg (add_nonneg kn (div_nonneg (sq_nonneg _) (fp _).le))]
    linarith only [(div_le_iff₀ (fp i)).mpr (last h)]
  · simp [finBase,finHeat,h,abs_of_nonneg kn,lp]
lemma base_outer_size {M:ℝ} (kn:0≤A.κ) (ap:∀i,0<A.a i) (j:Fin m) (mn:0≤M)
    (square:‖A.innerPos n‖^2+A.δ^2*∑i,(A.f i)^2≤M*A.a j):
    |A.outBase j|≤A.κ+M:=by
  cases h:A.select j with
  | false=>simp [outBase,coreRefund,h,abs_of_nonneg kn,mn]
  | true=>
    rw [outBase,coreRefund,ite_eq_left h,real_inner_self_eq_norm_sq,private_size,abs_of_nonneg]
    · exact add_le_add_right ((div_le_iff₀ (ap j)).mpr square) _
    · exact add_nonneg kn (div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _))) (ap _).le)
lemma entrance_size (kn:0≤A.κ) (ap:∀i,0<A.a i) (fp:∀i,0<A.f i)
    (j:Fin m) (_jn:j.val=0) (zero:A.outerPos 0=0):
    ‖A.entrance 0 (some j)‖^2=A.κ*((A.start (some j)).elim 0 A.f+A.a j)+A.U^2:=by
  rw [←real_inner_self_eq_norm_sq,entrance,read,zero,private_zero]
  simp only [inner_zero_left,zero_add,real_inner_self_eq_norm_sq,flag_sq _ kn fp,flag_sq _ kn ap,Option.elim_some];ring

lemma warm_bound (dp:0<A.δ) (w₀:Spatial E F n m) (odF:Fin n→ℝ) (odO:Fin m→ℝ) {G K P:ℝ}
    (boundF:∀i,|odF i|≤G) (boundO:∀j,|odO j|≤G) (baseF:∀i,|A.finBase i|≤K) (baseO:∀j,|A.outBase j|≤K)
    (gk:0≤G+K) (sum:∀j,∑i,|A.mix j i|≤1) (p0:0≤P)
    (budget:n*(G+K)^2+m*(2*(G+K))^2≤P^2*A.δ^2):
    ‖A.warmer w₀ odF odO‖≤‖w₀‖+P:=by
  let v:=A.correction (fun i=>odF i+A.finBase i) (fun j=>odO j+A.outBase j)
  have f i:= (abs_add_le (odF i) (A.finBase i)).trans (add_le_add (boundF i) (baseF i))
  have o j:= (abs_add_le (odO j) (A.outBase j)).trans (add_le_add (boundO j) (baseO j))
  have est:‖v‖^2≤P^2:=by
    apply (A.cor_bound dp _ _ f o gk sum).trans
    apply (div_le_iff₀ (sq_pos_of_pos dp)).mpr;convert budget using 1;ring
  exact (norm_add_le w₀ v).trans (add_le_add_right (by nlinarith only [est,p0,norm_nonneg v]:‖v‖≤P) _)
end
end LogisticRenewal.Period.Table
