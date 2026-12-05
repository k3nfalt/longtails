import LongTails.Proofs.SeparableLogisticIsotonic.PeriodCost
namespace LogisticRenewal.Period
noncomputable section
open LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {n m:ℕ} {pf df po dst:ℕ→ℝ} {CF CO:ℝ}

instance bankGroup (C:FiniteBank po dst 0 m CO):NormedAddCommGroup C.E:=C.ng
instance bankInner (C:FiniteBank po dst 0 m CO):InnerProductSpace ℝ C.E:=C.ip

def build (C:FiniteBank po dst 0 m CO) (F:FiniteBank pf df 0 n CF) (idx:Fin n) (sel:Fin m→Bool)
    (α δ κ U:ℝ) (r:Fin m→ℝ):Table C.E F.E n m where
  first:=idx
  f i:=pf i
  a:=r
  select:=sel
  outerPos i:=α • C.pos i
  out j:=α • (po j • C.r j)
  innerPos i:=α • F.pos i
  ins i:=α • F.r i
  δ:=δ
  κ:=κ
  U:=U

namespace Build
variable (C:FiniteBank po dst 0 m CO) (F:FiniteBank pf df 0 n CF) (idx:Fin n) (s:Fin m→Bool)
  (α δ κ U:ℝ) (r:Fin m→ℝ)
local notation "A" => build C F idx s α δ κ U r

lemma origins : (A).innerPos 0=0 ∧ (A).outerPos 0=0:=by simp [build,F.origin,C.origin]
lemma inner_step (i:Fin n): (A).innerPos (i.val+1)=(A).innerPos i+(A).f i • (A).ins i:=by
  change α • F.pos (i.val+1)=α • F.pos i+pf i • α • F.r i
  simp only [F.evolves i i.isLt,Nat.zero_add,smul_add];rw [smul_comm]
lemma outer_step (j:Fin m):(A).outerPos (j.val+1)=(A).outerPos j+(A).out j:=by
  simp only [build,C.evolves j j.isLt,Nat.zero_add,smul_add]
lemma fine_hot (i:Fin n):⟪(A).innerPos i,(A).ins i⟫=0:=by
  simp only [build,real_inner_smul_left,real_inner_smul_right,F.contact i i.isLt,mul_zero]
lemma cold (i:Fin n) {t:ℕ} (ht:t≤n):0≤⟪(A).innerPos t,(A).ins i⟫:=by
  simp only [build,real_inner_smul_left,real_inner_smul_right,←mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) (F.supports i i.isLt t ht)
lemma outer_hot (j:Fin m):⟪(A).outerPos j,(A).out j⟫=0:=by
  simp only [build,real_inner_smul_left,real_inner_smul_right,C.contact j j.isLt,mul_zero]
lemma outer_cold (j:Fin m) (hp:0≤po j) {t:ℕ} (ht:t≤m):0≤⟪(A).outerPos t,(A).out j⟫:=by
  simp only [build,real_inner_smul_left,real_inner_smul_right,←mul_assoc]
  nlinarith only [mul_nonneg (sq_nonneg α) (mul_nonneg hp (C.supports j j.isLt t ht))]
lemma fine_cost (i:Fin n):‖(A).ins i‖^2=α^2*(df i)^2:=by
  rw [←real_inner_self_eq_norm_sq];simp only [build,real_inner_smul_left,real_inner_smul_right,F.exact_radius i i.isLt,Nat.zero_add];ring
lemma outer_cost (j:Fin m):‖(A).out j‖^2=α^2*(po j*dst j)^2:=by
  rw [←real_inner_self_eq_norm_sq];simp only [build,real_inner_smul_left,real_inner_smul_right,C.exact_radius j j.isLt,Nat.zero_add];ring

lemma progress (i:ℕ) (hi:i≤n):⟪F.u,F.pos i⟫=∑t∈Finset.range i,pf t:=by
  induction i with
  | zero=>simp [F.origin]
  | succ i ih=>
    have h:i<n:=by omega
    rw [F.evolves i h,inner_add_right,real_inner_smul_right,F.separates i h,Finset.sum_range_succ,ih (by omega)]
    simp
lemma fine_axis (i:Fin n) (an:α≠0):⟪α⁻¹ • F.u,(A).ins i⟫=1:=by
  simp only [build,real_inner_smul_left,real_inner_smul_right,F.separates i i.isLt,mul_one,mul_inv_cancel₀ an]
lemma outer_axis (j:Fin m) (an:α≠0) (h:r j=po j-(if s j then ∑t∈Finset.range n,pf t else 0)):
    ⟪α⁻¹ • C.u,(A).out j⟫+(if (A).select j then -⟪α⁻¹ • F.u,(A).innerPos n⟫ else 0)=r j:=by
  simp only [build,real_inner_smul_left,real_inner_smul_right,C.separates j j.isLt,mul_one,←mul_assoc,progress F n le_rfl]
  rw [h];cases s j <;> simp [sub_eq_add_neg] <;> field_simp [an]
lemma axis_cost (_an:α≠0):
  ‖Table.sep (n:=n) (m:=m) (α⁻¹ • C.u) (α⁻¹ • F.u)‖^2=(CO+CF)/α^2:=by
  rw [Table.sep_cost];simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,←real_inner_self_eq_norm_sq,C.cost,F.cost];ring
end Build
end
end LogisticRenewal.Period
