import LongTails.Proofs.SeparableLogisticIsotonic.PeriodBias
namespace LogisticRenewal.Period.Table
noncomputable section
open LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ}
variable (A:Table E F n m)
lemma single_cost (i:Fin n) (d:ℝ):⟪EuclideanSpace.single i d,EuclideanSpace.single i d⟫=d^2:=by
 rw [real_inner_self_eq_norm_sq,PiLp.norm_single,Real.norm_eq_abs,sq_abs]
lemma fee {G:Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (p:ℝ) (v:G):
    ⟪p⁻¹ • v,p⁻¹ • v⟫=‖v‖^2/p^2:=by
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq];ring
lemma size_fine (kn:0≤A.κ) (fp:∀i,0<A.f i) (i:Fin n):
  ‖A.finVec i‖^2=‖A.ins i‖^2+A.δ^2+
      (A.κ*(A.f i+(next i).elim 0 A.f)+(A.finHeat i)^2)/(A.f i)^2:=by
  rw [←real_inner_self_eq_norm_sq,finVec,read]
  simp only [inner_zero_right,zero_add,add_zero,real_inner_self_eq_norm_sq (A.ins i),single_cost,fee,tag_cost A.f kn fp i _ (next_diff i)]
  ring

lemma flag_sq (a:Fin n→ℝ) {κ:ℝ} (kn:0≤κ) (ap:∀i,0<a i) (j:Option (Fin n)):
    ‖flag a κ j‖^2=κ*j.elim 0 a:=by
  cases j with
  | none=>simp [flag]
  | some j=>
    rw [←real_inner_self_eq_norm_sq,flag,LogisticRenewal.Rolling.marker_read,ite_eq_left rfl,Real.sq_sqrt (mul_nonneg (ap j).le kn)]
    exact mul_comm ..

lemma size_outer (kn:0≤A.κ) (ap:∀i,0<A.a i) (fp:∀i,0<A.f i) (j:Fin m):
  ‖A.outVec j‖^2=A.δ^2+
    (‖A.out j‖^2+‖A.wipe j‖^2+‖A.wipeP j‖^2+
     A.κ*((A.start (next j)).elim 0 A.f+A.a j+(next j).elim 0 A.a)+(A.hot j)^2)/(A.a j)^2:=by
  rw [←real_inner_self_eq_norm_sq,outVec,read];simp only [fee,single_cost,tag_cost A.a kn ap j _ (next_diff j),flag_sq A.f kn fp];ring

lemma eraser (j:Fin m) (nr:(A.select j=true → (∑i,(A.f i)^2)≤(A.a j)^2)):
    ‖A.wipeP j‖^2≤A.δ^2*(A.a j)^2:=by
  cases h:A.select j with
  | false=>simp [wipeP,h];positivity
  | true=>rw [wipeP,ite_eq_left h,norm_neg,←real_inner_self_eq_norm_sq,private_size]
          exact mul_le_mul_of_nonneg_left (nr h) (sq_nonneg _)

lemma unit_fine (kn:0≤A.κ) (fp:∀i,0<A.f i) (i:Fin n) {b:ℝ}
    (base:‖A.ins i‖^2+A.δ^2+b≤1)
    (scale:A.κ*(A.f i+(next i).elim 0 A.f)+(A.finHeat i)^2 ≤ b*(A.f i)^2):‖A.finVec i‖≤1:=by
  have q:=(div_le_iff₀ (sq_pos_of_pos (fp i))).mpr scale
  nlinarith only [A.size_fine kn fp i,base,q,norm_nonneg (A.finVec i)]
lemma unit_outer (kn:0≤A.κ) (ap:∀i,0<A.a i) (fp:∀i,0<A.f i) (j:Fin m) {b α:ℝ}
    (base:‖A.out j‖^2+‖A.wipe j‖^2 ≤ α^2*(A.a j)^2)
    (tally:A.select j=true→(∑i,(A.f i)^2)≤(A.a j)^2)
    (scale:A.κ*((A.start (next j)).elim 0 A.f+A.a j+(next j).elim 0 A.a)+(A.hot j)^2 ≤ b*(A.a j)^2)
    (room:α^2+2*A.δ^2+b≤1):‖A.outVec j‖≤1:=by
  have q:=A.eraser j tally
  have val:(‖A.out j‖^2+‖A.wipe j‖^2+‖A.wipeP j‖^2+
     A.κ*((A.start (next j)).elim 0 A.f+A.a j+(next j).elim 0 A.a)+(A.hot j)^2)/(A.a j)^2≤α^2+A.δ^2+b:=by
    apply (div_le_iff₀ (sq_pos_of_pos (ap j))).mpr;linarith only [base,q,scale]
  nlinarith only [A.size_outer kn ap fp j,room,val,norm_nonneg (A.outVec j)]
end
end LogisticRenewal.Period.Table
