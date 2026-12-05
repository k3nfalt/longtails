import LongTails.Proofs.SeparableLogisticIsotonic.PeriodAdvance
namespace LogisticRenewal.Period.Table
noncomputable section
open LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ}
variable (A:Table E F n m)

def mix (j:Fin m) (i:Fin n):ℝ:=if A.select j then -(A.f i/A.a j) else 0
lemma mix_coords (j:Fin m): (A.a j)⁻¹ • A.wipeP j=tab (fun i=>A.δ*A.mix j i):=by
  ext i;cases sel:A.select j <;> simp [wipeP,full,tab,mix,sel,div_eq_mul_inv];ring
lemma mix_size (fp:∀i,0<A.f i) (ap:∀i,0<A.a i) (room:∀j,A.select j=true→∑i,A.f i≤A.a j) (j:Fin m):
    ∑i,|A.mix j i|≤1:=by
  cases sel:A.select j with
  | false=>simp [mix,sel]
  | true=>
    simp only [mix,sel,ite_true,abs_neg,abs_div,abs_of_pos (ap j)]
    simp_rw [abs_of_pos (fp _)];rw [←Finset.sum_div,div_le_one (ap j)];exact room _ sel

def correction (b:Fin n→ℝ) (p:Fin m→ℝ):Spatial E F n m:=
  embed 0 0 (tab (fun i=>b i/A.δ)) (tab (fun j=>(p j-∑i,A.mix j i*b i)/A.δ)) 0 0 0
lemma cor_fine (dp:0<A.δ) (b:Fin n→ℝ) (p:Fin m→ℝ) (i:Fin n):
    ⟪A.correction b p,A.finVec i⟫=b i:=by
  simp only [correction,finVec,read,inner_zero_left,inner_zero_right,zero_add,add_zero,zero_mul,single_read,div_mul_cancel₀ _ dp.ne']
lemma cor_outer (dp:0<A.δ) (b:Fin n→ℝ) (p:Fin m→ℝ) (j:Fin m):
    ⟪A.correction b p,A.outVec j⟫=p j:=by
  simp only [correction,outVec,read,inner_zero_left,zero_mul,zero_add,add_zero,A.mix_coords]
  exact bias_outer dp _ _ _ _
lemma cor_bound {fb ob:ℝ} (dp:0<A.δ) (b:Fin n→ℝ) (p:Fin m→ℝ) (bf:∀i,|b i|≤fb) (bo:∀j,|p j|≤ob)
    (fn:0≤fb) (sum:∀j,∑i,|A.mix j i|≤1):
    ‖A.correction b p‖^2≤(n*fb^2+m*(ob+fb)^2)/A.δ^2:=by
  rw [←real_inner_self_eq_norm_sq,correction,read]
  simp only [inner_zero_left,zero_mul,zero_add,add_zero]
  simpa only [←real_inner_self_eq_norm_sq,bias,dot] using bias_bound dp A.mix b p bf bo fn sum

def warmer (w₀:Spatial E F n m) (odF:Fin n→ℝ) (odO:Fin m→ℝ):Spatial E F n m:=
  w₀+A.correction (fun i=>odF i+A.finBase i) (fun j=>odO j+A.outBase j)

lemma warm_fine (dp:0<A.δ) (w₀ v:Spatial E F n m) (of_:Fin n→ℝ) (oo:Fin m→ℝ) (i:Fin n):
  ⟪A.warmer w₀ of_ oo+(v-w₀),A.finVec i⟫=of_ i+(A.finBase i+⟪v,A.finVec i⟫):=by
  simp only [warmer,inner_add_left,inner_sub_left,A.cor_fine dp];ring
lemma warm_outer (dp:0<A.δ) (w₀ v:Spatial E F n m) (of_:Fin n→ℝ) (oo:Fin m→ℝ) (j:Fin m):
  ⟪A.warmer w₀ of_ oo+(v-w₀),A.outVec j⟫=oo j+(A.outBase j+⟪v,A.outVec j⟫):=by
  simp only [warmer,inner_add_left,inner_sub_left,A.cor_outer dp];ring

def sep (u:E) (v:F):Spatial E F n m:=embed u v 0 0 0 0 0
lemma sep_fine (u:E) (v:F) (i:Fin n) (edge:⟪v,A.ins i⟫=1):⟪sep (n:=n) (m:=m) u v,A.finVec i⟫=1:=by
  simp only [sep,finVec,read,inner_zero_left,inner_zero_right,zero_add,add_zero,zero_mul,edge]
lemma sep_outer (u:E) (v:F) (j:Fin m) (ap:0<A.a j)
    (edge:⟪u,A.out j⟫+(if A.select j then -⟪v,A.innerPos n⟫ else 0)=A.a j):⟪sep (n:=n) (m:=m) u v,A.outVec j⟫=1:=by
  simp only [sep,outVec,read,inner_zero_left,add_zero,zero_mul,real_inner_smul_right,←mul_add]
  have eq:⟪v,A.wipe j⟫=(if A.select j then -⟪v,A.innerPos n⟫ else 0):=by cases s:A.select j <;> simp [wipe,s]
  rw [eq,edge,inv_mul_cancel₀ ap.ne']
lemma sep_cost (u:E) (v:F):‖sep (n:=n) (m:=m) u v‖^2=‖u‖^2+‖v‖^2:=by
  rw [←real_inner_self_eq_norm_sq,sep,read]
  simp only [inner_zero_right,zero_mul,add_zero];rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
end
end LogisticRenewal.Period.Table
